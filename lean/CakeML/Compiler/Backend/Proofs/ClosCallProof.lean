import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Compiler.Backend.ClosCall
import CakeML.Compiler.Backend.DbVars
import CakeML.Prelude.Cv
import CakeML.Prelude.RichList

open Classical
noncomputable section
namespace clos_callProof
open HOL closLang closSem closProps backend_common backendProps clos_call
set_option maxHeartbeats 4000000

/- HOL4: Type calls_state = :num_set # (num, num # closLang$exp) alist -/
abbrev calls_state := num_set × List (Nat × Nat × exp)
/- HOL4: Type abs_calls_state = :num_set -/
abbrev abs_calls_state := num_set
abbrev Aux.Code := fmap Nat (Nat × exp × metadata)
abbrev Aux.Fns := List (Nat × exp)
/- HOL4: Definition is_Recclosure_def[simp]:
  is_Recclosure (Recclosure _ _ _ _ _) = T ∧
  is_Recclosure _ = F -/
def is_Recclosure : v → Prop
  | .Recclosure .. => True
  | _ => False
/- HOL4: Definition every_refv_def[simp]:
  (every_refv P (ValueArray vs) ⇔ EVERY P vs) ∧
  (every_refv P (Thunk m v) ⇔ P v) ∧
  (every_refv P _ ⇔ T) -/
def every_refv {α : Type} (P : α → Prop) : ref α → Prop
  | .ValueArray xs => EVERY P xs
  | .Thunk _ x => P x
  | _ => True
/- HOL4: Definition subg_def:
  subg g0 g1 ⇔
    subspt (FST g0) (FST g1) ∧
    (∀k v. ALOOKUP (SND g0) k = SOME v ⇒ ALOOKUP (SND g1) k = SOME v) ∧
    ALL_DISTINCT (MAP FST (SND g1)) -/
def subg {α β γ : Type} (g h : spt α × List (β × γ)) :=
  sptree.subspt g.1 h.1 ∧ (∀ k x, ALOOKUP g.2 k = some x → ALOOKUP h.2 k = some x) ∧
  ALL_DISTINCT (h.2.map Prod.fst)
/- HOL4: Definition wfg'_def:
  wfg' g ⇔
    set (MAP FST (SND g)) ⊆ IMAGE SUC (domain (FST g)) -/
def wfg' {α β : Type} (g : spt α × List (Nat × β)) :=
  SUBSET (LIST_TO_SET (g.2.map Prod.fst)) (IMAGE Nat.succ (sptree.domain g.1))
/- HOL4: Definition wfg_def:
  wfg g ⇔
    set (MAP FST (SND g)) = IMAGE SUC (domain (FST g)) ∧
    ALL_DISTINCT (MAP FST (SND g)) -/
def wfg {α β : Type} (g : spt α × List (Nat × β)) :=
  LIST_TO_SET (g.2.map Prod.fst) = IMAGE Nat.succ (sptree.domain g.1) ∧ ALL_DISTINCT (g.2.map Prod.fst)
/- HOL4: Definition make_g_def:
  make_g d (code:num |-> num # closLang$exp # metadata) =
    if IMAGE SUC (domain d) ⊆ (FDOM code) then
      SOME (d, MAP (\k. (FST k + 1,
                         (I ## FST) (THE (FLOOKUP code (FST k + 1)))))
                   (toAList d))
    else NONE -/
def make_g {α : Type} (d : spt α) (code : Aux.Code) :=
  if SUBSET (IMAGE Nat.succ (sptree.domain d)) (FDOM code) then
    some (d,(sptree.toAList d).map (fun k =>
      let p := THE (FLOOKUP code (k.1+1))
      (k.1+1,p.1,p.2.1)))
  else none
/- HOL4: Definition recclosure_wf_def:
  recclosure_wf loc fns ⇔
    every_Fn_SOME (MAP SND fns) ∧
    every_Fn_vs_NONE (MAP SND fns) ∧
    DISJOINT (set (GENLIST (λi. 2 * i + loc) (LENGTH fns))) (set (code_locs (MAP SND fns))) ∧
    ALL_DISTINCT (code_locs (MAP SND fns)) -/
def recclosure_wf {α : Type} (loc : Nat) (fs : List (α × exp)) :=
  let xs := fs.map Prod.snd
  every_Fn_SOME xs ∧ every_Fn_vs_NONE xs ∧
  DISJOINT (LIST_TO_SET (GENLIST (fun i => 2*i+loc) fs.length)) (LIST_TO_SET (code_locs xs)) ∧ ALL_DISTINCT (code_locs xs)
/- HOL4: Definition code_includes_def:
  code_includes al code ⇔
    ∀k v. ALOOKUP al k = SOME v ⇒ ∃md:metadata. FLOOKUP code k = SOME (FST v, SND v, md) -/
def code_includes {α β γ : Type} (al : List (α × β × γ)) (code : fmap α (β × γ × metadata)) :=
  ∀ k x, ALOOKUP al k = some x → ∃ md, FLOOKUP code k = some (x.1,x.2,md)
/- HOL4: Definition recclosure_rel_def:
  recclosure_rel g l code loc fns1 fns2 ⇔ ∃g0.
     recclosure_wf loc fns1 ∧
     wfg g0 ∧
     DISJOINT (IMAGE SUC (set (code_locs (MAP SND fns1)))) (set (MAP FST (SND g0))) ∧
     DISJOINT (set (GENLIST (λi. 2*i+loc+1) (LENGTH fns1))) (set (MAP FST (SND g0))) ∧
     let (es,new_g) = calls (MAP SND fns1) (insert_each loc (LENGTH fns1) g0) in
     if EVERY2 (λ(n,_) p. ∀v. has_var v (SND (free [p])) ⇒ v < n) fns1 es
     then
       (∃tra n. fns2 = calls_list tra n loc fns1) ∧
       subg (code_list loc (ZIP (MAP FST fns1,es)) new_g) g ∧
       set (code_locs (MAP SND fns1)) DIFF domain (FST new_g) ⊆ l ∧
       code_includes (SND (code_list loc (ZIP (MAP FST fns1,es)) new_g)) code
     else
       let (es,new_g) = calls (MAP SND fns1) g0 in
       fns2 = ZIP (MAP FST fns1, es) ∧
       subg new_g g ∧
       set (code_locs (MAP SND fns1)) DIFF domain (FST new_g) ⊆ l ∧
       set (GENLIST (λi. 2*i+loc) (LENGTH fns1)) ⊆ l ∧
       code_includes (SND new_g) code -/
def recclosure_rel (g : calls_state) (l : set Nat) (code : Aux.Code) (loc : Nat) (fs gs : Aux.Fns) :=
  ∃ h : calls_state,
    let xs := fs.map Prod.snd
    let locs := LIST_TO_SET (code_locs xs)
    let keys := LIST_TO_SET (h.2.map Prod.fst)
    recclosure_wf loc fs ∧ wfg h ∧ DISJOINT (IMAGE Nat.succ locs) keys ∧
    DISJOINT (LIST_TO_SET (GENLIST (fun i => 2*i+loc+1) fs.length)) keys ∧
    let (es,r) := calls xs (insert_each loc fs.length h)
    if LIST_REL (fun z p => ∀ j, db_vars.has_var j (free [p]).2 → j < z.1) fs es then
      let q := code_list loc (ZIP (fs.map Prod.fst,es)) r
      (∃ t n, gs = calls_list t n loc fs) ∧ subg q g ∧
      SUBSET (DIFF locs (sptree.domain r.1)) l ∧ code_includes q.2 code
    else
      let (ys,q) := calls xs h
      gs = ZIP (fs.map Prod.fst,ys) ∧ subg q g ∧ SUBSET (DIFF locs (sptree.domain q.1)) l ∧
      SUBSET (LIST_TO_SET (GENLIST (fun i => 2*i+loc) fs.length)) l ∧ code_includes q.2 code
/- HOL4: Definition env_rel_def:
  env_rel R env1 env2 a es ⇔
    if LENGTH env1 = LENGTH env2 then LIST_REL R env1 env2 else
    ∀x. EXISTS (λ(n,p). fv1 (n+a+x) p) es ⇒
        x < LENGTH env1 ∧ x < LENGTH env2 ∧
        R (EL x env1) (EL x env2) -/
def env_rel {α β : Type} [Nonempty α] [Nonempty β] (R : α → β → Prop) (x : List α) (y : List β)
    (a : Nat) (es : Aux.Fns) :=
  if x.length = y.length then LIST_REL R x y else
  ∀ i, EXISTS (fun z => fv1 (z.1+a+i) z.2) es → i < x.length ∧ i < y.length ∧ R (EL i x) (EL i y)

mutual
/- HOL4: Definition v_rel_def:
  (v_rel g l code (Number i) v ⇔ v = Number i) ∧
  (v_rel g l code (Word64 w) v ⇔ v = Word64 w) ∧
  (v_rel g l code (Block n vs) v ⇔
    ∃vs'. v = Block n vs' ∧ LIST_REL (v_rel g l code) vs vs') ∧
  (v_rel g l code (ByteVector ws) v ⇔ v = ByteVector ws) ∧
  (v_rel g l code (RefPtr b n) v ⇔ v = RefPtr b n) ∧
  (v_rel g l code (Closure loco vs1 env1 n bod1) v ⇔
     ∃loc vs2 env2 bod2.
       recclosure_rel g l code loc [(n,bod1)] [(n,bod2)] ∧
       v = Closure (SOME loc) vs2 env2 n bod2 ∧ loco = SOME loc ∧
       LIST_REL (v_rel g l code) vs1 vs2 ∧
       env_rel (v_rel g l code) env1 env2 0 [(n,bod2)]) ∧
  (v_rel g l code (Recclosure loco vs1 env1 fns1 i) v ⇔
     ∃loc vs2 env2 fns2.
       recclosure_rel g l code loc fns1 fns2 ∧
       v = Recclosure (SOME loc) vs2 env2 fns2 i ∧ loco = SOME loc ∧
       LIST_REL (v_rel g l code) vs1 vs2 ∧
       env_rel (v_rel g l code) env1 env2 (LENGTH fns2) fns2) -/
inductive v_rel (g : calls_state) (l : set Nat) (code : Aux.Code) : v → v → Prop where
  | num (i) : v_rel g l code (.Number i) (.Number i)
  | word (w) : v_rel g l code (.Word64 w) (.Word64 w)
  | block {xs ys} (t) : Aux.vs g l code xs ys → v_rel g l code (.Block t xs) (.Block t ys)
  | bytes (ws) : v_rel g l code (.ByteVector ws) (.ByteVector ws)
  | ptr (b n) : v_rel g l code (.RefPtr b n) (.RefPtr b n)
  | closure {k n x y as₁ as₂ e f} :
      recclosure_rel g l code k [(n,x)] [(n,y)] → Aux.vs g l code as₁ as₂ → Aux.env g l code e f 0 [(n,y)] →
      v_rel g l code (.Closure (some k) as₁ e n x) (.Closure (some k) as₂ f n y)
  | recclosure {k xs ys as₁ as₂ e f} (i) :
      recclosure_rel g l code k xs ys → Aux.vs g l code as₁ as₂ → Aux.env g l code e f ys.length ys →
      v_rel g l code (.Recclosure (some k) as₁ e xs i) (.Recclosure (some k) as₂ f ys i)
/- HOL4: LIST_REL (v_rel g l code) -/
inductive Aux.vs (g : calls_state) (l : set Nat) (code : Aux.Code) : List v → List v → Prop where
  | nil : Aux.vs g l code [] []
  | cons {x y xs ys} : v_rel g l code x y → Aux.vs g l code xs ys → Aux.vs g l code (x::xs) (y::ys)
/- HOL4: Definition env_rel_def:
  env_rel R env1 env2 a es ⇔
    if LENGTH env1 = LENGTH env2 then LIST_REL R env1 env2 else
    ∀x. EXISTS (λ(n,p). fv1 (n+a+x) p) es ⇒
        x < LENGTH env1 ∧ x < LENGTH env2 ∧
        R (EL x env1) (EL x env2) -/
inductive Aux.env (g : calls_state) (l : set Nat) (code : Aux.Code) : List v → List v → Nat → Aux.Fns → Prop where
  | same {x y} (a es) : Aux.vs g l code x y → Aux.env g l code x y a es
  | diff {x y : List v} {a : Nat} {es : Aux.Fns} : x.length ≠ y.length →
      (∀ i, EXISTS (fun z => fv1 (z.1+a+i) z.2) es → i < x.length) →
      (∀ i, EXISTS (fun z => fv1 (z.1+a+i) z.2) es → i < y.length) →
      (∀ i, EXISTS (fun z => fv1 (z.1+a+i) z.2) es → v_rel g l code (EL i x) (EL i y)) →
      Aux.env g l code x y a es
end
mutual
/- HOL4: Definition wfv_def[simp]:
  (wfv g l code (Closure NONE _ _ _ _) ⇔ F) ∧
  (wfv g l code (Recclosure NONE _ _ _ _) ⇔ F) ∧
  (wfv g l code (Closure (SOME loc) vs env n bod) ⇔
    EVERY (wfv g l code) vs ∧ EVERY (wfv g l code) env ∧
    ∃fns2.
    recclosure_rel g l code loc [(n,bod)] fns2) ∧
  (wfv g l code (Recclosure (SOME loc) vs env fns i) ⇔
    EVERY (wfv g l code) vs ∧ EVERY (wfv g l code) env ∧
    ∃fns2.
    recclosure_rel g l code loc fns fns2) ∧
  (wfv g l code (Block _ vs) ⇔ EVERY (wfv g l code) vs) ∧
  (wfv _ _ _ _ ⇔ T) -/
def wfv (g : calls_state) (l : set Nat) (code : Aux.Code) : v → Prop
  | .Closure none .. | .Recclosure none .. => False
  | .Closure (some k) xs ys n x =>
    Aux.all g l code xs ∧ Aux.all g l code ys ∧ ∃ fs, recclosure_rel g l code k [(n,x)] fs
  | .Recclosure (some k) xs ys fs _ =>
    Aux.all g l code xs ∧ Aux.all g l code ys ∧ ∃ gs, recclosure_rel g l code k fs gs
  | .Block _ xs => Aux.all g l code xs
  | _ => True
/- HOL4: EVERY (wfv g l code) vs -/
def Aux.all (g : calls_state) (l : set Nat) (code : Aux.Code) : List v → Prop
  | [] => True
  | x::xs => wfv g l code x ∧ Aux.all g l code xs
end
/- HOL4: Definition wfv_state_def:
  wfv_state g l code s ⇔
    EVERY (OPTION_ALL (wfv g l code)) s.globals ∧
    FEVERY (every_refv (wfv g l code) o SND) s.refs ∧
    s.code = FEMPTY -/
def wfv_state {κ φ : Type} (g : calls_state) (l : set Nat) (code : Aux.Code) (s : state κ φ) :=
  EVERY (OPTION_ALL (wfv g l code)) s.globals ∧ FEVERY (every_refv (wfv g l code) ∘ Prod.snd) s.refs ∧ s.code = FEMPTY
/- HOL4: Definition state_rel_def:
  state_rel g l (s:(abs_calls_state # 'c,'ffi) closSem$state) (t:('c,'ffi) closSem$state) ⇔
    (s.ffi = t.ffi) ∧
    (s.clock = t.clock) ∧
    (s.max_app = t.max_app) ∧
    LIST_REL (OPTREL (v_rel g l t.code)) s.globals t.globals ∧
    fmap_rel (ref_rel (v_rel g l t.code)) s.refs t.refs ∧
    s.code = FEMPTY ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle -/
def state_rel {κ φ : Type} (g : calls_state) (l : set Nat) (s : state (abs_calls_state × κ) φ) (t : state κ φ) :=
  s.ffi = t.ffi ∧ s.clock = t.clock ∧ s.max_app = t.max_app ∧
  LIST_REL (OPTREL (v_rel g l t.code)) s.globals t.globals ∧ fmap_rel (ref_rel (v_rel g l t.code)) s.refs t.refs ∧
  s.code = FEMPTY ∧ t.ptr_eq_oracle = s.ptr_eq_oracle
/- HOL4: Definition insert_each'_def:
  (insert_each' gt p 0 g = g) ∧
  (insert_each' gt p (SUC n) (g1,g2) =
   insert_each' gt (p+2) n (insert p () g1, ((p+1,THE(ALOOKUP gt (p+1)))::g2))) -/
def insert_each' {α : Type} [Nonempty α] (gt : List (Nat × α)) (p : Nat) :
    Nat → num_set × List (Nat × α) → num_set × List (Nat × α)
  | 0,g => g
  | n+1,(d,b) => insert_each' gt (p+2) n (sptree.insert p () d,(p+1,THE (ALOOKUP gt (p+1)))::b)
/- HOL4: Definition syntax_ok_def:
  syntax_ok x ⇔ every_Fn_SOME x ∧ every_Fn_vs_NONE x ∧ ALL_DISTINCT (code_locs x) -/
def syntax_ok (xs : List exp) := every_Fn_SOME xs ∧ every_Fn_vs_NONE xs ∧ ALL_DISTINCT (code_locs xs)
/- HOL4: Definition co_ok_def:
  co_ok code co full_gs k <=>
    if k = 0 then T else
      let g = FST (FST (co 0)) in
      let (cfg,exp,aux) = co 0 in
      let (g',exp',aux1) = clos_call$compile_inc g (exp,aux) in
        FST (FST (co 1)) = g' /\
        make_g g code = SOME (full_gs 0) /\
        (∀i. subg (full_gs 0) (full_gs i)) /\
        (∀x i. MEM x (code_locs exp) ∧ x ∉ domain g' ==>
               x ∉ domain (FST (FST (co i)))) /\
        DISJOINT (set (code_locs exp)) (domain g) /\
        DISJOINT (FDOM code) (set (MAP FST aux1)) /\
        ALL_DISTINCT (MAP FST aux1) /\
        co_ok (code |++ aux1) (shift_seq 1 co) (shift_seq 1 full_gs) (k-1n) -/
def co_ok {α β : Type} (code : Aux.Code) (co : Nat → (num_set × α) × List exp × β) (gs : Nat → calls_state) : Nat → Prop
  | 0 => True
  | k+1 =>
    let ((g,_),xs,a) := co 0
    let (d,_,b) := clos_call.compile_inc g (xs,a)
    (co 1).1.1 = d ∧ make_g g code = some (gs 0) ∧ (∀ i, subg (gs 0) (gs i)) ∧
    (∀ x i, x ∈ code_locs xs ∧ x ∉ sptree.domain d → x ∉ sptree.domain (co i).1.1) ∧
    DISJOINT (LIST_TO_SET (code_locs xs)) (sptree.domain g) ∧ DISJOINT (FDOM code) (LIST_TO_SET (b.map Prod.fst)) ∧
    ALL_DISTINCT (b.map Prod.fst) ∧ co_ok (FUPDATE_LIST code b) (misc.shift_seq 1 co) (misc.shift_seq 1 gs) k
/- HOL4: Definition code_inv_def:
  code_inv g1_opt l1 (s_code:num |-> num # closLang$exp # metadata)
        s_cc s_co t_code t_cc t_co <=>
    s_code = FEMPTY /\
    s_cc = state_cc clos_call$compile_inc t_cc /\
    t_co = state_co clos_call$compile_inc s_co /\
    (?g aux. wfg (g, aux) /\
        FST (FST (s_co 0)) = g /\
        oracle_monotonic (set o code_locs o FST o SND) (<)
            (domain g UNION l1) s_co /\
        t_code = alist_to_fmap (add_metadata empty_metadata aux) /\
        (IS_SOME g1_opt ==> g1_opt = SOME (g, aux))) /\
    (!k. let (cfg,exp,aux) = s_co (k:num) in
        syntax_ok exp /\ aux = []) -/
def code_inv {α β γ δ ε ζ η θ ι : Type} (go : Option (num_set × List (Nat × α × β))) (l : set Nat)
    (sc : Aux.Code) (cc : num_set × γ → List exp × δ → Option (ε × ζ × num_set × η))
    (co : Nat → (num_set × θ) × List exp × List ι) (tc : fmap Nat (α × β × metadata))
    (cc' : γ → clos_prog → Option (ε × ζ × η)) (co' : clos_co θ) :=
  sc = FEMPTY ∧ cc = state_cc clos_call.compile_inc cc' ∧ co' = state_co clos_call.compile_inc co ∧
  (∃ g a, wfg (g,a) ∧ (co 0).1.1 = g ∧
    oracle_monotonic (fun z => LIST_TO_SET (code_locs z.2.1)) (· < ·) (UNION (sptree.domain g) l) co ∧
    tc = alist_to_fmap (add_metadata empty_metadata a) ∧ (IS_SOME go → go = some (g,a))) ∧
  ∀ k, syntax_ok (co k).2.1 ∧ (co k).2.2 = []
/- HOL4: Definition includes_state_def:
  includes_state g1 s_compile_oracle <=>
    ?k:num. FST (FST (s_compile_oracle k)) = FST g1 -/
def includes_state {α β γ δ : Type} (g : α × β) (co : Nat → (α × γ) × δ) := ∃ k, (co k).1.1 = g.1
/- HOL4: Definition mk_code_g_def:
  mk_code_g code = (list_to_num_set (MAP PRE (SET_TO_LIST (FDOM code))),
    fmap_to_alist code) -/
def mk_code_g {α : Type} [Nonempty α] (code : fmap Nat α) :=
  (sptree.list_to_num_set ((SET_TO_LIST (FDOM code)).map Nat.pred),fmap_to_alist code)
/- HOL4: Definition nth_code_def:
  nth_code code co 0 = code /\
  nth_code code co (SUC k) =
    let (cfg,exp,aux) = co 0 in
    let (g',exp',aux') = clos_call$compile_inc (FST cfg) (exp,aux) in
      nth_code (code |++ aux') (shift_seq 1 co) k -/
def nth_code {α β : Type} (code : Aux.Code) (co : Nat → (num_set × α) × List exp × β) : Nat → Aux.Code
  | 0 => code
  | k+1 => nth_code (FUPDATE_LIST code (clos_call.compile_inc (co 0).1.1 (co 0).2).2.2) (misc.shift_seq 1 co) k
/- HOL4: Definition state_syntax_def:
  state_syntax f ((g,xs):calls_state) = EVERY (\(x1,x2,x3). f x3) xs -/
def state_syntax (f : exp → Prop) (g : calls_state) := EVERY (fun x => f x.2.2) g.2

end clos_callProof
namespace Aux.M10PartC
open HOL closLang clos_call backend_common sptree
open closSem closProps clos_callProof

theorem makeLookup {α : Type} {d : spt α} {c g} (h : make_g d c = some g)
    (k : Nat) (x : Nat × exp) :
    ALOOKUP g.2 k = some x ↔
    IMAGE Nat.succ (domain d) k ∧ ∃ md, FLOOKUP c k = some (x.1,x.2,md) := by
  unfold make_g at h
  split at h <;> try contradiction
  rename_i sub
  cases h
  let f (k : Nat) := let p := THE (FLOOKUP c k); (p.1,p.2.1)
  have eq (l : List (Nat × α)) :
      ALOOKUP (l.map (fun z => (z.1+1,f (z.1+1)))) k = some x ↔
      (∃ i, k = i+1 ∧ i ∈ l.map Prod.fst) ∧ f k = x := by
    induction l with
    | nil => simp [ALOOKUP]
    | cons p l ih =>
      simp only [List.map_cons, ALOOKUP,List.mem_cons]
      split <;> grind
  rw [eq]
  have dom (i : Nat) : i ∈ (toAList d).map Prod.fst ↔ domain d i := misc.toAList_domain d i
  simp only [dom]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨h,?_⟩
    have hs := sub k h
    cases hl : FLOOKUP c k with
    | none => unfold FLOOKUP at hl; simp [FDOM,hl] at hs
    | some p =>
      simp only [f,hl,THE] at e
      rw [← e]
      exact ⟨_,rfl⟩
  · rintro ⟨h,md,e⟩
    exact ⟨h,by simp [f,e,THE]⟩

theorem appendLook {α β : Type} (xs ys : List (α × β)) (k : α) :
    ALOOKUP (xs ++ ys) k = (ALOOKUP xs k).or (ALOOKUP ys k) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p; rw [List.cons_append,ALOOKUP,ALOOKUP]
    split <;> first | rfl | exact ih

theorem callList (xs g) : calls xs g = calls_sing_list xs g := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    cases xs <;> simp [calls,calls_sing_list,ih]

theorem extendCalls (xs : List exp) (g : calls_state) (r : List (Nat × Nat × exp)) :
    let p := calls xs g
    calls xs (g.1,g.2++r) = (p.1,p.2.1,p.2.2++r) := by
  let ext := fun a : calls_state => (a.1,a.2 ++ r)
  have ins (l n s) : insert_each l n (ext s) = ext (insert_each l n s) := by
    induction n generalizing l s with
    | zero => rfl
    | succ n ih =>
      obtain ⟨d,a⟩ := s
      exact ih (l+2) (sptree.insert l () d,a)
  have cd (l : Nat) (fs : List (Nat × exp)) (s : calls_state) :
      code_list l fs (ext s) = ext (code_list l fs s) := by
    induction fs generalizing l s with
    | nil => rfl
    | cons p fs ih =>
      obtain ⟨d,a⟩ := s
      cases p
      exact ih (l+2) (d,(l+1,_,_)::a)
  simp only [callList]
  change calls_sing_list xs (ext g) = ((calls_sing_list xs g).1,ext (calls_sing_list xs g).2)
  apply calls_sing_list.induct
    (motive_1 := fun x g => calls_sing x (ext g) = ((calls_sing x g).1,ext (calls_sing x g).2))
    (motive_2 := fun fs g => clos_call.Aux.calls_fns fs (ext g) =
      ((clos_call.Aux.calls_fns fs g).1,ext (clos_call.Aux.calls_fns fs g).2))
    (motive_3 := fun xs g => calls_sing_list xs (ext g) =
      ((calls_sing_list xs g).1,ext (calls_sing_list xs g).2))
  all_goals intros
  all_goals simp_all +zetaDelta only [calls_sing_list,calls_sing,clos_call.Aux.calls_fns,ins,cd,
    ite_true,ite_false,true_and,and_true]
  all_goals try rfl
  all_goals try (simp_all [ext] <;> split <;> simp_all)

theorem foldKeys {α : Type} (t : spt α) (i : Nat) (acc : List (Nat × α))
    (ha : (acc.map Prod.fst).Nodup)
    (dis : ∀ k, i + lrnext i * k ∉ acc.map Prod.fst) :
    ((foldi (fun k v a => (k,v)::a) i acc t).map Prod.fst).Nodup := by
  have pos (n : Nat) : 0 < lrnext n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [Aux.lrnext_eq]
      split
      · simp
      · have := ih ((n-1)/2) (by omega); omega
  have shift (i n m : Nat) :
      i + lrnext i + lrnext (i+lrnext i)*n ≠
      i + 2*lrnext i + lrnext (i+2*lrnext i)*m := by
    rw [(Aux.lrnext_add i).1,(Aux.lrnext_add i).2]
    have h : lrnext i * (1+2*n) ≠ lrnext i * (2+2*m) :=
      fun e => (show 1+2*n ≠ 2+2*m by omega) (Nat.eq_of_mul_eq_mul_left (pos i) e)
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm (lrnext i) 2,← Nat.mul_assoc] at h
    omega
  induction t generalizing i acc with
  | LN => exact ha
  | LS a => simpa [foldi,ha] using dis 0
  | BN a b ia ib | BS a _ b ia ib =>
    have left := ia (i+2*lrnext i) acc ha (by
      intro k
      simpa [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (lrnext i) 2,
        (Aux.lrnext_add i).2,Nat.add_assoc] using dis (2+2*k))
    have center : i ∉ (foldi (fun k v a => (k,v)::a) (i+2*lrnext i) acc a).map Prod.fst := by
      rw [Aux.mem_foldi]
      rintro (⟨k,_,e⟩|h)
      · have := pos i; omega
      · exact dis 0 (by simpa using h)
    rw [foldi]
    apply ib
    · first | exact left | exact List.nodup_cons.mpr ⟨center,left⟩
    · intro k
      have h : i+lrnext i+lrnext (i+lrnext i)*k ∉ acc.map Prod.fst := by
        simpa [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (lrnext i) 2,
          (Aux.lrnext_add i).1,Nat.add_assoc] using dis (1+2*k)
      simp only [List.map_cons,List.mem_cons,Aux.mem_foldi]
      have := pos i
      grind

theorem callState (R : calls_state → calls_state → Prop)
    (re : ∀ g, R g g) (tr : ∀ a b c, R a b → R b c → R a c)
    (ins : ∀ p n g, R g (insert_each p n g))
    (add : ∀ k e g, R g (g.1, (k,e)::g.2))
    (xs g) : R g (calls xs g).2 := by
  have cd (l : Nat) (fs : List (Nat × exp)) (s : calls_state) : R s (code_list l fs s) := by
    induction fs generalizing l s with
    | nil => exact re _
    | cons p fs ih =>
      cases p; cases s
      rw [code_list]
      exact tr _ _ _ (add _ _ _) (ih _ _)
  rw [callList]
  apply calls_sing_list.induct
    (motive_1 := fun x g => R g (calls_sing x g).2)
    (motive_2 := fun fs g => R g (clos_call.Aux.calls_fns fs g).2)
    (motive_3 := fun xs g => R g (calls_sing_list xs g).2)
  all_goals intros
  all_goals try simp_all only [calls_sing_list,calls_sing,clos_call.Aux.calls_fns]
  all_goals try simp only [ite_true,ite_false,true_and]
  all_goals try (first | assumption | apply re | exact tr _ _ _ (by assumption) (by assumption) |
    exact tr _ _ _ (tr _ _ _ (by assumption) (by assumption)) (by assumption); done)
  all_goals try ((repeat' split) <;> first | contradiction | exact tr _ _ _ (by assumption) (by assumption))
  all_goals simp_all +zetaDelta only [ite_true,ite_false]
  case case12 =>
    rename_i h
    exact tr _ _ _ (tr _ _ _ (ins _ _ _) h) (add _ _ _)
  case case14 =>
    rename_i h1 h2
    exact tr _ _ _ (tr _ _ _ (tr _ _ _ (ins _ _ _) h1) (cd _ _ _)) h2
  all_goals first | assumption | exact tr _ _ _ (by assumption) (by assumption)

theorem subRefl {α : Type} (s : spt α) : subspt s s := by
  induction s <;> simp [subspt, spt_left, spt_center, spt_right, *]

theorem unitIns (t : spt _root_.Unit) (n : Nat) : subspt t (sptree.insert n () t) := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      cases t <;> simp [sptree.insert,subspt,spt_center,spt_left,spt_right,subRefl]
    have r := ih ((n-1)/2) (by omega)
    cases t <;> rw [sptree.insert] <;> simp only [h,if_false] <;>
      split <;> simp [subspt,spt_left,spt_right,spt_center,subRefl,r]

theorem callLift {g l c g' l' c'}
    (hs : ∀ q, subg q g → subg q g')
    (hl : SUBSET l l')
    (hc : ∀ xs, code_includes xs c → code_includes xs c') {k fs gs}
    (h : recclosure_rel g l c k fs gs) : recclosure_rel g' l' c' k fs gs := by
  obtain ⟨q,a,b,d,e,r⟩ := h
  refine ⟨q,a,b,d,e,?_⟩
  dsimp only at r ⊢
  split at r
  · rw [if_pos (by assumption)]
    exact ⟨r.1,hs _ r.2.1,fun x hx => hl x (r.2.2.1 x hx),hc _ r.2.2.2⟩
  · rw [if_neg (by assumption)]
    exact ⟨r.1,hs _ r.2.1,fun x hx => hl x (r.2.2.1 x hx),
      fun x hx => hl x (r.2.2.2.1 x hx),hc _ r.2.2.2.2⟩

theorem vrLift {g l c g' l' c'}
    (f : ∀ k fs gs, recclosure_rel g l c k fs gs → recclosure_rel g' l' c' k fs gs)
    {x y} (h : v_rel g l c x y) : v_rel g' l' c' x y := by
  apply v_rel.rec
    (motive_1 := fun x y _ => v_rel g' l' c' x y)
    (motive_2 := fun xs ys _ => clos_callProof.Aux.vs g' l' c' xs ys)
    (motive_3 := fun x y a es _ => clos_callProof.Aux.env g' l' c' x y a es)
    (t := h)
  all_goals intros
  all_goals first
    | exact .num _
    | exact .word _
    | exact .bytes _
    | exact .ptr _ _
    | exact .block _ (by assumption)
    | exact .closure (f _ _ _ (by assumption)) (by assumption) (by assumption)
    | exact .recclosure _ (f _ _ _ (by assumption)) (by assumption) (by assumption)
    | exact .nil
    | exact .cons (by assumption) (by assumption)
    | exact .same _ _ (by assumption)
    | exact .diff (by assumption) (by assumption) (by assumption) (by assumption)

theorem wfLift {g l c g' l' c'}
    (f : ∀ k fs gs, recclosure_rel g l c k fs gs → recclosure_rel g' l' c' k fs gs)
    (x : v) : wfv g l c x → wfv g' l' c' x := by
  apply wfv.induct
    (motive_1 := fun x => wfv g l c x → wfv g' l' c' x)
    (motive_2 := fun xs => clos_callProof.Aux.all g l c xs → clos_callProof.Aux.all g' l' c' xs)
  all_goals intros
  all_goals simp_all only [wfv,clos_callProof.Aux.all] <;> grind

theorem envStep {α β : Type} [Nonempty α] [Nonempty β] (R : α → β → Prop)
    (n : Nat) (xs : List α) (ys : List β) (a b : Nat) (es fs : clos_callProof.Aux.Fns)
    (shift : ∀ i, EXISTS (fun z => fv1 (z.1+b+(n+i)) z.2) fs →
      EXISTS (fun z => fv1 (z.1+a+i) z.2) es)
    (h : env_rel R (DROP n xs) (DROP n ys) a es)
    (r : LIST_REL R (TAKE n xs) (TAKE n ys)) (hx : n ≤ xs.length) (hy : n ≤ ys.length) :
    env_rel R xs ys b fs := by
  induction n generalizing xs ys b with
  | zero =>
    simp only [DROP,List.drop_zero] at h
    unfold env_rel at *
    split at h <;> simp only [*, if_true, if_false]
    exact fun i hi => h i (shift i (by simpa using hi))
  | succ n ih =>
    cases xs <;> cases ys <;> simp only [List.length_nil,List.length_cons] at hx hy <;> try omega
    rename_i x xs y ys
    have q := ih xs ys (b+1) (fun i hi => shift i (by
      simpa only [Nat.add_assoc,Nat.succ_add,Nat.one_add] using hi)) h r.2 (by omega) (by omega)
    unfold env_rel at *
    simp only [List.length_cons,Nat.succ.injEq]
    split at q
    · rw [if_pos (by assumption)]
      exact ⟨r.1,q⟩
    · rw [if_neg (by assumption)]
      intro i hi
      cases i with
      | zero => exact ⟨by omega,by omega,r.1⟩
      | succ i =>
        obtain ⟨lx,ly,z⟩ := q i (by simpa only [Nat.add_assoc,Nat.one_add,Nat.succ_add] using hi)
        exact ⟨by omega,by omega,z⟩

theorem locPerm {α β : Type} (ls : List (α × exp)) (n : Nat)
    (r : β × List (Nat × α × exp)) :
    List.Perm (code_locs ((code_list n ls r).2.map (Prod.snd ∘ Prod.snd)))
      (code_locs (r.2.map (Prod.snd ∘ Prod.snd) ++ ls.map Prod.snd)) := by
  induction ls generalizing n r with
  | nil => simp [code_list]
  | cons a ls ih =>
    cases a; cases r
    rw [code_list]
    apply (ih _ _).trans
    simp only [List.map_cons, Function.comp_apply, List.cons_append]
    rw [code_locs_cons,code_locs_append,code_locs_append,code_locs_cons _ (List.map Prod.snd ls)]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

theorem distinct {α : Type} (xs : List α) : ALL_DISTINCT xs ↔ xs.Nodup := by
  induction xs <;> simp [ALL_DISTINCT, *]

theorem optRefs {α β γ : Type} [Nonempty β] [Nonempty γ] {r : β → γ → Prop}
    {f : fmap α β} {g : fmap α γ} (h : fmap_rel r f g) (n : α) :
    OPTREL r (FLOOKUP f n) (FLOOKUP g n) := by
  have e := congrFun h.1 n
  have k := h.2 n
  unfold FLOOKUP
  cases hf : f.look n <;> cases hg : g.look n <;> simp_all [OPTREL,FDOM,FAPPLY]

theorem callSimple (g l code) : simple_val_rel (v_rel g l code) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x n; constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .num n
  · intro x p n; constructor
    · intro h; cases h
      rename_i xs h
      refine ⟨xs,rfl,?_⟩
      induction xs generalizing p with
      | nil => cases h; trivial
      | cons a xs ih => cases h with | cons hr hs => exact ⟨hr,ih _ hs⟩
    · rintro ⟨xs,rfl,h⟩
      apply v_rel.block
      induction xs generalizing p with
      | nil => cases p <;> first | exact .nil | contradiction
      | cons a xs ih =>
        cases p with
        | nil => contradiction
        | cons b ys => exact .cons h.1 (ih ys h.2)
  · intro x w; constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .word w
  · intro x w; constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .bytes w
  · intro x p b; constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .ptr b p
  · intro _ _ _ _ _ _ h; cases h; trivial
  · intro _ _ _ _ _ _ h; cases h; trivial

theorem callBlock (g l c t xs) :
    wfv g l c (.Block t xs) ↔ EVERY (wfv g l c) xs := by
  rw [wfv]
  induction xs <;> simp [clos_callProof.Aux.all, EVERY, *]

theorem callOracle {α β : Type} (k : Nat) (code : clos_callProof.Aux.Code)
    (co : Nat → (num_set × α) × List exp × β) (gs : Nat → calls_state)
    (h : co_ok code co gs (k+1)) : ∃ c, make_g (co k).1.1 c = some (gs k) := by
  induction k generalizing code co gs with
  | zero => exact ⟨code,h.2.1⟩
  | succ k ih => exact ih _ (misc.shift_seq 1 co) (misc.shift_seq 1 gs) h.2.2.2.2.2.2.2

theorem lookupExt {α β : Type} [Nonempty β] {f g : fmap α β}
    (h : SUBMAP f g) {x y} (e : FLOOKUP f x = some y) : FLOOKUP g x = some y := by
  unfold FLOOKUP at *
  obtain ⟨a,b⟩ := h x (by simp [FDOM,e])
  cases he : g.look x <;> simp_all [FDOM, FAPPLY]

theorem genCons {α : Type} (f : Nat → α) (n : Nat) :
    GENLIST f (n+1) = f 0 :: GENLIST (fun i => f (i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [GENLIST, ih, SNOC, GENLIST]

theorem evMem {α : Type} (P : α → Prop) (xs : List α) :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp [EVERY, *]

theorem genVarMem {t i n x} (h : x ∈ GENLIST_Var t i n) :
    ∃ k, x = Var t k := by
  induction n generalizing i with
  | zero => simp [GENLIST_Var] at h
  | succ n ih =>
    simp [GENLIST_Var] at h
    rcases h with h|h
    · exact ih h
    · exact ⟨_,h⟩


theorem subTrans {α : Type} (s t u : spt α) :
    subspt s t → subspt t u → subspt s u := by
  have proj (x y : spt α) (h : subspt x y) :
      subspt (spt_left x) (spt_left y) ∧ subspt (spt_right x) (spt_right y) ∧
      ∀ a, spt_center x = some a → spt_center y = some a := by
    cases x <;> simp_all [subspt, spt_left, spt_right, spt_center]
  induction s generalizing t u <;> intro h k <;>
    obtain ⟨l,r,c⟩ := proj t u k <;> simp only [subspt] at h ⊢ <;> grind

theorem elMem {α : Type} [Nonempty α] (i : Nat) (xs : List α)
    (h : i < xs.length) : EL i xs ∈ xs := by
  induction i generalizing xs with
  | zero => cases xs <;> simp_all [EL, HD]
  | succ i ih =>
    cases xs with
    | nil => simp at h
    | cons x xs => exact List.mem_cons_of_mem x (ih xs (by simpa using h))

theorem relMono {α β : Type} {P Q : α → β → Prop} {xs : List α} {ys : List β}
    (h : LIST_REL P xs ys) (f : ∀ x ∈ xs, ∀ y ∈ ys, P x y → Q x y) : LIST_REL Q xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact h
  | cons x xs ih =>
    cases ys with
    | nil => exact h
    | cons y ys =>
      exact ⟨f x (by simp) y (by simp) h.1,
        ih h.2 fun a ha b hb => f a (by simp [ha]) b (by simp [hb])⟩

end Aux.M10PartC
namespace clos_callProof
open HOL closLang closSem closProps backend_common backendProps clos_call Aux.M10PartC
set_option maxHeartbeats 4000000

open db_vars (has_var)
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel exc_rel)
open ffi (Fail)
local infixl:65 " ∪ₛ " => HOL.UNION
local infixl:65 " ∖ₛ " => HOL.DIFF
local infix:50 " ⊆ₛ " => HOL.SUBSET
local infix:50 " ⊑ₘ " => HOL.SUBMAP
local infixl:70 " +ₘ " => HOL.FUPDATE_LIST
local infixl:65 " ∪ₘ " => HOL.FUNION

/- HOL4: ∀n t i. code_locs (GENLIST_Var t i n) = [] -/
theorem code_locs_GENLIST_Var :
    ∀ n t i, code_locs (GENLIST_Var t i n) = [] := by
  intro n t i
  induction n generalizing i <;> simp [GENLIST_Var, code_locs_append, code_locs, *]

/- HOL4: ∀n tra i. fv v (GENLIST_Var tra i n) ⇔ v < n -/
theorem fv_GENLIST_Var_tra :
    ∀ v,
      ∀ n tra i, fv v (GENLIST_Var tra i n) ↔ v < n := by
  intro v n t i
  induction n generalizing i <;> simp [GENLIST_Var, fv_append, fv, *] <;> omega

/- HOL4: ∀n tr i.
   evaluate (GENLIST_Var tr i n,env,s) =
   if n ≤ LENGTH env then (Rval (TAKE n env),s)
   else (Rerr (Rabort Rtype_error),s) -/
theorem evaluate_GENLIST_Var_tra {κ φ : Type} :
    ∀ env (s : state κ φ),
      ∀ n tr i,
      evaluate (GENLIST_Var tr i n,env,s) =
      if n ≤ List.length env then (Rval (TAKE n env),s) else (Rerr (Rabort Rtype_error),s) := by
  intro env s n t i
  have eq : GENLIST_Var t i n = GENLIST (Var t) n := by
    have sn (x : exp) (xs : List exp) : SNOC x xs = xs ++ [x] := by
      induction xs <;> simp [SNOC, *]
    induction n generalizing i <;> simp [GENLIST_Var, GENLIST, sn, *]
  rw [eq]
  exact evaluate_GENLIST_Var n env s

/- HOL4: !xs. (!x. MEM x xs ==> (P x <=> Q x)) ==>
         (EXISTS P xs <=> EXISTS Q xs) -/
theorem IMP_EXISTS_IFF {α : Type} :
    ∀ (P Q : α → Prop),
      ∀ xs, (∀ x, MEM x xs → (P x ↔ Q x)) →
      (EXISTS P xs ↔ EXISTS Q xs) := by
  intro P Q xs
  induction xs with
  | nil => simp [EXISTS]
  | cons x xs ih =>
    intro h
    rw [EXISTS, EXISTS, h x (by simp [MEM]), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/- HOL4: !xs.
    let (ys,l) = free xs in
      !n. (fv n ys = has_var n l) /\
          (fv n xs = has_var n l) -/
theorem free_thm :
    ∀ xs, (let (ys,l) := free xs; ∀ n, (fv n ys ↔ has_var n l) ∧ (fv n xs ↔ has_var n l)) := by
  intro xs
  have eq (es : List exp) : free es = free_list es := by
    induction es with
    | nil => rfl
    | cons x es ih =>
      cases es with
      | nil =>
        simp [free,free_list,db_vars.mk_Union]
      | cons y ys => rw [free,ih]; rfl
  have hu (n a b) : has_var n (db_vars.mk_Union a b) ↔ has_var n a ∨ has_var n b := by
    unfold db_vars.mk_Union
    split <;> try split
    all_goals simp_all [has_var]
  have cs (n x es) : fv n (x::es) ↔ fv n [x] ∨ fv n es := fv_cons
  have len (es) : (free_list es).1.length = es.length := by
    induction es <;> simp [free_list, *]
  let prop (fs : List (Nat × exp)) m n := ∃ z ∈ fs, fv (n+z.1+m) [z.2]
  have pc (z : Nat × exp) fs m n : prop (z::fs) m n ↔ fv (n+z.1+m) [z.2] ∨ prop fs m n := by
    simp only [prop,List.mem_cons]; grind
  rw [eq]
  suffices h : ∀ n, (fv n (free_list xs).1 ↔ has_var n (free_list xs).2) ∧
      (fv n xs ↔ has_var n (free_list xs).2) by exact h
  apply free_list.induct
    (motive_1 := fun x => ∀ n, (fv n [(free_sing x).1] ↔ has_var n (free_sing x).2) ∧
      (fv n [x] ↔ has_var n (free_sing x).2))
    (motive_3 := fun es => ∀ n, (fv n (free_list es).1 ↔ has_var n (free_list es).2) ∧
      (fv n es ↔ has_var n (free_list es).2))
    (motive_2 := fun m fs => let r := clos_call.Aux.free_letrec m fs
      r.length = fs.length ∧ ∀ n, (prop (r.map Prod.fst) m n ↔ has_var n (db_vars.list_mk_Union (r.map Prod.snd))) ∧
        (prop fs m n ↔ has_var n (db_vars.list_mk_Union (r.map Prod.snd))))
  all_goals intros
  all_goals try simp only [free_sing,free_list,clos_call.Aux.free_letrec,fv,has_var,hu,len,LENGTH,
      List.map_cons,List.map_nil,List.length_cons,List.length_nil,db_vars.list_mk_Union,pc,Nat.add_assoc]
  all_goals try (grind only)
  case case9 =>
    rename_i ih1 ih2 n
    rw [List.length_map,ih2.1]
    simp only [prop,Nat.add_assoc,exists_prop] at ih2 ⊢
    exact ⟨or_congr (ih2.2 n).1 (ih1 _).1,or_congr (ih2.2 n).2 (ih1 _).2⟩
  case case14 =>
    simp +zetaDelta [clos_call.Aux.free_letrec,prop,db_vars.list_mk_Union,has_var]
  case case15 =>
    rename_i ih1 ih2 r
    simp only [r,clos_call.Aux.free_letrec,List.length_cons,List.map_cons,
      db_vars.list_mk_Union,hu,has_var,pc,ih2.1,Nat.add_assoc,true_and]
    intro n
    exact ⟨or_congr (ih1 _).1 (ih2.2 n).1,or_congr (ih1 _).2 (ih2.2 n).2⟩

/- HOL4: ∀g. ALL_DISTINCT (MAP FST (SND g)) ⇒ subg g g -/
theorem subg_refl {α β γ : Type} :
    ∀ g : spt α × List (β × γ), ALL_DISTINCT (List.map Prod.fst (Prod.snd g)) → subg g g := by
  intro g h
  exact ⟨subRefl _, fun _ _ h => h, h⟩

/- HOL4: ∀g1 g2 g3. subg g1 g2 ∧ subg g2 g3 ⇒ subg g1 g3 -/
theorem subg_trans {α β γ : Type} :
    ∀ g1 g2 g3 : spt α × List (β × γ), subg g1 g2 ∧ subg g2 g3 → subg g1 g3 := by
  rintro a b c ⟨h,k⟩
  exact ⟨subTrans _ _ _ h.1 k.1, fun i x hi => k.2.1 i x (h.2.1 i x hi), k.2.2⟩

/- HOL4: !xs. ALL_DISTINCT (MAP (λk. FST k + 1n) xs) =
         ALL_DISTINCT (MAP FST xs) -/
theorem ALL_DISTINCT_MAP_FST_ADD1 {α : Type} :
    ∀ xs : List (Nat × α), ALL_DISTINCT (List.map (fun k => Prod.fst k + 1) xs) =
      ALL_DISTINCT (List.map Prod.fst xs) := by
  intro xs
  induction xs <;> simp [ALL_DISTINCT, *]

/- HOL4: make_g d (code:num |-> num # closLang$exp # metadata) = SOME g ==> wfg g -/
theorem make_g_wfg {α : Type} :
    ∀ (d : spt α) code g,
      make_g d code = some g → wfg g := by
  intro d code g h
  unfold make_g at h
  split at h <;> cases h
  constructor
  · funext k
    simp only [LIST_TO_SET,List.map_map,Function.comp_def,IMAGE]
    apply propext
    have hm (x : Nat) : sptree.domain d x ↔ x ∈ (sptree.toAList d).map Prod.fst :=
      (misc.toAList_domain d x).symm
    simp [hm,eq_comm,and_comm]
  · simp only [List.map_map,Function.comp_def,ALL_DISTINCT_MAP_FST_ADD1]
    exact (distinct _).mpr (foldKeys d 0 [] (by simp) (by simp))

/- HOL4: make_g cfg (FEMPTY |++ add_metadata empty_metadata aux) = SOME new /\ wfg (cfg,aux) ==>
    subg (cfg,aux) new -/
theorem make_g_subg {α : Type} :
    ∀ (cfg : spt α) aux new,
      make_g cfg (FEMPTY +ₘ add_metadata empty_metadata aux) = some new ∧ wfg (cfg,aux) → subg (cfg,aux) new := by
  rintro d a g ⟨h,hw⟩
  have w := make_g_wfg _ _ _ h
  have hg : g.1 = d := by
    unfold make_g at h
    split at h <;> cases h; rfl
  refine ⟨by rw [hg]; exact subRefl _,?_,w.2⟩
  intro k x hk
  have hm := (misc.MEM_ALOOKUP _ _ _ hw.2).mpr hk
  apply (makeLookup h k x).mpr
  constructor
  · rw [← hw.1]
    exact List.mem_map.mpr ⟨_,hm,rfl⟩
  · refine ⟨empty_metadata,?_⟩
    have hd : ALL_DISTINCT ((add_metadata empty_metadata a).map Prod.fst) := by
      simpa [add_metadata,MAP,Function.comp_def] using hw.2
    unfold FLOOKUP
    rw [Aux.look_FUPDATE_LIST, Aux.ALOOKUP_reverse_distinct _ _ hd,
      (misc.MEM_ALOOKUP _ _ _ hd).mp (show MEM (k,x.1,x.2,empty_metadata) _ from
        List.mem_map.mpr ⟨_,hm,rfl⟩)]
    rfl

/- HOL4: !x1 x2 y1 y2 g0 g1.
      FST g0 = FST g1 /\ subg g0 g1 /\
      make_g x1 x2 = SOME g0 /\ make_g y1 y2 = SOME g1 ==> g0 = g1 -/
theorem make_g_make_g_eq {α : Type} :
    ∀ (x1 : spt α) x2 y1 y2 g0 g1, Prod.fst g0 = Prod.fst g1 ∧ subg g0 g1 ∧ make_g x1 x2 = some g0 ∧ make_g y1 y2 = some g1 → g0 = g1 := by
  rintro d c e f g h ⟨eq,s,hg,hh⟩
  have eg : g.1 = d := by
    unfold make_g at hg
    split at hg <;> cases hg; rfl
  have eh : h.1 = e := by
    unfold make_g at hh
    split at hh <;> cases hh; rfl
  have de := eg.symm.trans (eq.trans eh)
  clear eg eh
  subst e
  have ext (i : Nat) (hi : sptree.domain d i) : FLOOKUP c (i+1) = FLOOKUP f (i+1) ∨
      (THE (FLOOKUP c (i+1))).1 = (THE (FLOOKUP f (i+1))).1 ∧
      (THE (FLOOKUP c (i+1))).2.1 = (THE (FLOOKUP f (i+1))).2.1 := by
    have hc := hg
    unfold make_g at hc
    split at hc <;> try contradiction
    rename_i sub
    have hd := sub (i+1) ⟨i,rfl,hi⟩
    cases ec : FLOOKUP c (i+1) with
    | none => unfold FLOOKUP at ec; simp [FDOM,ec] at hd
    | some v =>
      have ht := (makeLookup hh _ _).mp (s.2.1 _ _
        ((makeLookup hg (i+1) (v.1,v.2.1)).mpr ⟨⟨i,rfl,hi⟩,_,ec⟩))
      obtain ⟨_,m,em⟩ := ht
      right; simp [em,THE]
  unfold make_g at hg hh
  split at hg <;> split at hh <;> cases hg <;> cases hh
  congr 1
  apply List.map_congr_left
  rintro ⟨i,v⟩ h
  have hi := (misc.toAList_domain d i).mp (List.mem_map.mpr ⟨_,h,rfl⟩)
  rcases ext i hi with he|⟨ha,hb⟩
  · simp [he]
  · simp [ha,hb]

/- HOL4: ALOOKUP (MAP (I ## I ## FST) xs) k =
  OPTION_MAP (I ## FST) (ALOOKUP xs k) -/
theorem ALOOKUP_without_metadata {α β γ δ : Type} :
    ∀ (xs : List (α × β × γ × δ)) k,
      ALOOKUP (List.map (PAIR_MAP I (PAIR_MAP I Prod.fst)) xs) k =
      OPTION_MAP (PAIR_MAP I Prod.fst) (ALOOKUP xs k) := by
  intro xs k
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,b,c,d⟩ := p
    simp only [List.map_cons, PAIR_MAP, I, ALOOKUP]
    split <;> first | rfl | exact ih

/- HOL4: make_g (r0:num_set) code = SOME g0 /\
    DISJOINT (FDOM code) (set (MAP FST progs1)) /\
    ALL_DISTINCT (MAP FST progs1) /\
    make_g r1 (code |++ progs1) = SOME g1 /\ subspt r0 r1 /\
    set (MAP FST progs1) SUBSET IMAGE SUC (domain r1) ==>
    subg (r1,MAP (I ## I ## FST) progs1 ⧺ SND g0) g1 -/
theorem make_g_IMP_subg :
    ∀ (r0 : num_set) code g0 progs1 r1 g1,
      make_g r0 code = some g0 ∧ DISJOINT (FDOM code) (LIST_TO_SET (List.map Prod.fst progs1)) ∧ ALL_DISTINCT (List.map Prod.fst progs1) ∧
      make_g r1 (code +ₘ progs1) = some g1 ∧ sptree.subspt r0 r1 ∧ LIST_TO_SET (List.map Prod.fst progs1) ⊆ₛ IMAGE Nat.succ (sptree.domain r1) →
      subg (r1,List.map (PAIR_MAP I (PAIR_MAP I Prod.fst)) progs1 ++ Prod.snd g0) g1 := by
  rintro d c g ps e f ⟨h,dis,hd,k,sub,im⟩
  refine ⟨?_,?_,(make_g_wfg _ _ _ k).2⟩
  · unfold make_g at k
    split at k <;> cases k; exact subRefl _
  · intro n x hx
    apply (makeLookup k _ _).mpr
    simp only [appendLook, ALOOKUP_without_metadata] at hx
    unfold FLOOKUP
    rw [Aux.look_FUPDATE_LIST, Aux.ALOOKUP_reverse_distinct _ _ hd]
    cases hp : ALOOKUP ps n with
    | some p =>
      rw [hp] at hx
      cases hx
      have hm := (misc.MEM_ALOOKUP _ _ _ hd).mpr hp
      exact ⟨im n (List.mem_map.mpr ⟨_,hm,rfl⟩),p.2.2,rfl⟩
    | none =>
      rw [hp] at hx
      obtain ⟨⟨j,he,hj⟩,md,hm⟩ := (makeLookup h n x).mp hx
      exact ⟨⟨j,he,misc.subspt_domain_SUBSET _ _ sub j hj⟩,md,hm⟩

/- HOL4: (∀x y. MEM x env1 ∧ MEM y env2 ∧ R x y ⇒ R' x y) ⇒
   env_rel R env1 env2 a es ⇒
   env_rel R' env1 env2 a es -/
theorem env_rel_mono {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (env1 : List α) (env2 : List β) R R' a es,
      (∀ x y, MEM x env1 ∧ MEM y env2 ∧ R x y → R' x y) → env_rel R env1 env2 a es → env_rel R' env1 env2 a es := by
  intro xs ys P Q a es f h
  unfold env_rel at *
  split at h
  · rw [if_pos (by assumption)]
    exact relMono h fun x hx y hy hp => f x y ⟨hx,hy,hp⟩
  · rw [if_neg (by assumption)]
    intro i hi
    obtain ⟨hx,hy,hp⟩ := h i hi
    exact ⟨hx,hy,f _ _ ⟨elMem i xs hx, elMem i ys hy,hp⟩⟩

/- HOL4: (∀x y. MEM x env1 ∧ MEM y env2 ⇒ (R x y ⇔ R' x y))
   ⇒ env_rel R env1 env2 a es = env_rel R' env1 env2 a es -/
theorem env_rel_cong {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (env1 : List α) (env2 : List β) R R' a es,
      (∀ x y, MEM x env1 ∧ MEM y env2 → (R x y ↔ R' x y)) → (env_rel R env1 env2 a es ↔ env_rel R' env1 env2 a es) := by
  intro xs ys P Q a es h
  exact ⟨env_rel_mono _ _ _ _ _ _ fun x y k => (h x y ⟨k.1,k.2.1⟩).mp k.2.2,
    env_rel_mono _ _ _ _ _ _ fun x y k => (h x y ⟨k.1,k.2.1⟩).mpr k.2.2⟩

/- HOL4: state_rel g l s t ⇒ s.max_app = t.max_app -/
theorem state_rel_max_app {κ φ : Type} :
    ∀ g l s (t : state κ φ),
      state_rel g l s t → s.max_app = t.max_app := by
  exact fun _ _ _ _ h => h.2.2.1

/- HOL4: state_rel g l s t ⇒ s.clock = t.clock -/
theorem state_rel_clock {κ φ : Type} :
    ∀ g l s (t : state κ φ),
      state_rel g l s t → s.clock = t.clock := by
  exact fun _ _ _ _ h => h.2.1

/- HOL4: state_rel g l s t ⇒ state_rel g l (s with clock := k) (t with clock := k) -/
theorem state_rel_with_clock {κ φ : Type} :
    ∀ g l s (t : state κ φ) k,
      state_rel g l s t → state_rel g l { s with clock := k } { t with clock := k } := by
  rintro g l s t k ⟨hf,_,hr⟩
  exact ⟨hf,rfl,hr⟩

/- HOL4: state_rel g l s t ∧ FLOOKUP s.refs k = SOME v ⇒
   ∃v'. FLOOKUP t.refs k = SOME v' ∧ ref_rel (v_rel g l t.code) v v' -/
theorem state_rel_flookup_refs {κ φ : Type} :
    ∀ g l s (t : state κ φ) k v,
      state_rel g l s t ∧ FLOOKUP s.refs k = some v → ∃ v', FLOOKUP t.refs k = some v' ∧ ref_rel (v_rel g l t.code) v v' := by
  rintro g l s t k v ⟨h,hv⟩
  obtain ⟨hd,hr⟩ := h.2.2.2.2.1
  unfold FLOOKUP at hv ⊢
  have hk : FDOM s.refs k := by simp [FDOM,hv]
  specialize hr k hk
  rw [← hd] at hk
  cases ht : t.refs.look k with
  | none => simp [FDOM,ht] at hk
  | some w => exact ⟨_,rfl,by simpa [FAPPLY,hv,ht] using hr⟩

/- HOL4: ∀loc fns g. FST (code_list loc fns g) = FST g -/
theorem FST_code_list {α β γ : Type} :
    ∀ loc (fns : List (α × β)) (g : γ × List (Nat × α × β)), Prod.fst (code_list loc fns g) = Prod.fst g := by
  intro loc fs g
  induction fs generalizing g loc with
  | nil => rfl
  | cons p fs ih => cases p; cases g; rw [code_list, ih]

/- HOL4: ∀p n g. SND (insert_each p n g) = SND g -/
theorem SND_insert_each {α : Type} :
    ∀ p n (g : num_set × α), Prod.snd (insert_each p n g) = Prod.snd g := by
  intro p n g
  induction n generalizing p g <;> cases g <;> simp [insert_each, *]

/- HOL4: ∀loc tra n. calls_list t n loc = MAPi (λi p. (FST p, Call t 0 (loc+2*i+1) (GENLIST_Var t 1 (FST p)))) -/
theorem calls_list_MAPi {α β : Type} :
    ∀ t,
      ∀ loc (_tra : β) n, @calls_list α t n loc = MAPi (fun i p => (Prod.fst p,Call t 0 (loc + 2 * i + 1) (GENLIST_Var t 1 (Prod.fst p)))) := by
  intro t loc tr n
  funext fs
  induction fs generalizing loc n with
  | nil => rfl
  | cons x xs ih =>
    cases x
    rw [calls_list, MAPi, ih]
    simp
    congr 2
    funext i z
    simp
    omega

/- HOL4: LENGTH (calls_list t n p fns) = LENGTH fns -/
theorem calls_list_length {α : Type} :
    ∀ t n p (fns : List (Nat × α)),
      List.length (calls_list t n p fns) = List.length fns := by
  intro t n p fs
  induction fs generalizing n p with
  | nil => rfl
  | cons x xs ih => cases x; simp [calls_list, ih]

/- HOL4: ∀p n g. domain (FST (insert_each p n g)) = set (GENLIST (λi. 2 * i + p) n) ∪ domain (FST g) -/
theorem domain_FST_insert_each {α : Type} :
    ∀ p n (g : num_set × α), sptree.domain (Prod.fst (insert_each p n g)) = LIST_TO_SET (GENLIST (fun i => 2 * i + p) n) ∪ₛ sptree.domain (Prod.fst g) := by
  intro p n g
  induction n generalizing p g with
  | zero =>
    funext k; simp [GENLIST,insert_each,UNION,LIST_TO_SET]
  | succ n ih =>
    cases g
    rw [insert_each,ih,genCons]
    have e : (fun i => 2 * (i+1) + p) = (fun i => 2*i + (p+2)) := by funext i; omega
    rw [e]
    funext k
    simp [UNION,LIST_TO_SET,Aux.domain_iff,Aux.lookup_insert]
    grind

/- HOL4: ∀loc fns g g'. SND g = SND g' ⇒
    SND (code_list loc fns g) = SND (code_list loc fns g') -/
theorem SND_code_list_change {α β γ δ : Type} :
    ∀ loc (fns : List (α × β)) (g : γ × List (Nat × α × β)) (g' : δ × List (Nat × α × β)), Prod.snd g = Prod.snd g' → Prod.snd (code_list loc fns g) = Prod.snd (code_list loc fns g') := by
  intro l fs g g' h
  induction fs generalizing l g g' with
  | nil => exact h
  | cons p fs ih =>
    cases p; cases g; cases g'
    rw [code_list, code_list]
    apply ih; simp_all

/- HOL4: ∀loc fns g.
    MAP FST (SND (code_list loc fns g)) =
    REVERSE (GENLIST (λi. loc + i*2 + 1) (LENGTH fns)) ++ MAP FST (SND g) -/
theorem MAP_FST_code_list {α β γ : Type} :
    ∀ loc (fns : List (α × β)) (g : γ × List (Nat × α × β)),
      List.map Prod.fst (Prod.snd (code_list loc fns g)) = List.reverse (GENLIST (fun i => loc + i * 2 + 1) (List.length fns)) ++ List.map Prod.fst (Prod.snd g) := by
  intro l fs g
  induction fs generalizing l g with
  | nil => simp [code_list, GENLIST]
  | cons p fs ih =>
    cases p; cases g
    rw [code_list, ih, List.length_cons, genCons]
    simp
    congr 3
    funext i; omega

/- HOL4: ∀loc fns g. SND (code_list loc fns g) =
   REVERSE(ZIP (GENLIST ($+ (loc+1) o $* 2) (LENGTH fns), fns)) ++ (SND g) -/
theorem SND_code_list_ZIP {α β γ : Type} :
    ∀ loc (fns : List (α × β)) (g : γ × List (Nat × α × β)), Prod.snd (code_list loc fns g) = List.reverse (ZIP (GENLIST (fun i => loc + 1 + 2 * i) (List.length fns),fns)) ++ Prod.snd g := by
  intro l fs g
  induction fs generalizing l g with
  | nil => simp [code_list, GENLIST, ZIP]
  | cons p fs ih =>
    cases p; cases g
    rw [code_list, ih, List.length_cons, genCons, ZIP]
    simp
    congr 4
    funext i; omega

/- HOL4: ∀loc fns g k.
    ALOOKUP (SND (code_list loc fns g)) k =
    case some i. i < LENGTH fns ∧ k = loc + 2*i+1 of
    | SOME i => SOME (EL i fns)
    | NONE => ALOOKUP (SND g) k -/
theorem ALOOKUP_code_list {α β γ : Type} [Nonempty α] [Nonempty β] :
    ∀ loc (fns : List (α × β)) (g : γ × List (Nat × α × β)) k,
      ALOOKUP (Prod.snd (code_list loc fns g)) k =
        match option_some (fun i => i < fns.length ∧ k = loc + 2 * i + 1) with
        | none => ALOOKUP g.2 k
        | some i => some (EL i fns) := by
  intro loc fs g k
  have spec (P : Nat → Prop) :
      match option_some P with
      | none => ∀ i, ¬P i
      | some i => P i := by
    unfold option_some
    by_cases h : ∃ x, P x
    · rw [dif_pos h]
      exact Classical.epsilon_spec h
    · rw [dif_neg h]
      exact fun i hi => h ⟨i,hi⟩
  induction fs generalizing loc g with
  | nil =>
    simp [code_list,option_some]
  | cons x fs ih =>
    obtain ⟨a,b⟩ := x
    obtain ⟨d,l⟩ := g
    rw [code_list,ih,List.length_cons]
    have h := spec (fun i => i < fs.length ∧ k = loc + 2 + 2 * i + 1)
    have t := spec (fun i => i < fs.length + 1 ∧ k = loc + 2 * i + 1)
    cases e : option_some (fun i => i < fs.length ∧ k = loc + 2 + 2 * i + 1) <;>
      cases f : option_some (fun i => i < fs.length + 1 ∧ k = loc + 2 * i + 1) <;>
      simp only [e,f,ALOOKUP] at h t ⊢
    · rw [if_neg (by specialize t 0; omega)]
    · rename_i i
      cases i with
      | zero => rw [if_pos (by omega)]; rfl
      | succ i => specialize h i; omega
    · rename_i i; specialize t (i+1); omega
    · rename_i i j
      rw [show j = i + 1 by omega]; rfl

/- HOL4: ∀p n g. subspt (FST g) (FST (insert_each p n g)) -/
theorem insert_each_subspt {α : Type} :
    ∀ p n (g : num_set × α), sptree.subspt (Prod.fst g) (Prod.fst (insert_each p n g)) := by
  intro p n g
  induction n generalizing p g with
  | zero => exact subRefl _
  | succ n ih =>
    obtain ⟨t,a⟩ := g
    rw [insert_each]
    exact subTrans _ _ _ (unitIns t p) (ih (p+2) (sptree.insert p () t,a))

/- HOL4: ∀loc fns g. IS_SUFFIX (SND (code_list loc fns g)) (SND g) -/
theorem code_list_IS_SUFFIX {α β γ : Type} :
    ∀ loc (fns : List (α × β)) (g : γ × List (Nat × α × β)), IS_SUFFIX (Prod.snd (code_list loc fns g)) (Prod.snd g) := by
  intro loc fs g
  exact ⟨_, SND_code_list_ZIP loc fs g⟩

/- HOL4: ∀xs g0 ys g. calls xs g0 = (ys,g) ⇒ subspt (FST g0) (FST g) -/
theorem calls_subspt :
    ∀ xs g0 ys g, calls xs g0 = (ys,g) → sptree.subspt (Prod.fst g0) (Prod.fst g) := by
  intro xs g ys f h
  have e := callState (fun a b => sptree.subspt a.1 b.1)
    (fun _ => subRefl _) (fun _ _ _ => subTrans _ _ _)
    (fun p n s => insert_each_subspt p n s) (fun _ _ _ => subRefl _) xs g
  rw [h] at e; exact e

/- HOL4: ∀xs g0 ys g. calls xs g0 = (ys,g) ⇒
      IMAGE SUC (domain (FST g0)) SUBSET IMAGE SUC (domain (FST g)) /\
      set (MAP FST (SND g0)) SUBSET set (MAP FST (SND g)) /\
      set (MAP FST (SND g)) SUBSET
        IMAGE SUC (domain (FST g)) UNION set (MAP FST (SND g0)) -/
end clos_callProof
namespace Aux.M10PartC
open HOL closLang clos_call backend_common sptree closProps clos_callProof
set_option maxHeartbeats 2000000

def tally (l : List Nat) (g h : calls_state) : Prop :=
  ∃ ns : List Nat, ns ⊆ l ∧ (l.Nodup → ns.Nodup) ∧
    (∀ i, domain h.1 i ↔ i ∈ ns ∨ domain g.1 i) ∧
    h.2.map Prod.fst = ns.map Nat.succ ++ g.2.map Prod.fst

theorem tallyJoin {a b : List Nat} {g h k : calls_state}
    (x : tally a g h) (y : tally b h k) : tally (a ++ b) g k := by
  obtain ⟨m,hm,md,me,ml⟩ := x
  obtain ⟨n,hn,nd,ne,nl⟩ := y
  refine ⟨n++m,?_,?_,?_,by simp [nl,ml]⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (fun z => List.mem_append_right _ (hn z))
      (fun z => List.mem_append_left _ (hm z))
  · intro hd
    obtain ⟨ad,bd,dis⟩ := List.nodup_append.mp hd
    exact List.nodup_append.mpr ⟨nd bd,md ad,fun _ u _ v e => dis _ (hm v) _ (hn u) e.symm⟩
  · intro i; rw [ne,me,List.mem_append]; grind

theorem tallySkip (a : List Nat) (g : calls_state) : tally a g g :=
  ⟨[],by simp,by simp,by simp,rfl⟩

theorem tallySwap {a b : List Nat} {g h : calls_state} (x : tally (a ++ b) g h) :
    tally (b ++ a) g h := by
  obtain ⟨n,hn,nd,ne,nl⟩ := x
  exact ⟨n,fun _ z => List.perm_append_comm.subset (hn z),
    fun d => nd (List.perm_append_comm.nodup_iff.mp d),ne,nl⟩

theorem tallyBlock {a : List Nat} {g h : calls_state} (l n : Nat) (fs : List (Nat × exp))
    (e : fs.length = n) (x : tally a (insert_each l n g) h) :
    tally (a ++ GENLIST (fun i => l + 2*i) n) g (code_list l fs h) := by
  obtain ⟨m,hm,md,me,ml⟩ := x
  let ns := GENLIST (fun i => l + 2*i) n
  have eq : GENLIST (fun i => l + i*2 + 1) n = ns.map Nat.succ := by
    unfold ns
    clear me ml e
    induction n with
    | zero => rfl
    | succ n ih =>
      have sn (z : Nat) (xs : List Nat) : (SNOC z xs).map Nat.succ = SNOC z.succ (xs.map Nat.succ) := by
        induction xs <;> simp [SNOC, *]
      rw [GENLIST,GENLIST,sn,ih,Nat.mul_comm n]
  refine ⟨ns.reverse ++ m,?_,?_,?_,?_⟩
  · intro i hi
    simp only [List.mem_append,List.mem_reverse] at hi ⊢
    exact hi.elim Or.inr (fun z => Or.inl (hm z))
  · intro hd
    obtain ⟨ad,bd,dis⟩ := List.nodup_append.mp hd
    exact List.nodup_append.mpr ⟨(List.reverse_perm _).nodup_iff.mpr bd,md ad,
      fun _ u _ v e => dis _ (hm v) _ (List.mem_reverse.mp u) e.symm⟩
  · intro i
    rw [FST_code_list,me,domain_FST_insert_each]
    rw [show (fun j => 2*j+l) = (fun j => l+2*j) by funext j; omega]
    simp only [ns,List.mem_append,List.mem_reverse,UNION,LIST_TO_SET]
    grind
  · rw [MAP_FST_code_list,e,eq,ml,SND_insert_each]
    simp

open closSem

theorem atCall (fs : List (Nat × exp)) (k n i t) (hi : i < fs.length) :
    EL i (calls_list t n k fs) =
      ((EL i fs).1,Call t 0 (2*i+k+1) (GENLIST_Var t 1 (EL i fs).1)) := by
  induction fs generalizing k n i with
  | nil => simp at hi
  | cons z fs ih =>
    cases z
    rw [calls_list]
    cases i with
    | zero => simp [EL,HD]
    | succ i =>
      simp only [EL,TL]
      rw [show 2 * (i+1) + k = 2*i + (k+2) by omega]
      exact ih _ _ _ (by simpa using hi)

theorem arity (g l c k fs gs) (r : recclosure_rel g l c k fs gs) :
    gs.length = fs.length ∧ ∀ i, i < fs.length → (EL i gs).1 = (EL i fs).1 := by
  obtain ⟨u,_,_,_,_,h⟩ := r
  dsimp only at h
  split at h
  · obtain ⟨t,n,rfl⟩ := h.1
    clear h
    refine ⟨calls_list_length ..,?_⟩
    intro i hi
    rw [atCall _ _ _ _ _ hi]
  · rw [h.1]
    have len (a s) : (calls_sing_list a s).1.length = a.length := by
      induction a generalizing s <;> simp [calls_sing_list, *]
    have zip (a : List (Nat × exp)) (b : List exp) (e : b.length = a.length) :
        (ZIP (a.map Prod.fst,b)).length = a.length ∧
        ∀ i, i < a.length → (EL i (ZIP (a.map Prod.fst,b))).1 = (EL i a).1 := by
      induction a generalizing b with
      | nil => simp [ZIP]
      | cons z a ih =>
        cases b with
        | nil => simp at e
        | cons x b =>
          obtain ⟨hl,hv⟩ := ih b (by simpa using e)
          rw [List.map_cons,ZIP]
          refine ⟨by simp [hl],?_⟩
          intro i hi
          cases i with
          | zero => rfl
          | succ i => exact hv i (by simpa using hi)
    exact zip _ _ (by simp [callList,len])

theorem vsList {g l c a b} (h : clos_callProof.Aux.vs g l c a b) :
    LIST_REL (v_rel g l c) a b := by
  induction a generalizing b with
  | nil => cases h; trivial
  | cons x a ih =>
    cases h with
    | cons r s => exact ⟨r,ih s⟩

theorem llen {α β : Type} {R : α → β → Prop} {a b} (h : LIST_REL R a b) :
    a.length = b.length := by
  induction a generalizing b <;> cases b <;> simp_all [LIST_REL] <;> grind

theorem lookupRec {g l c k fs gs i} (r : recclosure_rel g l c k fs gs)
    (hi : i < fs.length) (hl : 2*i+k ∉ l) :
    ∃ a u h t, calls (fs.map Prod.snd) u = (a,h) ∧ i < a.length ∧
    subg (code_list k (ZIP (fs.map Prod.fst,a)) h) g ∧
    ALOOKUP g.2 (2*i+k+1) = some ((EL i fs).1, EL i a) ∧
    (EL i gs).2 = Call t 0 (2*i+k+1) (GENLIST_Var t 1 (EL i fs).1) ∧
    code_includes (code_list k (ZIP (fs.map Prod.fst,a)) h).2 c := by
  obtain ⟨u,_,_,_,_,h⟩ := r
  dsimp only at h
  split at h
  · obtain ⟨⟨t,n,rfl⟩,hs,_,hc⟩ := h
    let s := insert_each k fs.length u
    let a := (calls (fs.map Prod.snd) s).1
    have len (a s) : (calls_sing_list a s).1.length = a.length := by
      induction a generalizing s <;> simp [calls_sing_list, *]
    have e : a.length = fs.length := by simp [a,callList,len]
    refine ⟨a,s,_,t,rfl,by omega,hs,hs.2.1 _ _ ?_,?_,hc⟩
    · rw [ALOOKUP_code_list]
      have zip (xs : List (Nat × exp)) (ys : List exp) (j : Nat) (hx : j < xs.length)
          (hy : j < ys.length) : j < (ZIP (xs.map Prod.fst,ys)).length ∧
          EL j (ZIP (xs.map Prod.fst,ys)) = ((EL j xs).1, EL j ys) := by
        induction j generalizing xs ys with
        | zero => cases xs <;> cases ys <;> simp_all [ZIP,EL,HD]
        | succ j ih =>
          cases xs <;> cases ys <;> simp only [List.length_cons,List.length_nil] at hx hy <;> try omega
          rw [List.map_cons,ZIP]
          obtain ⟨p,q⟩ := ih _ _ (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
          exact ⟨Nat.succ_lt_succ p,q⟩
      obtain ⟨hp,hq⟩ := zip fs a i hi (by omega)
      unfold option_some
      have hx : ∃ j, j < (ZIP (fs.map Prod.fst,a)).length ∧ 2*i+k+1 = k+2*j+1 :=
        ⟨i,hp,by omega⟩
      rw [dif_pos hx]
      have hy := Classical.epsilon_spec hx
      rw [show Classical.epsilon (fun j => j < (ZIP (fs.map Prod.fst,a)).length ∧
          2*i+k+1 = k+2*j+1) = i by omega]
      exact congrArg some hq
    · rw [atCall _ _ _ _ _ hi]
  · exfalso
    apply hl
    apply h.2.2.2.1
    have mem (m) (hm : i < m) : 2*i+k ∈ GENLIST (fun j => 2*j+k) m := by
      have sn (x : Nat) (a : List Nat) : SNOC x a = a ++ [x] := by induction a <;> simp [SNOC, *]
      induction m with
      | zero => omega
      | succ m ih =>
        rw [GENLIST,sn]
        by_cases e : i = m
        · simp [e]
        · exact List.mem_append_left _ (ih (by omega))
    exact mem _ hi

theorem vsFrom {g l c a b} (h : LIST_REL (v_rel g l c) a b) :
    clos_callProof.Aux.vs g l c a b := by
  induction a generalizing b with
  | nil => cases b <;> first | exact .nil | contradiction
  | cons x a ih =>
    cases b with
    | nil => contradiction
    | cons y b => exact .cons h.1 (ih h.2)

theorem relAp {α : Type} {R : α → α → Prop} {a b c d}
    (h : LIST_REL R a b) (e : LIST_REL R c d) : LIST_REL R (a++c) (b++d) := by
  induction a generalizing b with
  | nil => cases b <;> first | exact e | contradiction
  | cons x a ih =>
    cases b with
    | nil => contradiction
    | cons y b => exact ⟨h.1,ih h.2⟩

theorem relRev {α : Type} {R : α → α → Prop} {a b}
    (h : LIST_REL R a b) : LIST_REL R a.reverse b.reverse := by
  induction a generalizing b with
  | nil => cases b <;> first | trivial | contradiction
  | cons x a ih =>
    cases b with
    | nil => contradiction
    | cons y b =>
      rw [List.reverse_cons,List.reverse_cons]
      exact relAp (ih h.2) ⟨h.1,trivial⟩

theorem relCut {α : Type} {R : α → α → Prop} {a b}
    (h : LIST_REL R a b) (n : Nat) :
    LIST_REL R (a.take n) (b.take n) ∧ LIST_REL R (a.drop n) (b.drop n) := by
  induction n generalizing a b with
  | zero => exact ⟨trivial,h⟩
  | succ n ih =>
    cases a <;> cases b <;> first | contradiction | exact ⟨trivial,trivial⟩ |
      exact ⟨⟨h.1,(ih h.2).1⟩,(ih h.2).2⟩

theorem envPick {g l c a b m fs} (h : clos_callProof.Aux.env g l c a b m fs)
    (i : Nat) (hi : i < fs.length) : env_rel (v_rel g l c) a b m [EL i fs] := by
  cases h with
  | same _ _ h =>
    rw [env_rel,if_pos (llen (vsList h))]
    exact vsList h
  | diff hn ha hb hr =>
    rw [env_rel,if_neg hn]
    intro j hj
    have mem (P : Nat × exp → Prop) (xs : List (Nat × exp)) :
        EXISTS P xs ↔ ∃ x ∈ xs, P x := by
      induction xs <;> simp only [EXISTS,List.not_mem_nil,List.mem_cons] <;> grind
    have h' := (mem _ [_]).mp hj
    obtain ⟨x,hx,he⟩ := h'
    simp only [List.mem_singleton] at hx
    subst x
    have hh := (mem (fun z => fv1 (z.1+m+j) z.2) fs).mpr ⟨_,elMem _ _ hi,he⟩
    exact ⟨ha _ hh,hb _ hh,hr _ hh⟩

theorem relFront {g l c a b e f m fs n}
    (h : LIST_REL (v_rel g l c) a b) (ht : a.length = n + m)
    (he : env_rel (v_rel g l c) e f m fs) :
    n + m ≤ (a++e).length ∧ n + m ≤ (b++f).length ∧
    LIST_REL (v_rel g l c) (TAKE (n+m) (a++e)) (TAKE (n+m) (b++f)) ∧
    env_rel (v_rel g l c) (DROP (n+m) (a++e)) (DROP (n+m) (b++f)) m fs := by
  have hu := (llen h).symm.trans ht
  have both (x y : List v) (hx : x.length = n + m) :
      TAKE (n+m) (x++y) = x ∧ DROP (n+m) (x++y) = y := by
    rw [← hx]; simp [TAKE,DROP]
  rw [(both _ _ ht).1,(both _ _ hu).1,(both _ _ ht).2,(both _ _ hu).2]
  exact ⟨by simp [ht],by simp [hu],h,he⟩

def appState {κ μ φ} (P : v → v → Prop) (c : clos_callProof.Aux.Code)
    (s : state κ φ) (t : state μ φ) :=
  s.ffi = t.ffi ∧ s.clock = t.clock ∧ s.max_app = t.max_app ∧
  LIST_REL (OPTREL P) s.globals t.globals ∧ fmap_rel (ref_rel P) s.refs t.refs ∧
  s.code = FEMPTY ∧ t.ptr_eq_oracle = s.ptr_eq_oracle ∧ t.code = c

theorem appSimple {κ μ φ : Type} (P c) :
    simple_state_rel P (@appState κ μ φ P c) := by
  have back (s : state κ φ) (t : state μ φ) (k : Nat) (y : ref v)
      (e : FLOOKUP t.refs k = some y) (h : appState P c s t) :
      ∃ x, FLOOKUP s.refs k = some x ∧ ref_rel P x y := by
    obtain ⟨hd,hr⟩ := h.2.2.2.2.1
    unfold FLOOKUP at e ⊢
    have hk : FDOM t.refs k := by simp [FDOM,e]
    rw [hd] at hk
    specialize hr k hk
    cases hx : s.refs.look k with
    | none => simp [FDOM,hx] at hk
    | some z => exact ⟨_,rfl,by simpa [FAPPLY,e,hx] using hr⟩
  have upd (s : state κ φ) (t : state μ φ) (p : Nat) (x y : ref v)
      (h : appState P c s t) (r : ref_rel P x y) :
      appState P c {s with refs := FUPDATE s.refs (p,x)} {t with refs := FUPDATE t.refs (p,y)} := by
    obtain ⟨a,b,d,e,⟨hd,hr⟩,f⟩ := h
    refine ⟨a,b,d,e,⟨?_,?_⟩,f⟩
    · funext k
      have eq := congrFun hd k
      simp only [FDOM,FUPDATE] at eq ⊢
      split <;> first | rfl | exact eq
    · intro k hk
      by_cases eq : k = p
      · simpa [FAPPLY,FUPDATE,eq] using r
      · simpa [FAPPLY,FUPDATE,eq] using hr k (by simpa [FDOM,FUPDATE,eq] using hk)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro s t k ⟨e,h⟩
    have z := congrFun h.2.2.2.2.1.1 k
    unfold FLOOKUP at e ⊢
    cases a : s.refs.look k <;> simp_all only [FDOM,e,a,Option.isSome_none,Option.isSome_some,reduceCtorEq]
  · rintro w t s p ⟨e,h⟩
    obtain ⟨x,hx,r⟩ := back s t p _ e h
    cases x <;> simp_all only [ref_rel] <;> grind
  · rintro w t s p ⟨e,h⟩
    obtain ⟨x,hx,r⟩ := back s t p _ e h
    cases x <;> simp only [ref_rel] at r <;> first | contradiction | exact ⟨_,hx,r⟩
  · rintro m w t s p ⟨e,h⟩
    obtain ⟨x,hx,r⟩ := back s t p _ e h
    cases x <;> simp only [ref_rel] at r <;> try contradiction
    obtain ⟨rfl,r⟩ := r
    exact ⟨_,hx,r⟩
  · exact fun s t h => ⟨h.1,h.2.2.2.2.1.1.symm,h.2.2.2.1⟩
  · exact fun _ _ _ h => ⟨rfl,h.2⟩
  · exact fun _ s t p h => upd s t p _ _ h rfl
  · exact fun s t p _ _ h => upd s t p _ _ h.1 h.2
  · exact fun s t p _ _ _ h => upd s t p _ _ h.1 ⟨rfl,h.2⟩
  · rintro s t xs ys ⟨⟨a,b,d,_,f⟩,h⟩
    exact ⟨a,b,d,h,f⟩
  · exact fun s t h => h.2.2.2.2.2.2.1.symm
  · rintro s t pe ⟨a,b,d,e,f,h,_,i⟩
    exact ⟨a,b,d,e,f,h,rfl,i⟩

theorem countCalls (k : Nat) (xs : List exp) (g : calls_state) :
    (code_locs (calls xs g).1).count k +
      (code_locs ((calls xs g).2.2.map (Prod.snd ∘ Prod.snd))).count k ≤
    (code_locs xs).count k + (code_locs (g.2.map (Prod.snd ∘ Prod.snd))).count k := by
  let C (a : List exp) := (code_locs a).count k
  let S (g : calls_state) := C (g.2.map (Prod.snd ∘ Prod.snd))
  have ins (p n) (s : calls_state) : S (insert_each p n s) = S s := by simp [S,SND_insert_each]
  have cs (x a) : C (x::a) = C [x] + C a := by
    unfold C; rw [code_locs_cons,List.count_append]
  have cd (fs : List (Nat × exp)) (p : Nat) (s : calls_state) :
      S (code_list p fs s) = C (fs.map Prod.snd) + S s := by
    unfold S C
    rw [List.perm_iff_count.mp (locPerm fs p s) k,code_locs_append,List.count_append,Nat.add_comm]
  have zv (l : List Nat) (a : List exp) : C ((ZIP (l,a)).map Prod.snd) ≤ C a := by
    induction l generalizing a with
    | nil => simp [ZIP,C,code_locs]
    | cons n l ih =>
      cases a with
      | nil => simp [ZIP]
      | cons x a => rw [ZIP,List.map_cons,cs,cs x a]; exact Nat.add_le_add_left (ih _) _
  have fn (t p w n x) :
      C [.Fn t p w n x] = C [x] + [p.getD 0].count k := by
    cases p <;> simp [C,code_locs]
  have lr (t p w fs x) :
      C [.Letrec t p w fs x] = C (fs.map Prod.snd) +
        (GENLIST (fun i => p.getD 0 + 2*i) fs.length).count k + C [x] := by
    cases p <;> simp [C,code_locs,MAP,LENGTH,Nat.add_assoc]
  have ln (l : List Nat) (a : List exp) (h : l.length = a.length) : (ZIP (l,a)).length = a.length := by
    clear cs
    induction l generalizing a <;> cases a <;> simp_all [ZIP]
  have lf (fs s) : (clos_call.Aux.calls_fns fs s).1.length = fs.length := by
    induction fs generalizing s with
    | nil => rfl
    | cons z fs ih => cases z; simp [clos_call.Aux.calls_fns,ih]
  have zz (fs : List (Nat × exp)) (s) :
      (ZIP (fs.map Prod.fst,(clos_call.Aux.calls_fns fs s).1)).length = fs.length := by
    rw [ln _ _ (by simp [lf]),lf]
  have cl (t i l) (fs : List (Nat × exp)) :
      C ((calls_list t i l fs).map Prod.snd) = 0 := by
    induction fs generalizing i l with
    | nil => simp [C,calls_list,code_locs]
    | cons z fs ih =>
      cases z
      rw [calls_list,List.map_cons,cs,ih]
      simp [C,code_locs,code_locs_GENLIST_Var]
  clear cs
  rw [callList]
  change C (calls_sing_list xs g).1 + S (calls_sing_list xs g).2 ≤ C xs + S g
  apply calls_sing_list.induct
    (motive_1 := fun x g => C [(calls_sing x g).1] + S (calls_sing x g).2 ≤ C [x] + S g)
    (motive_2 := fun fs g => C (clos_call.Aux.calls_fns fs g).1 + S (clos_call.Aux.calls_fns fs g).2 ≤ C (fs.map Prod.snd) + S g)
    (motive_3 := fun xs g => C (calls_sing_list xs g).1 + S (calls_sing_list xs g).2 ≤ C xs + S g)
  all_goals intros
  all_goals try simp_all +zetaDelta only [calls_sing_list,calls_sing,clos_call.Aux.calls_fns,
      ite_true,ite_false,true_and,List.map_cons,List.map_nil,Function.comp_apply,
      S,C,SND_insert_each,code_locs,code_locs_append,code_locs_GENLIST_Var,
      List.count_append,List.count_nil]
  all_goals try omega
  case case12 =>
    rw [code_locs_cons _ (List.map _ _),List.count_append]; omega
  case case14 =>
    rename_i t p w fs x s l a h c g' _ _ _ ih1 ih2
    have z := zv (fs.map Prod.fst) a
    simp only [cd,cl,calls_list_length] at ih2 ⊢
    omega
  case case15 =>
    rename_i t p w fs x s l a h b u c g' _ _ he _ ih1 ih2 ih3
    have z := zv (fs.map Prod.fst) b
    have e := zz fs s
    rw [he] at e
    simp only [e]
    omega
  all_goals
    rw [code_locs_cons,List.count_append]
    conv => rhs; rw [code_locs_cons,List.count_append]
    omega

theorem syntaxCalls (P : List exp → Prop)
    (O : op → Prop) (F : Option Nat → Option (List Nat) → Prop) (A : Nat → Prop)
    (nil : P [])
    (cons : ∀ x xs, P (x::xs) ↔ P [x] ∧ P xs)
    (va : ∀ t i, P [.Var t i])
    (ite : ∀ t x y z, P [.If t x y z] ↔ P [x] ∧ P [y] ∧ P [z])
    (le : ∀ t xs x, P [.Let t xs x] ↔ P xs ∧ P [x])
    (ra : ∀ t x, P [.Raise t x] ↔ P [x])
    (ti : ∀ t x, P [.Tick t x] ↔ P [x])
    (ha : ∀ t x y, P [.Handle t x y] ↔ P [x] ∧ P [y])
    (ca : ∀ t k l xs, P [.Call t k l xs] ↔ P xs)
    (op' : ∀ t o xs, P [.Op t o xs] ↔ O o ∧ P xs)
    (app : ∀ t p x xs, P [.App t p x xs] ↔ A xs.length ∧ P [x] ∧ P xs)
    (fn : ∀ t p w n x, P [.Fn t p w n x] ↔ F p w ∧ P [x])
    (lr : ∀ t p w fs x, P [.Letrec t p w fs x] ↔ F p w ∧ P (fs.map Prod.snd) ∧ P [x])
    (xs g ys h) (e : calls xs g = (ys,h)) :
    P xs ∧ P (g.2.map (Prod.snd ∘ Prod.snd)) →
    P ys ∧ P (h.2.map (Prod.snd ∘ Prod.snd)) := by
  let R (a : List exp) (s : calls_state) (b : List exp) (f : calls_state) :=
    P a ∧ P (s.2.map (Prod.snd ∘ Prod.snd)) → P b ∧ P (f.2.map (Prod.snd ∘ Prod.snd))
  have ap (a b : List exp) : P (a++b) ↔ P a ∧ P b := by
    induction a with
    | nil => simp [nil]
    | cons x a ih => rw [List.cons_append,cons,cons x a,ih,and_assoc]
  have gv (t i n) : P (GENLIST_Var t i n) := by
    induction n generalizing i <;> simp [GENLIST_Var,ap,nil,va, *]
  have cl (t i l) (fs : List (Nat × exp)) : P ((calls_list t i l fs).map Prod.snd) := by
    induction fs generalizing i l with
    | nil => exact nil
    | cons z fs ih =>
      cases z
      rw [calls_list,List.map_cons,cons]
      exact ⟨(ca ..).mpr (gv ..),ih _ _⟩
  have len (a s) : (calls_sing_list a s).1.length = a.length := by
    induction a generalizing s <;> simp [calls_sing_list, *]
  have cd (n) (fs : List (Nat × exp)) (s : calls_state) :
      P ((code_list n fs s).2.map (Prod.snd ∘ Prod.snd)) ↔
      P (fs.map Prod.snd) ∧ P (s.2.map (Prod.snd ∘ Prod.snd)) := by
    induction fs generalizing n s with
    | nil => simp [code_list,nil]
    | cons z fs ih =>
      cases z; cases s
      rw [code_list,ih,List.map_cons,List.map_cons,cons,cons _ (List.map Prod.snd fs)]
      simp only [Function.comp_apply]; grind
  have zp (fs : List (Nat × exp)) (a : List exp)
      (he : LIST_REL (fun z b => closed (.Fn (mlstring.mlit "") none none z.1 b)) fs a) :
      (ZIP (fs.map Prod.fst,a)).map Prod.snd = a := by
    clear cons
    induction fs generalizing a <;> cases a <;> simp_all [LIST_REL,ZIP]
  rw [callList] at e
  suffices hh : R xs g (calls_sing_list xs g).1 (calls_sing_list xs g).2 by rw [e] at hh; exact hh
  apply calls_sing_list.induct
    (motive_1 := fun x g => R [x] g [(calls_sing x g).1] (calls_sing x g).2)
    (motive_2 := fun fs g => R (fs.map Prod.snd) g (clos_call.Aux.calls_fns fs g).1 (clos_call.Aux.calls_fns fs g).2)
    (motive_3 := fun xs g => R xs g (calls_sing_list xs g).1 (calls_sing_list xs g).2)
  all_goals intros
  all_goals clear cons
  all_goals try simp_all +zetaDelta only [calls_sing_list,calls_sing,clos_call.Aux.calls_fns,R,
      ite_true,ite_false,true_and,and_true,List.map_cons,List.map_nil,Function.comp_apply,
      nil,va,ite,le,ra,ti,ha,ca,op',app,fn,lr,gv,cl,cd,ap,SND_insert_each]
  all_goals try (grind (splits := 2) only)
  all_goals have pc (x : exp) (a : List exp) : P (x::a) ↔ P [x] ∧ P a := ap [x] a
  case case12 => rw [pc]; grind only
  case case15 =>
    have z (l : List Nat) (a : List exp) : P a → P ((ZIP (l,a)).map Prod.snd) := by
      induction l generalizing a with
      | nil => simp [ZIP,nil]
      | cons n l ih =>
        cases a with
        | nil => simp [ZIP,nil]
        | cons x a =>
          rw [ZIP,List.map_cons,pc,pc _ (List.map Prod.snd _)]
          exact fun h => ⟨h.1,ih _ h.2⟩
    rename_i ih2 ih1
    exact fun h => z _ _ (ih2 ⟨h.1.2.1,h.2⟩).1
  all_goals
    rename_i ih2 ih1
    intro h
    obtain ⟨a,b⟩ := (pc _ _).mp h.1
    have w := ih2 ⟨a,h.2⟩
    have u := ih1 ⟨b,w.2⟩
    exact ⟨(pc _ _).mpr ⟨w.1,u.1⟩,u.2⟩

theorem tallyCalls (xs : List exp) (g : calls_state) : tally (code_locs xs) g (calls xs g).2 := by
  have zlen (fs : List (Nat × exp)) (ys : List exp)
      (h : LIST_REL (fun z b => closed (.Fn (mlstring.mlit "") none none z.1 b)) fs ys) :
      (ZIP (fs.map Prod.fst,ys)).length = fs.length := by
    induction fs generalizing ys <;> cases ys <;> simp_all [LIST_REL,ZIP]
  rw [callList]
  apply calls_sing_list.induct
    (motive_1 := fun x g => tally (code_locs [x]) g (calls_sing x g).2)
    (motive_2 := fun fs g => tally (code_locs (fs.map Prod.snd)) g (clos_call.Aux.calls_fns fs g).2)
    (motive_3 := fun xs g => tally (code_locs xs) g (calls_sing_list xs g).2)
  all_goals intros
  all_goals try simp_all +zetaDelta only [calls_sing_list,calls_sing,clos_call.Aux.calls_fns,
    ite_true,ite_false,true_and,List.map_cons,List.map_nil,code_locs,MAP,LENGTH]
  all_goals try (first | assumption | apply tallySkip | exact tallyJoin (by assumption) (by assumption) |
    exact tallyJoin (tallyJoin (by assumption) (by assumption)) (by assumption); done)
  all_goals try (rw [code_locs_cons]; exact tallyJoin (by assumption) (by assumption))
  all_goals try ((repeat' split) <;> first | contradiction | exact tallySwap (tallyJoin (by assumption) (by assumption)))
  all_goals rw [code_locs.eq_def]
  case case12 =>
    rename_i t p w n x s l a h _ _ ih
    have b := tallyBlock (p.getD 0) 1 [(n,a)] rfl ih
    cases p <;> exact b
  case case13 =>
    rename_i ih
    exact tallyJoin ih (tallySkip _ _)
  case case14 =>
    rename_i t p w fs x s l a h c g' _ he _ ih1 ih2
    have b := tallyJoin (tallyBlock _ _ _ (zlen _ _ he) ih1) ih2
    cases p <;> exact b
  case case15 =>
    rename_i ih1 ih2
    exact tallyJoin (tallyJoin ih1 (tallySkip _ _)) ih2

end Aux.M10PartC
namespace clos_callProof
open HOL closLang closSem closProps backend_common backendProps clos_call Aux.M10PartC
open db_vars (has_var)
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel exc_rel)
open ffi (Fail)
set_option maxHeartbeats 4000000
local infixl:65 " ∪ₛ " => HOL.UNION
local infixl:65 " ∖ₛ " => HOL.DIFF
local infix:50 " ⊆ₛ " => HOL.SUBSET
local infix:50 " ⊑ₘ " => HOL.SUBMAP
local infixl:70 " +ₘ " => HOL.FUPDATE_LIST
local infixl:65 " ∪ₘ " => HOL.FUNION

theorem calls_code_subset :
    ∀ xs g0 ys g,
      calls xs g0 = (ys,g) →
      IMAGE Nat.succ (sptree.domain (Prod.fst g0)) ⊆ₛ IMAGE Nat.succ (sptree.domain (Prod.fst g)) ∧ LIST_TO_SET (List.map Prod.fst (Prod.snd g0)) ⊆ₛ LIST_TO_SET (List.map Prod.fst (Prod.snd g)) ∧
      LIST_TO_SET (List.map Prod.fst (Prod.snd g)) ⊆ₛ IMAGE Nat.succ (sptree.domain (Prod.fst g)) ∪ₛ LIST_TO_SET (List.map Prod.fst (Prod.snd g0)) := by
  intro xs g ys f h
  have e := tallyCalls xs g
  rw [h] at e
  obtain ⟨ns,sub,nd,dom,keys⟩ := e
  dsimp only at dom keys
  rw [keys]
  refine ⟨?_,fun _ hi => List.mem_append_right _ hi,?_⟩
  · rintro _ ⟨j,rfl,hj⟩
    exact ⟨j,rfl,(dom j).mpr (.inr hj)⟩
  · intro i hi
    rcases List.mem_append.mp hi with hm|hm
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
      exact Or.inl ⟨j,rfl,(dom j).mpr (.inl hj)⟩
    · exact Or.inr hm

/- HOL4: ∀xs g0 ys g. calls xs g0 = (ys,g) ⇒ IS_SUFFIX (SND g) (SND g0) -/
theorem calls_IS_SUFFIX :
    ∀ xs g0 ys g, calls xs g0 = (ys,g) → IS_SUFFIX (Prod.snd g) (Prod.snd g0) := by
  intro xs g ys f h
  have e := callState (fun a b => IS_SUFFIX b.2 a.2)
    (fun _ => ⟨[],rfl⟩)
    (by rintro a b c ⟨l,hl⟩ ⟨m,hm⟩; exact ⟨m++l,by simp [hl,hm]⟩)
    (fun p n s => ⟨[],SND_insert_each p n s⟩) (fun _ _ _ => ⟨[_],rfl⟩) xs g
  rw [h] at e; exact e

/- HOL4: ∀xs g0 ys g. calls xs g0 = (ys,g) ⇒
    set (MAP FST (SND g)) ⊆
    set (MAP FST (SND g0)) ∪ IMAGE SUC (set (code_locs xs)) -/
theorem calls_add_SUC_code_locs :
    ∀ xs g0 ys g, calls xs g0 = (ys,g) → LIST_TO_SET (List.map Prod.fst (Prod.snd g)) ⊆ₛ LIST_TO_SET (List.map Prod.fst (Prod.snd g0)) ∪ₛ IMAGE Nat.succ (LIST_TO_SET (code_locs xs)) := by
  intro xs g ys f h
  have e := tallyCalls xs g
  rw [h] at e
  obtain ⟨ns,sub,nd,dom,keys⟩ := e
  dsimp only at dom keys
  rw [keys]
  intro i hi
  rcases List.mem_append.mp hi with hm|hm
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact Or.inr ⟨j,rfl,sub hj⟩
  · exact Or.inl hm

/- HOL4: ∀xs g0 ys g.
    calls xs g0 = (ys,g) ∧ ALL_DISTINCT (MAP FST (SND g0)) ∧
    ALL_DISTINCT (code_locs xs) ∧
    DISJOINT (IMAGE SUC (set (code_locs xs))) (set (MAP FST (SND g0)))
    ⇒ ALL_DISTINCT (MAP FST (SND g)) -/
theorem calls_ALL_DISTINCT :
    ∀ xs g0 ys g,
      calls xs g0 = (ys,g) ∧ ALL_DISTINCT (List.map Prod.fst (Prod.snd g0)) ∧ ALL_DISTINCT (code_locs xs) ∧
      DISJOINT (IMAGE Nat.succ (LIST_TO_SET (code_locs xs))) (LIST_TO_SET (List.map Prod.fst (Prod.snd g0))) →
      ALL_DISTINCT (List.map Prod.fst (Prod.snd g)) := by
  rintro xs g ys f ⟨h,a,b,d⟩
  have e := tallyCalls xs g
  rw [h] at e
  obtain ⟨ns,sub,nd,dom,keys⟩ := e
  dsimp only at dom keys
  rw [keys,distinct,List.nodup_append]
  refine ⟨(nd ((distinct _).mp b)).map Nat.succ (fun _ _ h e => h (Nat.succ.inj e)),(distinct _).mp a,?_⟩
  rintro _ hm i hi rfl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  exact (Iff.of_eq (congrFun d _)).mp ⟨⟨j,rfl,sub hj⟩,hi⟩

/- HOL4: compile do_call x = (y,g,aux) ∧
   ALL_DISTINCT (code_locs x)
  ⇒
   ALL_DISTINCT (MAP FST aux) -/
theorem compile_ALL_DISTINCT :
    ∀ do_call x y g aux,
      compile do_call x = (y,g,aux) ∧ ALL_DISTINCT (code_locs x) → ALL_DISTINCT (List.map Prod.fst aux) := by
  rintro d xs ys g aux ⟨h,ha⟩
  unfold clos_call.compile at h
  split at h
  · exact calls_ALL_DISTINCT xs (_,[]) ys (g,aux) ⟨h,trivial,ha,by funext x; simp [DISJOINT, INTER, LIST_TO_SET, EMPTY]⟩
  · cases h; trivial

/- HOL4: ∀xs g0 ys g.
    calls xs g0 = (ys,g) ∧
    ALL_DISTINCT (MAP FST (SND g0)) ∧
    ALL_DISTINCT (code_locs xs) ∧
    DISJOINT (IMAGE SUC (set (code_locs xs))) (set (MAP FST (SND g0)))
    ⇒ subg g0 g -/
theorem calls_subg :
    ∀ xs g0 ys g,
      calls xs g0 = (ys,g) ∧ ALL_DISTINCT (List.map Prod.fst (Prod.snd g0)) ∧ ALL_DISTINCT (code_locs xs) ∧
      DISJOINT (IMAGE Nat.succ (LIST_TO_SET (code_locs xs))) (LIST_TO_SET (List.map Prod.fst (Prod.snd g0))) →
      subg g0 g := by
  rintro xs g ys f ⟨h,a,b,d⟩
  have hf := calls_ALL_DISTINCT _ _ _ _ ⟨h,a,b,d⟩
  refine ⟨calls_subspt _ _ _ _ h,?_,hf⟩
  intro k x hx
  apply (misc.MEM_ALOOKUP _ _ _ hf).mp
  obtain ⟨l,e⟩ := calls_IS_SUFFIX _ _ _ _ h
  rw [e]
  exact List.mem_append_right _ ((misc.MEM_ALOOKUP _ _ _ a).mpr hx)

/- HOL4: ∀xs g0 ys g. calls xs g0 = (ys,g) ⇒
    domain (FST g) ⊆ domain (FST g0) ∪ IMAGE PRE (set (MAP FST (SND g))) -/
theorem calls_domain :
    ∀ xs g0 ys g, calls xs g0 = (ys,g) → sptree.domain (Prod.fst g) ⊆ₛ sptree.domain (Prod.fst g0) ∪ₛ IMAGE Nat.pred (LIST_TO_SET (List.map Prod.fst (Prod.snd g))) := by
  intro xs g ys f h
  have e := tallyCalls xs g
  rw [h] at e
  obtain ⟨ns,sub,nd,dom,keys⟩ := e
  dsimp only at dom keys
  rw [keys]
  intro i hi
  rcases (dom i).mp hi with hm|hm
  · exact Or.inr ⟨i+1,rfl,List.mem_append_left _ (List.mem_map_of_mem hm)⟩
  · exact Or.inl hm

/- HOL4: ∀xs g ys g2. calls xs g = (ys, g2) ==>
  domain (FST g2) ⊆ domain (FST g) ∪ set (code_locs xs) -/
theorem calls_domain_locs :
    ∀ xs g ys g2, calls xs g = (ys,g2) → sptree.domain (Prod.fst g2) ⊆ₛ sptree.domain (Prod.fst g) ∪ₛ LIST_TO_SET (code_locs xs) := by
  intro xs g ys f h
  have e := tallyCalls xs g
  rw [h] at e
  obtain ⟨ns,sub,nd,dom,keys⟩ := e
  dsimp only at dom keys
  intro i hi
  exact ((dom i).mp hi).elim (fun z => Or.inr (sub z)) Or.inl

/- HOL4: ∀n g loc. wfg' g ⇒ wfg' (insert_each loc n g) -/
theorem wfg'_insert_each {α : Type} :
    ∀ n (g : num_set × List (Nat × α)) loc, wfg' g → wfg' (insert_each loc n g) := by
  intro n g p h
  unfold wfg'
  rw [SND_insert_each,domain_FST_insert_each]
  intro x hx
  obtain ⟨y,e,hy⟩ := h x hx
  exact ⟨y,e,Or.inr hy⟩

/- HOL4: ∀ls g loc.
      wfg' g ∧ set (GENLIST (λi. loc + 2 * i) (LENGTH ls)) ⊆ domain (FST g)
      ⇒ wfg' (code_list loc ls g) -/
theorem wfg'_code_list {α β γ : Type} :
    ∀ (ls : List (α × β)) (g : spt γ × List (Nat × α × β)) loc, wfg' g ∧ LIST_TO_SET (GENLIST (fun i => loc + 2 * i) (List.length ls)) ⊆ₛ sptree.domain (Prod.fst g) → wfg' (code_list loc ls g) := by
  rintro ls g loc ⟨h,k⟩ x hx
  unfold LIST_TO_SET at hx
  rw [MAP_FST_code_list] at hx
  rw [FST_code_list]
  rcases List.mem_append.mp hx with a|a
  · rw [List.mem_reverse] at a
    have eq (n : Nat) : GENLIST (fun i => loc + i*2 + 1) n =
        (GENLIST (fun i => loc + 2*i) n).map Nat.succ := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have sn (z : Nat) (xs : List Nat) : (SNOC z xs).map Nat.succ = SNOC z.succ (xs.map Nat.succ) := by
          induction xs <;> simp [SNOC, *]
        rw [GENLIST, GENLIST, sn, ih, Nat.mul_comm n]
    rw [eq] at a
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp a
    exact ⟨y,rfl,k _ hy⟩
  · exact h x a

/- HOL4: closed (Fn t loco vs args e) ⇔
   ∀v. has_var v (SND (free [e])) ⇒ v < args -/
theorem closed_Fn :
    ∀ t loco vs args e,
      closed (Fn t loco vs args e) ↔ ∀ v, has_var v (Prod.snd (free [e])) → v < args := by
  intro t loc w n x
  have empty (s : num_set) (hw : sptree.wf s) (h : ∀ k, sptree.lookup k s ≠ some ()) : s = LN := by
    induction s with
    | LN => rfl
    | LS => exact False.elim (h 0 (by simp [sptree.lookup]))
    | BS => exact False.elim (h 0 (by simp [sptree.lookup]))
    | BN a b i j =>
      have ha := i hw.1 (fun k => by simpa [Aux.lookup_BN_even] using h (2*k+2))
      have hb := j hw.2.1 (fun k => by simpa [Aux.lookup_BN_odd] using h (2*k+1))
      exact False.elim (hw.2.2 ⟨ha,hb⟩)
  change db_vars.db_to_set (db_vars.Shift n (free [x]).2) = LN ↔ _
  constructor
  · intro h v hv
    apply Nat.lt_of_not_ge
    intro he
    have q := db_vars.lookup_db_to_set (v-n) (db_vars.Shift n (free [x]).2)
    rw [h] at q
    simp [db_vars.has_var,Nat.sub_add_cancel (he),hv,sptree.lookup] at q
  · intro h
    apply empty _ (db_vars.wf_db_to_set _)
    intro k hk
    have := h (k+n) ((db_vars.lookup_db_to_set k (db_vars.Shift n (free [x]).2)).mpr hk)
    omega

/- HOL4: closed (Fn t loco vs args e) ⇔
   ∀v. fv v [e] ⇒ v < args -/
theorem closed_Fn_fv :
    ∀ t loco vs args e,
      closed (Fn t loco vs args e) ↔ ∀ v, fv v [e] → v < args := by
  intro t loc w a e
  rw [closed_Fn]
  simp only [(free_thm [e] _).2]
  rfl

/- HOL4: ∀xs g0 ys g.
    calls xs g0 = (ys,g) ∧
    every_Fn_SOME xs ∧ wfg' g0 ⇒
    wfg' g -/
theorem calls_wfg' :
    ∀ xs g0 ys g, calls xs g0 = (ys,g) ∧ every_Fn_SOME xs ∧ wfg' g0 → wfg' g := by
  rintro xs g ys f ⟨h,_,hw⟩ x hx
  obtain ⟨a,_,b⟩ := calls_code_subset _ _ _ _ h
  exact (b x hx).elim id (fun k => a x (hw x k))

/- HOL4: ∀xs g0 ys g.
    calls xs g0 = (ys,g) ∧
    ALL_DISTINCT (code_locs xs) ∧
    DISJOINT (IMAGE SUC (set (code_locs xs))) (set (MAP FST (SND g0))) ∧
    every_Fn_SOME xs ∧ wfg g0
    ⇒
    wfg g -/
theorem calls_wfg :
    ∀ xs g0 ys g,
      calls xs g0 = (ys,g) ∧ ALL_DISTINCT (code_locs xs) ∧
      DISJOINT (IMAGE Nat.succ (LIST_TO_SET (code_locs xs))) (LIST_TO_SET (List.map Prod.fst (Prod.snd g0))) ∧ every_Fn_SOME xs ∧ wfg g0 →
      wfg g := by
  rintro xs g ys f ⟨h,hd,hs,fn,he,ha⟩
  refine ⟨?_,calls_ALL_DISTINCT _ _ _ _ ⟨h,ha,hd,hs⟩⟩
  have hf := calls_wfg' _ _ _ _ ⟨h,fn,fun i hi => (Iff.of_eq (congrFun he i)).mp hi⟩
  funext i
  apply propext
  refine ⟨hf i,?_⟩
  rintro ⟨j,rfl,hj⟩
  rcases calls_domain _ _ _ _ h j hj with a|⟨k,hk,hm⟩
  · exact (calls_code_subset _ _ _ _ h).2.1 _ ((Iff.of_eq (congrFun he _)).mpr ⟨j,rfl,a⟩)
  · obtain ⟨m,rfl,_⟩ := hf k hm
    simpa [hk] using hm

/- HOL4: ∀xs g0 ys g. calls xs g0 = (ys,g) ⇒
    LIST_REL (λx y. (combin$C fv1) y ⊆ (combin$C fv1) x) xs ys -/
theorem calls_fv1_subset :
    ∀ xs g0 ys g, calls xs g0 = (ys,g) → LIST_REL (fun x y => HOL.C fv1 y ⊆ₛ HOL.C fv1 x) xs ys := by
  intro xs g ys u h
  let R (x y : exp) := ∀ n, fv n [y] → fv n [x]
  have ll (a b) (e : LIST_REL R a b) : b.length = a.length := by
    induction a generalizing b <;> cases b <;> simp_all [LIST_REL]
  have lift (a b) (e : LIST_REL R a b) (n) : fv n b → fv n a := by
    induction a generalizing b with
    | nil => cases b <;> first | exact id | contradiction
    | cons x a ih =>
      cases b with
      | nil => contradiction
      | cons y b =>
        rw [fv_cons,fv_cons]
        exact Or.imp (e.1 n) (ih _ e.2)
  have cl (fs : List (Nat × exp)) (i l n m : Nat) :
      ¬∃ p, ∃ _ : p ∈ calls_list .None i l fs, fv (n + p.1 + m) [p.2] := by
    induction fs generalizing i l with
    | nil => simp [calls_list]
    | cons z fs ih =>
      obtain ⟨j,x⟩ := z
      rintro ⟨p,hp,hv⟩
      rw [calls_list] at hp
      rcases List.mem_cons.mp hp with rfl|hp
      · simp only [fv,fv_GENLIST_Var_tra] at hv; omega
      · exact ih _ _ ⟨p,hp,hv⟩
  have zp (fs : List (Nat × exp)) (ys : List exp) (he : LIST_REL R (fs.map Prod.snd) ys) :
      (ZIP (fs.map Prod.fst,ys)).length = fs.length ∧
      ∀ n m, (∃ p, ∃ _ : p ∈ ZIP (fs.map Prod.fst,ys), fv (n+p.1+m) [p.2]) →
        ∃ p, ∃ _ : p ∈ fs, fv (n+p.1+m) [p.2] := by
    induction fs generalizing ys with
    | nil => cases ys <;> simp_all [ZIP]
    | cons z fs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨hl,hm⟩ := ih _ he.2
        rw [List.map_cons,ZIP]
        refine ⟨by simp [hl],?_⟩
        rintro n m ⟨p,hp,hv⟩
        rcases List.mem_cons.mp hp with rfl|hp
        · exact ⟨z,by simp,he.1 _ hv⟩
        · obtain ⟨t,ht,hv⟩ := hm n m ⟨p,hp,hv⟩
          exact ⟨t,List.mem_cons_of_mem _ ht,hv⟩
  rw [callList] at h
  suffices hl : LIST_REL R xs (calls_sing_list xs g).1 by rw [h] at hl; exact hl
  apply calls_sing_list.induct
    (motive_1 := fun x g => R x (calls_sing x g).1)
    (motive_2 := fun fs g => LIST_REL R (fs.map Prod.snd) (clos_call.Aux.calls_fns fs g).1)
    (motive_3 := fun xs g => LIST_REL R xs (calls_sing_list xs g).1)
  all_goals intros
  all_goals try simp_all +zetaDelta only [calls_sing_list,calls_sing,clos_call.Aux.calls_fns,R,
    ite_true,ite_false,true_and,List.map_cons,List.map_nil,LIST_REL,fv,LENGTH,fv_append,
    fv_GENLIST_Var_tra,List.length_append,calls_list_length,cl]
  case case15 =>
    rename_i ih2 ih1
    exact fun n => Or.imp ((zp _ _ ih2).2 n _) (ih1 _)
  all_goals grind only

/- HOL4: calls xs g0 = (ys,g) ∧ fv v ys ⇒ fv v xs -/
theorem calls_fv_imp :
    ∀ xs g0 ys g v,
      calls xs g0 = (ys,g) ∧ fv v ys → fv v xs := by
  rintro xs g ys f v ⟨h,hv⟩
  have k := calls_fv1_subset _ _ _ _ h
  clear h
  induction xs generalizing ys with
  | nil => cases ys <;> first | exact hv | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (fv_nil.mp hv)
    | cons y ys =>
      rw [fv_cons] at hv ⊢
      exact hv.imp (k.1 v) fun h => ih _ h k.2

/- HOL4: ∀p n g0 g0'.
    FST g0 = FST g0' ⇒ FST (insert_each p n g0) = FST (insert_each p n g0') -/
theorem FST_insert_each_same {α β : Type} :
    ∀ p n (g0 : num_set × α) (g0' : num_set × β), Prod.fst g0 = Prod.fst g0' → Prod.fst (insert_each p n g0) = Prod.fst (insert_each p n g0') := by
  intro p n g g' h
  induction n generalizing p g g' with
  | zero => exact h
  | succ n ih =>
    cases g; cases g'
    rw [insert_each, insert_each]
    apply ih; simp_all

/- HOL4: ∀loc fns g0 g g0' ls.
   code_list loc fns g0 = g ∧
   FST g0 = FST g0' ∧
   SND g = ls ++ SND g0
   ⇒
   code_list loc fns g0' = (FST g, ls ++ SND g0') -/
theorem code_list_replace_SND {α β γ : Type} :
    ∀ loc (fns : List (α × β)) (g0 : γ × List (Nat × α × β)) g g0' ls,
      code_list loc fns g0 = g ∧ Prod.fst g0 = Prod.fst g0' ∧ Prod.snd g = ls ++ Prod.snd g0 → code_list loc fns g0' = (Prod.fst g,ls ++ Prod.snd g0') := by
  rintro loc fs g _ g' ls ⟨rfl,h,hl⟩
  rw [SND_code_list_ZIP] at hl
  apply Prod.ext
  · simp only [FST_code_list, h]
  · rw [SND_code_list_ZIP, List.append_cancel_right hl]

/- HOL4: ∀xs g0 ys g g0' ls.
    calls xs g0 = (ys,g) ∧
    FST g0 = FST g0' ∧
    SND g = ls ++ SND g0
    ⇒
    calls xs g0' = (ys,(FST g,ls ++ SND g0')) -/
theorem calls_replace_SND :
    ∀ xs g0 ys g g0' ls,
      calls xs g0 = (ys,g) ∧ Prod.fst g0 = Prod.fst g0' ∧ Prod.snd g = ls ++ Prod.snd g0 → calls xs g0' = (ys,Prod.fst g,ls ++ Prod.snd g0') := by
  rintro xs g ys f g' ls ⟨h,he,hl⟩
  obtain ⟨a,b,c,e⟩ : ∃ a b c, calls xs (g.1,[]) = (a,b,c) := ⟨_,_,_,rfl⟩
  have h1 := extendCalls xs (g.1,[]) g.2
  have h2 := extendCalls xs (g.1,[]) g'.2
  simp only [e,List.nil_append,h,Prod.mk.injEq] at h1 h2
  obtain ⟨rfl,hf⟩ := h1
  rw [hf] at hl ⊢
  have eq := List.append_cancel_right hl
  rw [← eq]
  rw [he] at h2
  exact h2

/- HOL4: ∀gt p n g.
    wfg g ∧
    DISJOINT (set (GENLIST (λi. p+2*i) n)) (domain (FST g))
    ⇒ wfg (insert_each' gt p n g) -/
theorem wfg_insert_each' {α : Type} [Nonempty α] :
    ∀ (gt : List (Nat × α)) p n g, wfg g ∧ DISJOINT (LIST_TO_SET (GENLIST (fun i => p + 2 * i) n)) (sptree.domain (Prod.fst g)) → wfg (insert_each' gt p n g) := by
  intro gt p n g
  induction n generalizing p g with
  | zero => exact fun h => h.1
  | succ n ih =>
    obtain ⟨d,l⟩ := g
    rintro ⟨⟨he,hd⟩,hs⟩
    rw [genCons] at hs
    have eq : (fun i => p + 2 * (i+1)) = (fun i => p+2 + 2*i) := by funext i; omega
    rw [eq] at hs
    have sep (x : Nat) (hx : x ∈ p :: GENLIST (fun i => p+2+2*i) n) :
        ¬sptree.domain d x := by
      intro a
      exact (Iff.of_eq (congrFun hs x)).mp ⟨hx,a⟩
    have key (x : Nat) : sptree.domain (sptree.insert p () d) x ↔
        x = p ∨ sptree.domain d x := by
      simp [Aux.domain_iff,Aux.lookup_insert]
      grind
    rw [insert_each']
    apply ih
    constructor
    · constructor
      · funext x
        simp only [List.map_cons,LIST_TO_SET,List.mem_cons]
        change (x = p + 1 ∨ LIST_TO_SET (l.map Prod.fst) x) = _
        dsimp only at he
        rw [he]
        simp only [IMAGE,key]
        grind
      · rw [List.map_cons,ALL_DISTINCT]
        refine ⟨?_,hd⟩
        intro hm
        obtain ⟨x,hx,h⟩ := (Iff.of_eq (congrFun he (p+1))).mp hm
        exact sep x (List.mem_cons.mpr (.inl (by omega))) h
    · funext x
      apply propext
      refine ⟨fun ⟨hx,hk⟩ => ?_,fun h => False.elim h⟩
      rcases (key x).mp hk with h|h
      · have gen (m : Nat) (y : Nat) (hy : y ∈ GENLIST (fun i => p+2+2*i) m) : p < y := by
          have sn (z : Nat) (xs : List Nat) : SNOC z xs = xs ++ [z] := by
            induction xs <;> simp [SNOC, *]
          induction m with
          | zero => simp [GENLIST] at hy
          | succ m ih =>
            rw [GENLIST,sn] at hy
            simp at hy
            rcases hy with hy|hy
            · exact ih hy
            · omega
        exact False.elim ((Nat.ne_of_gt (gen n x hx)) h)
      · exact False.elim (sep x (List.mem_cons_of_mem _ hx) h)

/- HOL4: ∀gt p n g. FST (insert_each' gt p n g) = FST (insert_each p n g) -/
theorem FST_insert_each' {α : Type} [Nonempty α] :
    ∀ (gt : List (Nat × α)) p n g, Prod.fst (insert_each' gt p n g) = Prod.fst (insert_each p n g) := by
  intro gt p n g
  induction n generalizing p g with
  | zero => rfl
  | succ n ih =>
    cases g
    rw [insert_each', insert_each, ih]
    exact FST_insert_each_same _ _ _ _ rfl

/- HOL4: ∀gt p n g.
   MAP FST (SND (insert_each' gt p n g)) =
   REVERSE (GENLIST (λi. p + i * 2 + 1) n) ++
   MAP FST (SND g) -/
theorem MAP_FST_insert_each' {α : Type} [Nonempty α] :
    ∀ (gt : List (Nat × α)) p n g, List.map Prod.fst (Prod.snd (insert_each' gt p n g)) = List.reverse (GENLIST (fun i => p + i * 2 + 1) n) ++ List.map Prod.fst (Prod.snd g) := by
  intro gt p n g
  induction n generalizing p g with
  | zero => simp [insert_each', GENLIST]
  | succ n ih =>
    cases g
    rw [insert_each', ih, genCons]
    simp
    congr 3
    funext i; omega

/- HOL4: ∀gt p n g. SND (insert_each' gt p n g) =
    REVERSE (GENLIST (λi. (2*i+p+1,THE(ALOOKUP gt (2*i+p+1)))) n) ++ SND g -/
theorem SND_insert_each' {α : Type} [Nonempty α] :
    ∀ (gt : List (Nat × α)) p n g,
      Prod.snd (insert_each' gt p n g) = List.reverse (GENLIST (fun i => (2 * i + p + 1,THE (ALOOKUP gt (2 * i + p + 1)))) n) ++ Prod.snd g := by
  intro gt p n g
  induction n generalizing p g with
  | zero => simp [insert_each', GENLIST]
  | succ n ih =>
    cases g
    rw [insert_each', ih, genCons]
    simp
    congr 3
    funext i
    rw [show 2 * (i+1) + p = 2*i + (p+2) by omega]

/- HOL4: ∀xs g0 ys g i.
    calls xs g0 = (ys,g) ∧
    i < LENGTH xs ∧
    ALL_DISTINCT (MAP FST (SND g0)) ∧
    ALL_DISTINCT (code_locs xs) ∧
    DISJOINT (IMAGE SUC (set (code_locs xs))) (set (MAP FST (SND g0))) ∧
    wfg g0 ∧ every_Fn_SOME xs
    ⇒
     ∃ga gb.
       calls [EL i xs] ga = ([EL i ys],gb) ∧
       subg g0 ga ∧ subg ga gb ∧ subg gb g ∧ wfg ga ∧ wfg gb ∧
       DISJOINT (IMAGE SUC (set (code_locs [EL i xs]))) (set (MAP FST (SND ga))) ∧
       set (MAP FST (SND ga)) ⊆ set (MAP FST (SND g0)) ∪ IMAGE SUC (set (code_locs (TAKE i xs))) ∧
       (set (code_locs [EL i xs]) DIFF (domain (FST gb))) ⊆ (set (code_locs xs) DIFF (domain (FST g))) -/
theorem calls_el_sing :
    ∀ xs g0 ys g i,
      calls xs g0 = (ys,g) ∧ i < List.length xs ∧ ALL_DISTINCT (List.map Prod.fst (Prod.snd g0)) ∧ ALL_DISTINCT (code_locs xs) ∧
      DISJOINT (IMAGE Nat.succ (LIST_TO_SET (code_locs xs))) (LIST_TO_SET (List.map Prod.fst (Prod.snd g0))) ∧ wfg g0 ∧ every_Fn_SOME xs →
      ∃ ga gb,
      calls [(EL i xs)] ga = ([(EL i ys)],gb) ∧ subg g0 ga ∧ subg ga gb ∧ subg gb g ∧ wfg ga ∧ wfg gb ∧
      DISJOINT (IMAGE Nat.succ (LIST_TO_SET (code_locs [EL i xs]))) (LIST_TO_SET (List.map Prod.fst (Prod.snd ga))) ∧
      LIST_TO_SET (List.map Prod.fst (Prod.snd ga)) ⊆ₛ LIST_TO_SET (List.map Prod.fst (Prod.snd g0)) ∪ₛ IMAGE Nat.succ (LIST_TO_SET (code_locs (TAKE i xs))) ∧
      LIST_TO_SET (code_locs [EL i xs]) ∖ₛ sptree.domain (Prod.fst gb) ⊆ₛ LIST_TO_SET (code_locs xs) ∖ₛ sptree.domain (Prod.fst g) := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rintro g ys f i ⟨hc,hi,hd,hx,hs,hw,fn⟩
    obtain ⟨a,b,h⟩ := show ∃ a b, calls_sing x g = (a,b) from ⟨_,_,rfl⟩
    have head : calls [x] g = ([a],b) := by simp [calls,h]
    obtain ⟨zs,u,hu⟩ := show ∃ zs u, calls_sing_list xs b = (zs,u) from ⟨_,_,rfl⟩
    rw [callList,calls_sing_list,h] at hc
    simp only [hu,Prod.mk.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rw [← callList] at hu
    rw [code_locs_cons x xs] at hx hs ⊢
    rw [distinct] at hx
    obtain ⟨hn,ht,dis⟩ := List.nodup_append.mp hx
    rw [every_Fn_SOME_EVERY,EVERY] at fn
    have sep : DISJOINT (IMAGE Nat.succ (LIST_TO_SET (code_locs [x]))) (LIST_TO_SET (g.2.map Prod.fst)) := by
      funext k
      apply propext
      refine ⟨?_,fun h => False.elim h⟩
      rintro ⟨⟨j,rfl,hj⟩,hh⟩
      exact (Iff.of_eq (congrFun hs _)).mp ⟨⟨j,rfl,List.mem_append_left _ hj⟩,hh⟩
    have st : DISJOINT (IMAGE Nat.succ (LIST_TO_SET (code_locs xs))) (LIST_TO_SET (b.2.map Prod.fst)) := by
      funext k
      apply propext
      refine ⟨?_,fun h => False.elim h⟩
      rintro ⟨⟨j,rfl,hj⟩,hh⟩
      rcases calls_add_SUC_code_locs _ _ _ _ head _ hh with old|⟨n,e,hnew⟩
      · exact (Iff.of_eq (congrFun hs _)).mp ⟨⟨j,rfl,List.mem_append_right _ hj⟩,old⟩
      · exact dis _ hnew _ hj (Nat.succ.inj e).symm
    have sb := calls_subg _ _ _ _ ⟨head,hd,(distinct _).mpr hn,sep⟩
    have wb := calls_wfg _ _ _ _ ⟨head,(distinct _).mpr hn,sep,fn.1,hw⟩
    cases i with
    | zero =>
      refine ⟨g,b,head,subg_refl _ hd,sb,calls_subg _ _ _ _ ⟨hu,wb.2,(distinct _).mpr ht,st⟩,hw,wb,sep,
        fun _ h => Or.inl h,?_⟩
      rintro j ⟨hj,hn⟩
      refine ⟨List.mem_append_left _ hj,fun he => ?_⟩
      exact (calls_domain_locs _ _ _ _ hu j he).elim hn (fun u => dis j hj j u rfl)
    | succ i =>
      obtain ⟨p,q,ep,sp,sq,su,wp,wq,ds,keys,sub⟩ :=
        ih b zs u i ⟨hu,by simpa using hi,wb.2,(distinct _).mpr ht,st,wb,
          (every_Fn_SOME_EVERY _).mpr fn.2⟩
      refine ⟨p,q,ep,subg_trans _ _ _ ⟨sb,sp⟩,sq,su,wp,wq,ds,?_,?_⟩
      · simp only [TAKE,List.take_succ_cons,code_locs_cons x (xs.take i)]
        intro k hk
        rcases keys k hk with h|⟨j,e,m⟩
        · rcases calls_add_SUC_code_locs _ _ _ _ head k h with a|⟨j,e,m⟩
          · exact Or.inl a
          · exact Or.inr ⟨j,e,List.mem_append_left _ m⟩
        · exact Or.inr ⟨j,e,List.mem_append_right _ m⟩
      · intro k hk
        have r := sub k hk
        exact ⟨List.mem_append_right _ r.1,r.2⟩

/- HOL4: insert_each x y (p,q) = (FST (insert_each x y (p,q')), q) -/
theorem insert_each_pair_arg {α β : Type} :
    ∀ x y p (q : α) (q' : β),
      insert_each x y (p,q) = (Prod.fst (insert_each x y (p,q')),q) := by
  intro x y p q q'
  exact Prod.ext (FST_insert_each_same x y (p,q) (p,q') rfl) (SND_insert_each x y (p,q))

/- HOL4: !xs tmp x r.
     x ++ r = SND tmp ⇒
     calls xs tmp = (I ## I ## (combin$C (++) r)) (calls xs (FST tmp, x)) -/
theorem calls_acc_0 :
    ∀ xs tmp x r,
      x ++ r = Prod.snd tmp →
      calls xs tmp = (PAIR_MAP I (PAIR_MAP I (fun ls => ls ++ r))) (calls xs (Prod.fst tmp, x)) := by
  intro xs g x r e
  simpa [PAIR_MAP,I,e] using extendCalls xs (g.1,x) r

/- HOL4: !xs d old res d1 aux.
      calls xs (d, []) = (res, d1, aux) ==>
      calls xs (d, old) = (res, d1, aux ++ old) -/
theorem calls_acc :
    ∀ xs d old res d1 aux, calls xs (d,[]) = (res,d1,aux) → calls xs (d,old) = (res,d1,aux ++ old) := by
  intro xs d old res d1 aux h
  rw [calls_acc_0 xs (d,old) [] old rfl]
  simp [h, PAIR_MAP, I]

/- HOL4: ∀v1. wfv g l code v1 ⇒ ∃v2. v_rel g l code v1 v2 -/
theorem v_rel_exists :
    ∀ g l code,
      ∀ v1, wfv g l code v1 → ∃ v2, v_rel g l code v1 v2 := by
  intro g l c
  have sing (k n x fs) (h : recclosure_rel g l c k [(n,x)] fs) :
      ∃ y, fs = [(n,y)] := by
    obtain ⟨s,_,_,_,_,hr⟩ := h
    simp only [List.map_cons,List.map_nil,calls,ZIP] at hr
    split at hr
    · obtain ⟨t,i,rfl⟩ := hr.1
      exact ⟨_,rfl⟩
    · rw [hr.1]
      exact ⟨_,rfl⟩
  intro x
  apply wfv.induct
    (motive_1 := fun x => wfv g l c x → ∃ y, v_rel g l c x y)
    (motive_2 := fun xs => Aux.all g l c xs → ∃ ys, Aux.vs g l c xs ys)
  all_goals intros
  all_goals simp only [wfv,Aux.all] at *
  case case6 =>
    rename_i z _ _ _ _ _ _
    cases z <;> first
      | exact ⟨_,.num _⟩
      | exact ⟨_,.word _⟩
      | exact ⟨_,.bytes _⟩
      | exact ⟨_,.ptr _ _⟩
      | (exfalso; solve_by_elim)
      | (cases ‹Option Nat› <;> exfalso <;> solve_by_elim)
  all_goals first
    | contradiction
    | exact ⟨_,.num _⟩
    | exact ⟨_,.word _⟩
    | exact ⟨_,.bytes _⟩
    | exact ⟨_,.ptr _ _⟩
    | exact ⟨_,.nil⟩
    | (rename_i ih h; obtain ⟨_,hr⟩ := ih h; exact ⟨_,.block _ hr⟩)
    | (rename_i ih it h; obtain ⟨_,a⟩ := ih h.1; obtain ⟨_,b⟩ := it h.2; exact ⟨_,.cons a b⟩)
    | (rename_i ih it h
       obtain ⟨_,a⟩ := ih h.1
       obtain ⟨_,b⟩ := it h.2.1
       obtain ⟨fs,r⟩ := h.2.2
       first
       | exact ⟨_,.recclosure _ r a (.same _ _ b)⟩
       | (obtain ⟨_,rfl⟩ := sing _ _ _ _ r; exact ⟨_,.closure r a (.same _ _ b)⟩))
    | done

/- HOL4: ∀g l code v1 v2 g' l'.
    v_rel g l code v1 v2 ∧ subg g g' ∧ l ⊆ l' ⇒
    v_rel g' l' code v1 v2 -/
theorem v_rel_subg :
    ∀ g l code v1 v2 g' l', v_rel g l code v1 v2 ∧ subg g g' ∧ l ⊆ₛ l' → v_rel g' l' code v1 v2 := by
  rintro g l c x y g' l' ⟨h,hg,hl⟩
  exact vrLift (fun _ _ _ => callLift (fun q r => subg_trans _ _ _ ⟨r,hg⟩) hl
    (fun _ h => h)) h

/- HOL4: subg g1 g2 ⇒ code_includes (SND g2) code ⇒ code_includes (SND g1) code -/
theorem code_includes_subg {α β γ δ : Type} :
    ∀ (g1 : spt α × List (β × γ × δ)) g2 code,
      subg g1 g2 → code_includes (Prod.snd g2) code → code_includes (Prod.snd g1) code := by
  intro g h c hs hc k x hx
  exact hc k x (hs.2.1 k x hx)

/- HOL4: code_includes al code ∧ ALOOKUP al loc = SOME r ⇒
   ∃md. FLOOKUP code loc = SOME (FST r, SND r, md) -/
theorem code_includes_ALOOKUP {α β γ : Type} :
    ∀ (al : List (α × β × γ)) code loc r,
      code_includes al code ∧ ALOOKUP al loc = some r → ∃ md, FLOOKUP code loc = some (Prod.fst r,Prod.snd r,md) := by
  exact fun _ _ _ _ h => h.1 _ _ h.2

/- HOL4: dest_closure max_app (SOME loc) v1 env1 = SOME x ∧
   v_rel g l code v1 v2 ∧
   LIST_REL (v_rel g l code) env1 env2 ∧
   wfg g ∧ loc ∈ domain (FST g) ∧ loc ∉ l  ⇒
   ∃e l1 xs n ls g01 g1 l1' tra i.
     x = Full_app e (env1++l1) [] ∧ EL n xs = (LENGTH env1,e) ∧
     calls (MAP SND xs) g01 = (ls,g1) ∧ n < LENGTH ls ∧
     subg (code_list (loc - 2*n) (ZIP (MAP FST xs,ls)) g1) g ∧
     ALOOKUP (SND g) (loc+1) = SOME (LENGTH env1,EL n ls) ∧
     dest_closure max_app (SOME loc) v2 env2 =
       SOME (Full_app (Call tra 0 (loc+1)
         (GENLIST_Var tra 1 (LENGTH env1))) (env2++l1') []) ∧
     code_includes (SND (code_list (loc - 2*n) (ZIP (MAP FST xs,ls)) g1)) code -/
theorem dest_closure_v_rel_lookup {α : Type} [Nonempty α] :
    ∀ max_app loc v1 env1 x g l code v2 env2,
      dest_closure max_app (some loc) v1 env1 = some x ∧ v_rel g l code v1 v2 ∧ LIST_REL (v_rel g l code) env1 env2 ∧
      wfg g ∧ loc ∈ sptree.domain (Prod.fst g) ∧ loc ∉ l →
      ∃ e l1 xs n ls g01 g1 l1' tra, ∃ _i : α,
      x = Full_app e (env1 ++ l1) [] ∧ (EL n xs) = (List.length env1,e) ∧ calls (List.map Prod.snd xs) g01 = (ls,g1) ∧ n < List.length ls ∧
      subg (code_list (loc - 2 * n) (ZIP (List.map Prod.fst xs,ls)) g1) g ∧ ALOOKUP (Prod.snd g) (loc + 1) = some (List.length env1,(EL n ls)) ∧
      dest_closure max_app (some loc) v2 env2 =
      some (Full_app (Call tra 0 (loc + 1) (GENLIST_Var tra 1 (List.length env1))) (env2 ++ l1') []) ∧
      code_includes (Prod.snd (code_list (loc - 2 * n) (ZIP (List.map Prod.fst xs,ls)) g1)) code := by
  rintro m loc v1 env x g l c v2 env' ⟨h,r,he,_,_,hl⟩
  have len := llen he
  have tt (a : List v) (ha : a.length = env'.length) : a.reverse.take env'.length = a.reverse ∧
      a.reverse.drop env'.length = [] := by
    rw [← show a.reverse.length = env'.length by simpa using ha]
    exact ⟨List.take_length,List.drop_length⟩
  cases r <;> simp only [dest_closure,check_loc,LENGTH,OPTION_MAP] at h <;> try contradiction
  case closure k n a b xs ys e f r vs en =>
    split at h <;> try contradiction
    rename_i cond
    obtain ⟨⟨rfl,hx,hk⟩,hn⟩ := cond
    cases hk
    have hy := llen (vsList vs)
    have ye : ys = [] := List.eq_nil_of_length_eq_zero (hy.symm.trans hx)
    have xe : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst xs ys
    simp only [List.length_nil,Nat.add_zero,Nat.lt_irrefl,not_false_eq_true,ite_true] at h
    cases h
    obtain ⟨ls,u,s,t,hc,hi,hs,hk,eq,inc⟩ := lookupRec (i := 0) r (by simp) (by simpa using hl)
    simp only [EL,HD,Nat.mul_zero,Nat.zero_add] at eq hk
    refine ⟨a,e,[(env.length,a)],0,ls,u,s,f,t,Classical.choice inferInstance,?_,?_,hc,hi,?_,?_,?_,?_⟩
    all_goals simp_all only [dest_closure,check_loc,LENGTH,EL,HD,eq,List.length_nil,
      Nat.mul_zero,Nat.sub_zero,Nat.add_zero,REVERSE,TAKE,DROP,List.length_reverse,
      List.reverse_reverse,List.take_length,List.drop_length,List.reverse_nil,List.append_nil,
      Option.some.injEq,true_and,and_true,ite_true,not_false_eq_true,Nat.lt_irrefl]
    all_goals simp [(tt env len).1,(tt env len).2,(tt env' rfl).1,(tt env' rfl).2]
  case recclosure k fs gs xs ys e f i r vs en =>
    split at h <;> try contradiction
    rename_i cond
    simp only [not_or,not_not,Option.some.injEq] at cond
    obtain ⟨hi,⟨hn,hx,rfl⟩,hp⟩ := cond
    have hy := llen (vsList vs)
    have ye : ys = [] := List.eq_nil_of_length_eq_zero (hy.symm.trans hx)
    have xe : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst xs ys
    simp only [hn,List.length_nil,Nat.add_zero,Nat.lt_irrefl,not_false_eq_true,ite_true] at h
    cases h
    have lt := Nat.lt_of_not_ge hi
    obtain ⟨ls,u,s,t,hc,hli,hs,hk,eq,inc⟩ := lookupRec r lt hl
    obtain ⟨le,ar⟩ := arity _ _ _ _ _ _ r
    have ha := ar i lt
    refine ⟨(EL i fs).2,GENLIST (Recclosure (some k) [] e fs) fs.length ++ e,fs,i,ls,u,s,
      GENLIST (Recclosure (some k) [] f gs) gs.length ++ f,t,Classical.choice inferInstance,
      ?_,?_,hc,hli,?_,?_,?_,?_⟩
    all_goals simp_all [dest_closure,check_loc,LENGTH,OPTION_MAP,TAKE,DROP,REVERSE,List.append_assoc]
    all_goals first | exact Prod.ext (by assumption) rfl | simp [(tt env len).1,(tt env' rfl).1]

/- HOL4: dest_closure max_app loco v1 env1 = SOME x1 ∧
   v_rel g l code v1 v2 ∧
   LIST_REL (v_rel g l code) env1 env2
   ⇒
   ∃x2.
   dest_closure max_app loco v2 env2 = SOME x2 ∧
   (case x1 of Partial_app c1 =>
     ∃c2. x2 = Partial_app c2 ∧ v_rel g l code c1 c2
    | Full_app e1 args1 rest1 =>
      ∃fns1 loc i fns2 args2 rest2 n.
        x2 = Full_app (SND (EL i fns2)) args2 rest2 ∧
        (let m = if is_Recclosure v2 then LENGTH fns2 else 0 in
         n+m ≤ LENGTH args1 ∧ n+m ≤ LENGTH args2 ∧
         LIST_REL (v_rel g l code) (TAKE (n+m) args1) (TAKE (n+m) args2) ∧
         env_rel (v_rel g l code) (DROP (n+m) args1)
                                  (DROP (n+m) args2) m [EL i fns2]) ∧
        LIST_REL (v_rel g l code) rest1 rest2 ∧
        recclosure_rel g l code loc fns1 fns2 ∧
        i < LENGTH fns1 ∧
        EL i fns1 = (n,e1)) -/
theorem dest_closure_v_rel :
    ∀ max_app loco v1 env1 x1 g l code v2 env2,
      dest_closure max_app loco v1 env1 = some x1 ∧ v_rel g l code v1 v2 ∧ LIST_REL (v_rel g l code) env1 env2 →
      ∃ x2,
      dest_closure max_app loco v2 env2 = some x2 ∧
      match x1 with
      | Partial_app c1 => ∃ c2, x2 = Partial_app c2 ∧ v_rel g l code c1 c2
      | Full_app e1 args1 rest1 =>
      ∃ fns1 loc i fns2 args2 rest2 n,
      x2 = Full_app (Prod.snd (EL i fns2)) args2 rest2 ∧
      (let m := if is_Recclosure v2 then List.length fns2 else 0;
      n + m ≤ List.length args1 ∧ n + m ≤ List.length args2 ∧
      LIST_REL (v_rel g l code) (TAKE (n + m) args1) (TAKE (n + m) args2) ∧
      env_rel (v_rel g l code) (DROP (n + m) args1) (DROP (n + m) args2) m [(EL i fns2)]) ∧
      LIST_REL (v_rel g l code) rest1 rest2 ∧ recclosure_rel g l code loc fns1 fns2 ∧ i < List.length fns1 ∧
      (EL i fns1) = (n,e1) := by
  rintro m p v1 env x g l c v2 env' ⟨h,r,he⟩
  have le := llen he
  have cut (n : Nat) := relCut (relRev he) n
  cases r <;> simp only [dest_closure,LENGTH] at h <;> try contradiction
  case closure k n a b xs ys e f r vs en =>
    have lx := llen (vsList vs)
    split at h <;> try contradiction
    rename_i hh
    simp only [dest_closure,LENGTH,← le,← lx,hh,ite_true]
    split at h
    · rename_i hf
      cases h
      rw [if_pos hf]
      refine ⟨_,rfl,[(n,a)],k,0,[(n,b)],_,_,n,rfl,?_,relRev (cut _).2,r,by simp,rfl⟩
      simp only [is_Recclosure,if_false]
      refine relFront (relAp (relRev (cut _).1) (vsList vs)) ?_ (envPick en 0 (by simp))
      simp only [List.length_append,List.length_reverse,List.length_take]
      omega
    · rename_i hf
      cases h
      rw [if_neg hf]
      exact ⟨_,rfl,_,rfl,.closure r (vsFrom (relAp he (vsList vs))) en⟩
  case recclosure k fs gs xs ys e f i r vs en =>
    have lx := llen (vsList vs)
    split at h <;> try contradiction
    rename_i hh
    have hi : i < fs.length := Nat.lt_of_not_ge (fun e => hh (Or.inl e))
    obtain ⟨len,ar⟩ := arity _ _ _ _ _ _ r
    have ha := ar i hi
    have gen (n) : LIST_REL (v_rel g l c)
        (GENLIST (Recclosure (some k) [] e fs) n)
        (GENLIST (Recclosure (some k) [] f gs) n) := by
      have sn (z : v) (xs : List v) : SNOC z xs = xs ++ [z] := by
        induction xs <;> simp [SNOC, *]
      induction n with
      | zero => trivial
      | succ n ih =>
        rw [GENLIST,GENLIST,sn,sn]
        exact relAp ih ⟨.recclosure _ r .nil en,trivial⟩
    simp only [dest_closure,LENGTH,← le,← lx,len,ha,hh,ite_false]
    split at h
    · rename_i hf
      cases h
      rw [if_pos hf]
      refine ⟨_,rfl,fs,k,i,gs,_,_,(EL i fs).1,rfl,?_,relRev (cut _).2,r,hi,rfl⟩
      simp only [is_Recclosure,if_true]
      refine relFront (relAp (relAp (relRev (cut _).1) (vsList vs)) (gen fs.length)) ?_
        (envPick en i (by omega))
      have gl (a : Nat → v) (n) : (GENLIST a n).length = n := by
        have sn (z : v) (xs : List v) : (SNOC z xs).length = xs.length + 1 := by
          induction xs <;> simp [SNOC, *]
        induction n <;> simp [GENLIST,sn, *]
      simp only [List.length_append,List.length_reverse,List.length_take,gl]
      omega
    · rename_i hf
      cases h
      rw [if_neg hf]
      exact ⟨_,rfl,_,rfl,.recclosure _ r (vsFrom (relAp he (vsList vs))) en⟩

/- HOL4: dest_closure max_app loco v env = SOME (Partial_app x) ∧
   EVERY (wfv g l code) env ∧ wfv g l code v ⇒ wfv g l code x -/
theorem dest_closure_partial_wfv :
    ∀ max_app loco v env x g l code,
      dest_closure max_app loco v env = some (Partial_app x) ∧ EVERY (wfv g l code) env ∧ wfv g l code v → wfv g l code x := by
  rintro m p x env y g l c ⟨h,he,hw⟩
  have app (xs ys) (ha : EVERY (wfv g l c) xs) (hb : Aux.all g l c ys) :
      Aux.all g l c (xs ++ ys) := by
    induction xs <;> simp_all [Aux.all,EVERY]
  cases x <;> simp only [dest_closure] at h <;> try contradiction
  all_goals rename_i loc a b n e
  all_goals cases loc <;> simp only [wfv] at hw <;> try contradiction
  all_goals (repeat' split at h) <;> cases h
  all_goals rw [wfv]; exact ⟨app _ _ he hw.1,hw.2⟩

/- HOL4: dest_closure max_app loco v env = SOME (Full_app e args rest) ∧
   wfv g l code v ∧ EVERY (wfv g l code) env
   ⇒
   ∃ys g01 loc fns1 fns2 i.
     EVERY (wfv g l code) args ∧ EVERY (wfv g l code) rest ∧
     recclosure_rel g l code loc fns1 fns2 ∧
     SND (EL i fns1) = e ∧ i < LENGTH fns1 -/
theorem dest_closure_full_wfv {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ max_app loco v env e args rest g l code,
      dest_closure max_app loco v env = some (Full_app e args rest) ∧ wfv g l code v ∧ EVERY (wfv g l code) env →
      ∃ (_ys : α) (_g01 : β), ∃ loc fns1 fns2 i,
      EVERY (wfv g l code) args ∧ EVERY (wfv g l code) rest ∧ recclosure_rel g l code loc fns1 fns2 ∧ Prod.snd (EL i fns1) = e ∧
      i < List.length fns1 := by
  rintro m p x env e args rest g l c ⟨h,hw,he⟩
  refine ⟨Classical.choice inferInstance,Classical.choice inferInstance,?_⟩
  have ea (xs) : Aux.all g l c xs ↔ EVERY (wfv g l c) xs := by
    induction xs <;> simp [Aux.all,EVERY, *]
  have ap (xs ys) : EVERY (wfv g l c) (xs++ys) ↔ EVERY (wfv g l c) xs ∧ EVERY (wfv g l c) ys := by
    induction xs <;> simp [EVERY, *,and_assoc]
  have take (n) : EVERY (wfv g l c) (REVERSE (TAKE n (REVERSE env))) := by
    rw [evMem] at he ⊢
    exact fun _ hi => he _ (List.mem_reverse.mp (List.mem_of_mem_take (List.mem_reverse.mp hi)))
  have drop (n) : EVERY (wfv g l c) (REVERSE (DROP n (REVERSE env))) := by
    rw [evMem] at he ⊢
    exact fun _ hi => he _ (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_reverse.mp hi)))
  cases x <;> simp only [dest_closure] at h <;> try contradiction
  all_goals rename_i loc a b n i
  all_goals cases loc <;> simp only [wfv] at hw <;> try contradiction
  all_goals rename_i k
  all_goals (repeat' split at h) <;> cases h
  all_goals obtain ⟨ha,hb,fs,r⟩ := hw
  · refine ⟨k,_,fs,0,?_,drop _,r,rfl,by simp⟩
    simp only [ap,take,(ea _).mp ha,(ea _).mp hb,and_self]
  · have gen (m : Nat) : EVERY (wfv g l c) (GENLIST (Recclosure (some k) [] b n) m) := by
      have sn (z : v) (xs : List v) : SNOC z xs = xs ++ [z] := by
        induction xs <;> simp [SNOC, *]
      induction m with
      | zero => trivial
      | succ m ih =>
        rw [GENLIST,sn,ap]
        exact ⟨ih,⟨by rw [wfv]; exact ⟨trivial,hb,fs,r⟩,trivial⟩⟩
    refine ⟨k,n,fs,i,?_,drop _,r,rfl,?_⟩
    · simp only [ap,take,(ea _).mp ha,(ea _).mp hb,gen,and_self]
    · simp only [LENGTH] at *
      grind

/- HOL4: env_rel R (DROP x l1) (DROP x l2) x es ∧
   LIST_REL R (TAKE x l1) (TAKE x l2) ∧
   x ≤ LENGTH l1 ∧ x ≤ LENGTH l2
   ⇒
   env_rel R l1 l2 0 es -/
theorem env_rel_DROP {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (R : α → β → Prop) x l1 l2 es,
      env_rel R (DROP x l1) (DROP x l2) x es ∧ LIST_REL R (TAKE x l1) (TAKE x l2) ∧ x ≤ List.length l1 ∧ x ≤ List.length l2 →
      env_rel R l1 l2 0 es := by
  rintro R n xs ys es ⟨h,r,hx,hy⟩
  exact envStep R n xs ys n 0 es es (by simp [Nat.add_assoc]) h r hx hy

/- HOL4: env_rel R (DROP n l1) (DROP n l2) a [(n,e)] ∧
   LIST_REL R (TAKE n l1) (TAKE n l2) ∧
   n ≤ LENGTH l1 ∧ n ≤ LENGTH l2 ⇒
   env_rel R l1 l2 a [(0,e)] -/
theorem env_rel_DROP_args {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (R : α → β → Prop) n l1 l2 a e,
      env_rel R (DROP n l1) (DROP n l2) a [(n,e)] ∧ LIST_REL R (TAKE n l1) (TAKE n l2) ∧ n ≤ List.length l1 ∧ n ≤ List.length l2 →
      env_rel R l1 l2 a [(0,e)] := by
  rintro R n xs ys a e ⟨h,r,hx,hy⟩
  exact envStep R n xs ys a a [(n,e)] [(0,e)]
    (by simp [EXISTS,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]) h r hx hy

/- HOL4: !gb fns1 es g1.
      subg gb (FST new_g,l ++ SND (insert_each' g1 loc (LENGTH fns1) g)) /\
      SND new_g = l ++ SND g /\ LENGTH fns1 = LENGTH es
      ∧ wfg g ∧
      DISJOINT (set (GENLIST (λi. 2*i+loc+1) (LENGTH fns1))) (IMAGE SUC (domain (FST g))) ∧
      DISJOINT (set (MAP FST l)) (IMAGE SUC (domain (FST g))) ∧
      (∀i. i < LENGTH fns1 ⇒ ALOOKUP g1 (2*i+loc+1) = SOME (FST (EL i fns1), EL i es))
      ==>
      subg (FST new_g,l ++ SND (insert_each' g1 loc (LENGTH fns1) g))
        (code_list loc (ZIP (MAP FST fns1,es)) new_g) -/
theorem subg_insert_each' {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] :
    ∀ (new_g : spt δ × List (Nat × α × γ)) l loc g,
      ∀ gb (fns1 : List (α × β)) (es : List γ) g1,
      subg gb (Prod.fst new_g,l ++ Prod.snd (insert_each' g1 loc (List.length fns1) g)) ∧ Prod.snd new_g = l ++ Prod.snd g ∧
      List.length fns1 = List.length es ∧ wfg g ∧
      DISJOINT (LIST_TO_SET (GENLIST (fun i => 2 * i + loc + 1) (List.length fns1))) (IMAGE Nat.succ (sptree.domain (Prod.fst g))) ∧
      DISJOINT (LIST_TO_SET (List.map Prod.fst l)) (IMAGE Nat.succ (sptree.domain (Prod.fst g))) ∧
      (∀ i, i < List.length fns1 → ALOOKUP g1 (2 * i + loc + 1) = some (Prod.fst (EL i fns1),(EL i es))) →
      subg (Prod.fst new_g,l ++ Prod.snd (insert_each' g1 loc (List.length fns1) g)) (code_list loc (ZIP (List.map Prod.fst fns1,es)) new_g) := by
  rintro new l loc g gb fs es gt ⟨hs,he,hl,_,_,_,look⟩
  have eq (fs : List (α × β)) (es : List γ) (p : Nat) (u : num_set × List (Nat × α × γ))
      (hl : fs.length = es.length)
      (lk : ∀ i, i < fs.length → ALOOKUP gt (2*i+p+1) = some ((EL i fs).1,EL i es)) :
      (insert_each' gt p fs.length u).2 = (code_list p (ZIP (fs.map Prod.fst,es)) u).2 := by
    induction fs generalizing es p u with
    | nil => simp [insert_each',ZIP,code_list]
    | cons z fs ih =>
      cases es with
      | nil => simp at hl
      | cons e es =>
        obtain ⟨d,b⟩ := u
        obtain ⟨a,x⟩ := z
        have h0 := lk 0 (by simp)
        simp only [Nat.mul_zero,Nat.zero_add,EL,HD] at h0
        simp only [List.length_cons,insert_each',h0,THE,List.map_cons,ZIP,code_list]
        rw [ih es (p+2) _ (by simpa using hl)]
        · exact SND_code_list_change _ _ _ _ rfl
        · intro i hi
          specialize lk (i+1) (by simpa using hi)
          rw [show 2*i+(p+2)+1 = 2*(i+1)+p+1 by omega]
          exact lk
  have perm : (l ++ (insert_each' gt loc fs.length g).2).Perm
      (code_list loc (ZIP (fs.map Prod.fst,es)) new).2 := by
    rw [eq fs es loc g hl look,SND_code_list_ZIP,SND_code_list_ZIP,he,
      ← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have hd := hs.2.2
  have hd' := (distinct _).mpr ((perm.map Prod.fst).nodup_iff.mp ((distinct _).mp hd))
  refine ⟨?_,?_,hd'⟩
  · rw [FST_code_list]; exact subRefl _
  · intro k x hx
    exact (misc.MEM_ALOOKUP _ _ _ hd').mp (perm.subset ((misc.MEM_ALOOKUP _ _ _ hd).mpr hx))

/- HOL4: code_includes x y1 /\ y1 SUBMAP y2 ==> code_includes x y2 -/
theorem code_includes_SUBMAP {α β γ : Type} [Nonempty β] [Nonempty γ] :
    ∀ (x : List (α × β × γ)) y1 y2,
      code_includes x y1 ∧ SUBMAP y1 y2 → code_includes x y2 := by
  rintro x y z ⟨h,s⟩ k v hv
  obtain ⟨md,hm⟩ := h k v hv
  exact ⟨md,lookupExt s hm⟩

/- HOL4: ∀g l code v g' l' code'.
     wfv g l code v ∧ code SUBMAP code' ∧ subg g g' ∧ l ⊆ l' ⇒ wfv g' l' code' v -/
theorem wfv_subg :
    ∀ g l code v g' l' code', wfv g l code v ∧ code ⊑ₘ code' ∧ subg g g' ∧ l ⊆ₛ l' → wfv g' l' code' v := by
  rintro g l c x g' l' d ⟨h,hc,hg,hl⟩
  exact wfLift (fun _ _ _ => callLift (fun _ r => subg_trans _ _ _ ⟨r,hg⟩) hl
    (fun _ r => code_includes_SUBMAP _ _ _ ⟨r,hc⟩)) x h

/- HOL4: !g1 l1 code v code1.
      wfv g1 l1 code v /\ code SUBMAP code1 ==> wfv g1 l1 code1 v -/
theorem wfv_SUBMAP :
    ∀ g1 l1 code v code1, wfv g1 l1 code v ∧ code ⊑ₘ code1 → wfv g1 l1 code1 v := by
  rintro g l c x d ⟨h,hc⟩
  exact wfLift (fun _ _ _ => callLift (fun _ h => h) (fun _ h => h)
    (fun _ h => code_includes_SUBMAP _ _ _ ⟨h,hc⟩)) x h

/- HOL4: EVERY (wfv g1 l1 code) env /\ code SUBMAP code1 ==>
    EVERY (wfv g1 l1 code1) env -/
theorem EVERY_wfv_SUBMAP :
    ∀ g1 l1 code env code1,
      EVERY (wfv g1 l1 code) env ∧ code ⊑ₘ code1 → EVERY (wfv g1 l1 code1) env := by
  rintro g l code env c ⟨h,hc⟩
  rw [evMem] at h ⊢
  exact fun x hx => wfv_SUBMAP _ _ _ _ _ ⟨h x hx,hc⟩

/- HOL4: EVERY (wfv g l code) env /\ code SUBMAP code2 /\ subg g g2 /\ l ⊆ l2 ==>
    EVERY (wfv g2 l2 code2) env -/
theorem EVERY_wfv_subg :
    ∀ g l code env code2 g2 l2,
      EVERY (wfv g l code) env ∧ code ⊑ₘ code2 ∧ subg g g2 ∧ l ⊆ₛ l2 → EVERY (wfv g2 l2 code2) env := by
  rintro g l code env c g' l' ⟨h,hc⟩
  rw [evMem] at h ⊢
  exact fun x hx => wfv_subg _ _ _ _ _ _ _ ⟨h x hx,hc⟩

/- HOL4: (!x. P x ==> P' x) ==> every_refv P v ==> every_refv P' v -/
theorem every_refv_mono {α : Type} :
    ∀ (P P' : α → Prop) v,
      (∀ x, P x → P' x) → every_refv P v → every_refv P' v := by
  intro P Q x h
  cases x <;> simp [every_refv, evMem] <;> grind

/- HOL4: wfv_state g l code s /\ code SUBMAP code2 /\ subg g g2 /\ l ⊆ l2 ==>
      wfv_state g2 l2 code2 s -/
theorem wfv_state_subg {κ φ : Type} :
    ∀ g l code (s : state κ φ) code2 g2 l2,
      wfv_state g l code s ∧ code ⊑ₘ code2 ∧ subg g g2 ∧ l ⊆ₛ l2 → wfv_state g2 l2 code2 s := by
  rintro g l c s c' g' l' ⟨⟨hg,hr,hs⟩,hc⟩
  refine ⟨?_, ?_, hs⟩
  · rw [evMem] at hg ⊢
    intro x hx
    specialize hg x hx
    cases x with
    | none => trivial
    | some x => exact wfv_subg g l c x g' l' c' ⟨hg,hc⟩
  · intro k hk
    exact every_refv_mono _ _ _ (fun x h => wfv_subg _ _ _ _ _ _ _ ⟨h,hc⟩) (hr k hk)

/- HOL4: !g1 l1 code s code1.
       wfv_state g1 l1 code s /\ code SUBMAP code1 ==>
      wfv_state g1 l1 code1 s -/
theorem wfv_state_SUBMAP {κ φ : Type} :
    ∀ g1 l1 code (s : state κ φ) code1, wfv_state g1 l1 code s ∧ code ⊑ₘ code1 → wfv_state g1 l1 code1 s := by
  rintro g l c s c' ⟨⟨hg,hr,hs⟩,hc⟩
  refine ⟨?_, ?_, hs⟩
  · rw [evMem] at hg ⊢
    intro x hx
    specialize hg x hx
    cases x with
    | none => trivial
    | some x => exact wfv_SUBMAP g l c x c' ⟨hg,hc⟩
  · intro k hk
    exact every_refv_mono _ _ _ (fun x h => wfv_SUBMAP _ _ _ _ _ ⟨h,hc⟩) (hr k hk)

/- HOL4: !g1 l1 code v1 v2 code1.
      v_rel g1 l1 code v1 v2 /\ code SUBMAP code1 ==> v_rel g1 l1 code1 v1 v2 -/
theorem v_rel_SUBMAP :
    ∀ g1 l1 code v1 v2 code1, v_rel g1 l1 code v1 v2 ∧ code ⊑ₘ code1 → v_rel g1 l1 code1 v1 v2 := by
  rintro g l c x y d ⟨h,hc⟩
  exact vrLift (fun _ _ _ => callLift (fun _ h => h) (fun _ h => h)
    (fun _ h => code_includes_SUBMAP _ _ _ ⟨h,hc⟩)) h

/- HOL4: v_rel g l code v1 v2 ∧ code ⊑ code' ∧ l ⊆ l' ∧ subg g g' ⇒
    v_rel g' l' code' v1 v2 -/
theorem v_rel_SUBMAP_subg :
    ∀ g l code v1 v2 code' l' g',
      v_rel g l code v1 v2 ∧ code ⊑ₘ code' ∧ l ⊆ₛ l' ∧ subg g g' → v_rel g' l' code' v1 v2 := by
  rintro g l c x y d m f ⟨h,hs,hl,hg⟩
  exact v_rel_subg _ _ _ _ _ _ _ ⟨v_rel_SUBMAP _ _ _ _ _ _ ⟨h,hs⟩,hg,hl⟩

/- HOL4: !g1 l1 code v1 v2 code1.
      LIST_REL (v_rel g1 l1 code) v1 v2 /\ code SUBMAP code1 ==>
      LIST_REL (v_rel g1 l1 code1) v1 v2 -/
theorem LIST_REL_v_rel_SUBMAP :
    ∀ g1 l1 code v1 v2 code1, LIST_REL (v_rel g1 l1 code) v1 v2 ∧ code ⊑ₘ code1 → LIST_REL (v_rel g1 l1 code1) v1 v2 := by
  rintro g l c xs ys d ⟨h,s⟩
  exact relMono h fun x _ y _ r => v_rel_SUBMAP _ _ _ _ _ _ ⟨r,s⟩

/- HOL4: LIST_REL (v_rel g l code) xs ys /\ subg g g2 /\ l ⊆ l2 /\ code SUBMAP code2
  ==> LIST_REL (v_rel g2 l2 code2) xs ys -/
theorem LIST_REL_v_rel_subg :
    ∀ g l code xs ys g2 l2 code2,
      LIST_REL (v_rel g l code) xs ys ∧ subg g g2 ∧ l ⊆ₛ l2 ∧ code ⊑ₘ code2 → LIST_REL (v_rel g2 l2 code2) xs ys := by
  rintro g l c xs ys f m d ⟨h,hg,hl,s⟩
  exact relMono h fun x _ y _ r => v_rel_SUBMAP_subg _ _ _ _ _ _ _ _ ⟨r,s,hl,hg⟩

/- HOL4: !code code' g1 l1 env1 env2 n vars.
      env_rel (v_rel g1 l1 code) env1 env2 n vars /\ code SUBMAP code' ==>
      env_rel (v_rel g1 l1 code') env1 env2 n vars -/
theorem env_rel_SUBMAP :
    ∀ code code' g1 l1 env1 env2 n vars,
      env_rel (v_rel g1 l1 code) env1 env2 n vars ∧ code ⊑ₘ code' → env_rel (v_rel g1 l1 code') env1 env2 n vars := by
  rintro c d g l xs ys n vars ⟨h,s⟩
  exact env_rel_mono _ _ _ _ _ _ (fun x y r => v_rel_SUBMAP _ _ _ _ _ _ ⟨r.2.2,s⟩) h

/- HOL4: env_rel (v_rel g l code) env1 env2 n vars /\ subg g g2 /\ l ⊆ l2 /\
    code SUBMAP code2 ==>
  env_rel (v_rel g2 l2 code2) env1 env2 n vars -/
theorem env_rel_subg :
    ∀ g l code env1 env2 n vars g2 l2 code2,
      env_rel (v_rel g l code) env1 env2 n vars ∧ subg g g2 ∧ l ⊆ₛ l2 ∧ code ⊑ₘ code2 →
      env_rel (v_rel g2 l2 code2) env1 env2 n vars := by
  rintro g l c xs ys n vars f m d ⟨h,hg,hl,s⟩
  exact env_rel_mono _ _ _ _ _ _ (fun x y r => v_rel_SUBMAP_subg _ _ _ _ _ _ _ _ ⟨r.2.2,s,hl,hg⟩) h

/- HOL4: v_rel g1 l1 code Unit Unit -/
theorem v_rel_Unit :
    ∀ g1 l1 code,
      v_rel g1 l1 code closSem.Unit closSem.Unit := by
  intros; exact .block _ .nil

/- HOL4: !h h' x.
      v_to_list h = SOME x /\ v_rel g1 l1 code h h' ==>
      ?x'. v_to_list h' = SOME x' /\ LIST_REL (v_rel g1 l1 code) x x' -/
theorem v_to_list_thm :
    ∀ g1 l1 code,
      ∀ h h' x, v_to_list h = some x ∧ v_rel g1 l1 code h h' → ∃ x', v_to_list h' = some x' ∧ LIST_REL (v_rel g1 l1 code) x x' := by
  rintro g l c x y xs ⟨h,r⟩
  have hr := Aux.M9PartB.listRel (callSimple g l c) x y r
  rw [h] at hr
  cases hy : v_to_list y <;> simp_all [OPTREL]

/- HOL4: !x y c g.
      v_rel c g code x y ==>
      !ns. (v_to_list x = SOME (MAP Word64 ns)) <=>
           (v_to_list y = SOME (MAP Word64 ns)) -/
theorem v_rel_IMP_v_to_words_lemma :
    ∀ code,
      ∀ x y c g,
      v_rel c g code x y →
      ∀ ns, (v_to_list x = some (List.map Word64 ns)) ↔
      (v_to_list y = some (List.map Word64 ns)) := by
  intro code x y g l h ns
  have hr := Aux.M9PartB.listRel (callSimple g l code) x y h
  cases ex : v_to_list x <;> cases ey : v_to_list y <;> simp_all [OPTREL]
  exact Iff.of_eq (val_rel_to_words_lemma (callSimple g l code) _ _ hr ns)

/- HOL4: !h h' x.
      v_to_mlstring h = SOME x /\ v_rel g1 l1 code h h' ==>
      v_to_mlstring h' = SOME x -/
theorem v_to_mlstring_thm :
    ∀ g1 l1 code,
      ∀ h h' x, v_to_mlstring h = some x ∧ v_rel g1 l1 code h h' → v_to_mlstring h' = some x := by
  rintro g l c x y z ⟨h,r⟩
  cases r <;> simp_all [v_to_mlstring]

/- HOL4: !h h' x.
      v_to_words h = SOME x /\ v_rel g1 l1 code h h' ==>
      v_to_words h' = SOME x -/
theorem v_to_words_thm :
    ∀ g1 l1 code,
      ∀ h h' x, v_to_words h = some x ∧ v_rel g1 l1 code h h' → v_to_words h' = some x := by
  rintro g l c x y z ⟨h,r⟩
  rw [← simple_val_rel_v_to_words x y ⟨callSimple g l c,r⟩, h]

/- HOL4: !h x. v_to_list h = SOME x /\ wfv g1 l1 code h ==> EVERY (wfv g1 l1 code) x -/
theorem v_to_list_wfv :
    ∀ g1 l1 code,
      ∀ h x, v_to_list h = some x ∧ wfv g1 l1 code h → EVERY (wfv g1 l1 code) x := by
  rintro g l c x xs ⟨h,w⟩
  induction xs generalizing x with
  | nil => trivial
  | cons a xs ih =>
    cases x <;> try (simp [v_to_list] at h; done)
    rename_i tag vs
    rcases vs with _|⟨u,_|⟨y,_|⟨z,zs⟩⟩⟩ <;> simp [v_to_list] at h
    rw [callBlock] at w
    cases e : v_to_list y <;> simp [e] at h
    grind [EVERY]

/- HOL4: wfv g1 l1 code (Boolv b) /\ wfv g1 l1 code Unit -/
theorem wfv_Boolv :
    ∀ g1 l1 code b,
      wfv g1 l1 code (Boolv b) ∧ wfv g1 l1 code closSem.Unit := by
  intros; simp [Boolv, closSem.Unit, callBlock, EVERY]

/- HOL4: !xs1 xs2 ys1 ys2.
     LIST_REL (v_rel g l code) xs1 xs2 /\
     LIST_REL (v_rel g l code) ys1 ys2 /\
     v_rel g l code (list_to_v xs1) (list_to_v xs2) /\
     v_rel g l code (list_to_v ys1) (list_to_v ys2) ==>
       v_rel g l code (list_to_v (xs1 ++ ys1)) (list_to_v (xs2 ++ ys2)) -/
theorem vrel_list_to_v :
    ∀ g l code,
      ∀ xs1 xs2 ys1 ys2,
      LIST_REL (v_rel g l code) xs1 xs2 ∧ LIST_REL (v_rel g l code) ys1 ys2 ∧
      v_rel g l code (list_to_v xs1) (list_to_v xs2) ∧ v_rel g l code (list_to_v ys1) (list_to_v ys2) →
      v_rel g l code (list_to_v (xs1 ++ ys1)) (list_to_v (xs2 ++ ys2)) := by
  rintro g l c xs ys zs ws ⟨_,_,h,k⟩
  exact simple_val_rel_APPEND _ _ _ _ _ ⟨callSimple g l c,h,k⟩

/- HOL4: !x y xs ys.
     v_rel g l code x y /\
     v_to_list x = SOME xs /\
     v_to_list y = SOME ys ==>
       v_rel g l code (list_to_v xs) (list_to_v ys) -/
theorem vrel_v2l_l2v :
    ∀ g l code,
      ∀ x y xs ys,
      v_rel g l code x y ∧ v_to_list x = some xs ∧ v_to_list y = some ys → v_rel g l code (list_to_v xs) (list_to_v ys) := by
  rintro g l c x y xs ys ⟨r,h,k⟩
  obtain ⟨zs,hr,hz⟩ := simple_val_rel_list x y ys _ ⟨callSimple g l c,r,k⟩
  rw [h] at hz
  cases hz; exact hr

/- HOL4: !x y xs ys. wfv g l code x /\ v_to_list x = SOME xs ==>
               wfv g l code (list_to_v xs) -/
theorem wfv_v2l_l2v {α β : Type} :
    ∀ g l code,
      ∀ x (_y : α) xs (_ys : β), wfv g l code x ∧ v_to_list x = some xs → wfv g l code (list_to_v xs) := by
  rintro g l c x _ xs _ ⟨h,k⟩
  have w := v_to_list_wfv g l c x xs ⟨k,h⟩
  clear h k
  induction xs <;> simp_all [list_to_v, callBlock, EVERY]

/- HOL4: !x y xs ys.
   wfv g l code x /\ wfv g l code y /\
   v_to_list x = SOME xs /\ v_to_list y = SOME ys ==>
     ?z. wfv g l code z /\ v_to_list z = SOME (xs ++ ys) -/
theorem wfv_v2l :
    ∀ g l code,
      ∀ x y xs ys,
      wfv g l code x ∧ wfv g l code y ∧ v_to_list x = some xs ∧ v_to_list y = some ys →
      ∃ z, wfv g l code z ∧ v_to_list z = some (xs ++ ys) := by
  rintro g l c x y xs ys ⟨a,b,h,k⟩
  refine ⟨list_to_v (xs ++ ys), list_to_v_EVERY_APPEND x y xs ys ⟨h,k,callBlock g l c,a,b⟩,?_⟩
  generalize xs ++ ys = zs
  induction zs <;> simp [list_to_v, v_to_list, *]

/- HOL4: case do_app op (REVERSE a) (r:(abs_calls_state # 'c,'ffi) closSem$state) of
      Rerr (Rraise _) => F
    | Rerr (Rabort e) =>
      (e = Rtype_error \/
       (?f. e = Rffi_error f
            /\ (LIST_REL (v_rel g2 l2 t.code) a v /\ state_rel g2 l2 r t
            ==> do_app op (REVERSE v) t = Rerr(Rabort (Rffi_error f)))))
    | Rval (w,s) =>
       (wfv_state g2 l2 t.code r /\ EVERY (wfv g2 l2 t.code) a ==>
        wfv_state g2 l2 t.code s /\ wfv g2 l2 t.code w) /\
       (LIST_REL (v_rel g2 l2 t.code) a v /\ state_rel g2 l2 r t ==>
        ?w' s'. (do_app op (REVERSE v) t = Rval (w',s')) /\
                v_rel g2 l2 t.code w w' /\ state_rel g2 l2 s s') -/
theorem do_app_thm {κ φ : Type} :
    ∀ op a (r : state (abs_calls_state × κ) φ) g2 l2 (t : state κ φ) v,
      match do_app op (List.reverse a) r with
      | Rval (w,s) =>
      (wfv_state g2 l2 t.code r ∧ EVERY (wfv g2 l2 t.code) a → wfv_state g2 l2 t.code s ∧ wfv g2 l2 t.code w) ∧
      (LIST_REL (v_rel g2 l2 t.code) a v ∧ state_rel g2 l2 r t →
      ∃ w' s', do_app op (List.reverse v) t = Rval (w',s') ∧ v_rel g2 l2 t.code w w' ∧ state_rel g2 l2 s s')
      | Rerr (Rraise v5) => False
      | Rerr (Rabort e) =>
      e = Rtype_error ∨
      ∃ f, e = Rffi_error f ∧
      (LIST_REL (v_rel g2 l2 t.code) a v ∧ state_rel g2 l2 r t →
      do_app op (List.reverse v) t = Rerr (Rabort (Rffi_error f))) := by
  intro op a s g l t b
  have run (hs : state_rel g l s t) (hv : LIST_REL (v_rel g l t.code) a b) :=
    simple_val_rel_do_app (opp := op) (s := s) (t := t)
      ⟨callSimple g l t.code,appSimple _ t.code⟩
      ⟨⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.1,hs.2.2.2.2.2.2,rfl⟩,relRev hv⟩
  have fact := _root_.Aux.M9PartB.appFacts op a.reverse s
  cases h : do_app op a.reverse s with
  | Rerr e =>
    rw [h] at fact
    rcases fact with rfl|⟨f,i,rfl,_⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨f,rfl,?_⟩
      rintro ⟨hv,hs⟩
      specialize run hs hv
      rw [h] at run
      obtain ⟨err,he,hr⟩ := run
      cases err <;> simp only [exc_rel] at hr <;> try contradiction
      cases hr
      exact he
  | Rval p =>
    obtain ⟨x,r⟩ := p
    constructor
    · rintro ⟨hw,ha⟩
      let W := wfv g l t.code
      let P := fun x y => x = y ∧ W x
      have diag (xs ys : List v) : LIST_REL P xs ys ↔ xs = ys ∧ EVERY W xs := by
        induction xs generalizing ys <;> cases ys <;> simp [LIST_REL,P,EVERY, *] <;> grind
      have gl (xs ys : List (Option v)) :
          LIST_REL (OPTREL P) xs ys ↔ xs = ys ∧ EVERY (OPTION_ALL W) xs := by
        have opt (x y : Option v) : OPTREL P x y ↔ x = y ∧ OPTION_ALL W x := by
          cases x <;> cases y <;> simp [OPTREL,P,OPTION_ALL]
        induction xs generalizing ys <;> cases ys <;> simp [LIST_REL,opt,EVERY, *] <;> grind
      have refs (x y : ref v) : ref_rel P x y ↔ x = y ∧ every_refv W x := by
        cases x <;> cases y <;> simp [ref_rel,diag,every_refv,P,and_assoc]
      have vf : simple_val_rel P := by
        refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
        · intro y n; simp [P,W]; rintro rfl; simp [wfv]
        · intro y vs n; simp only [diag,P,W]; constructor
          · rintro ⟨rfl,h⟩
            exact ⟨vs,rfl,rfl,(callBlock ..).mp h⟩
          · rintro ⟨xs,rfl,rfl,h⟩; exact ⟨rfl,(callBlock ..).mpr h⟩
        · intro y n; simp [P,W]; rintro rfl; simp [wfv]
        · intro y n; simp [P,W]; rintro rfl; simp [wfv]
        · intro y n b; simp [P,W]; rintro rfl; simp [wfv]
        · rintro _ _ _ _ _ _ ⟨rfl,_⟩; trivial
        · rintro _ _ _ _ _ _ ⟨rfl,_⟩; trivial
      have sr : appState P FEMPTY s s :=
        ⟨rfl,rfl,rfl,(gl _ _).mpr ⟨rfl,hw.1⟩,⟨rfl,fun k hk =>
          (refs _ _).mpr ⟨rfl,hw.2.1 k hk⟩⟩,hw.2.2,rfl,hw.2.2⟩
      have hh := simple_val_rel_do_app (opp := op) ⟨vf,appSimple _ _⟩ ⟨sr,relRev ((diag _ _).mpr ⟨rfl,ha⟩)⟩
      rw [h] at hh
      obtain ⟨y,u,hy,hr,_⟩ := hh
      exact ⟨⟨((gl _ _).mp hr.2.2.2.1).2,fun k hk =>
        ((refs _ _).mp (hr.2.2.2.2.1.2 k hk)).2,hr.2.2.2.2.2.1⟩,hy.2⟩
    · rintro ⟨hv,hs⟩
      specialize run hs hv
      rw [h] at run
      obtain ⟨y,u,hy,⟨a1,a2,a3,a4,a5,a6,a7,a8⟩,eq⟩ := run
      refine ⟨y,u,eq,hy,?_⟩
      unfold state_rel
      rw [a8]
      exact ⟨a1,a2,a3,a4,a5,a6,a7⟩

/- HOL4: ALL_DISTINCT (code_locs xs ++ code_locs ys) ⇒
    calls ys g' = (e2,g) ⇒
    wfg g' ⇒
    MEM x (code_locs xs) ⇒
    x ∉ domain (FST g') ⇒
    x ∉ domain (FST g) -/
theorem NOT_IN_domain_FST_g :
    ∀ xs ys g' e2 g x,
      ALL_DISTINCT (code_locs xs ++ code_locs ys) →
      calls ys g' = (e2,g) →
      wfg g' →
      MEM x (code_locs xs) →
      x ∉ sptree.domain (Prod.fst g') →
      x ∉ sptree.domain (Prod.fst g) := by
  intro xs ys g es f x hd he _ hx hn h
  rcases calls_domain_locs _ _ _ _ he x h with a|a
  · exact hn a
  · rw [distinct,List.nodup_append] at hd
    exact hd.2.2 x hx x a rfl

/- HOL4: v_rel g1 l1 code (Boolv b) v <=> (v = Boolv b) -/
theorem v_rel_Boolv :
    ∀ g1 l1 code b v,
      v_rel g1 l1 code (Boolv b) v ↔ v = Boolv b := by
  intro g l c b v
  constructor
  · exact (simple_val_rel_Boolv (callSimple g l c)).1
  · rintro rfl; exact .block _ .nil

/- HOL4: env_rel r env env2 0 [(0,Op v6 Install e1)] <=>
    env_rel r env env2 0 (MAP (λx. (0,x)) e1) -/
theorem env_rel_Op_Install {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (r : α → β → Prop) env env2 v6 e1,
      env_rel r env env2 0 [(0,Op v6 Install e1)] ↔
      env_rel r env env2 0 (List.map (fun x => (0,x)) e1) := by
  intro r x y t es
  have eq (n : Nat) : EXISTS (fun z : Nat × exp => fv1 (z.1+0+n) z.2) (es.map (fun x => (0,x))) ↔ fv n es := by
    rw [fv_exists]
    induction es <;> simp_all [EXISTS]
  simp only [env_rel, eq]
  simp only [ EXISTS, or_false, Nat.add_zero, Nat.zero_add, fv1, fv]

/- HOL4: ∀k code co g full_gs.
      co_ok code co full_gs (k+1) ==>
      FST (FST (shift_seq k co 0)) = FST (full_gs k) -/
theorem co_ok_IMP_full_gs_eq_shift_seq {α β γ : Type} :
    ∀ k code (co : Nat → (num_set × α) × List exp × β) (_g : γ) full_gs, co_ok code co full_gs (k + 1) → Prod.fst (Prod.fst (misc.shift_seq k co 0)) = Prod.fst (full_gs k) := by
  intro k code co z gs h
  obtain ⟨c,hc⟩ := callOracle k code co gs h
  unfold make_g at hc
  split at hc <;> try contradiction
  rw [← Option.some.inj hc]
  simp [misc.shift_seq]

/- HOL4: ∀k code co g full_gs. co_ok code co full_gs (k+1) ==> wfg (full_gs k) -/
theorem co_ok_IMP_wfg_full_gs {α β γ : Type} :
    ∀ k code (co : Nat → (num_set × α) × List exp × β) (_g : γ) full_gs, co_ok code co full_gs (k + 1) → wfg (full_gs k) := by
  intro k code co z gs h
  obtain ⟨c,hc⟩ := callOracle k code co gs h
  exact make_g_wfg _ c _ hc

/- HOL4: ∀k code co g full_gs.
      co_ok code co full_gs (k+1) ==>
      ?x1 x2. make_g x1 x2 = SOME (full_gs k) -/
theorem co_ok_IMP_make_g {α β γ : Type} :
    ∀ k code (co : Nat → (num_set × α) × List exp × β) (_g : γ) full_gs, co_ok code co full_gs (k + 1) → ∃ x1 x2, make_g x1 x2 = some (full_gs k) := by
  intro k code co z gs h
  exact ⟨_,callOracle k code co gs h⟩

/- HOL4: !k. code_inv g l s_code s_cc s_co t_code t_cc t_co ==>
  case s_co k of (cfg,exp,aux) => syntax_ok exp /\ aux = [] -/
theorem code_inv_k {α β γ δ ε ζ η θ ι : Type} :
    ∀ g l s_code s_cc s_co t_code t_cc t_co,
      ∀ k, @code_inv α β γ δ ε ζ η θ ι g l s_code s_cc s_co t_code t_cc t_co → match s_co k with | (cfg,exp,aux) => syntax_ok exp ∧ aux = [] := by
  intro g l sc cc co tc dc d k h
  exact h.2.2.2.2 k

/- HOL4: !f xs. ALL_DISTINCT (MAP FST xs) ∧ DISJOINT (FDOM f) (set (MAP FST xs)) ⇒ f SUBMAP (f |++ xs) -/
theorem SUBMAP_FUPDATE_LIST {α β : Type} [Nonempty β] :
    ∀ (f : fmap α β) xs, ALL_DISTINCT (List.map Prod.fst xs) ∧ DISJOINT (FDOM f) (LIST_TO_SET (List.map Prod.fst xs)) → f ⊑ₘ f +ₘ xs := by
  rintro f xs ⟨_,hd⟩ k hk
  have hn : k ∉ xs.map Prod.fst := fun he => show EMPTY k from hd ▸ (show INTER _ _ k from ⟨hk,he⟩)
  have aux (ys : List (α × β)) (m : fmap α β) (h : k ∉ ys.map Prod.fst) :
      (FUPDATE_LIST m ys).look k = m.look k := by
    induction ys generalizing m with
    | nil => rfl
    | cons p ys ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      exact (ih (FUPDATE m p) h.2).trans (if_neg h.1)
  simp only [FDOM,FAPPLY,aux xs f hn]
  exact ⟨hk,trivial⟩

/- HOL4: includes_state g1 s_co ==>
    ?k cfg2 exps aux. s_co k = ((FST g1, cfg2), exps, aux) -/
theorem includes_state_EX {α β γ δ ε : Type} :
    ∀ (g1 : α × β) (s_co : Nat → (α × γ) × δ × ε),
      includes_state g1 s_co → ∃ k cfg2 exps aux, s_co k = ((Prod.fst g1,cfg2),exps,aux) := by
  rintro g co ⟨k,h⟩
  exact ⟨k,(co k).1.2,(co k).2.1,(co k).2.2,by rw [← h]⟩

/- HOL4: ALOOKUP (add_metadata md xs) k =
  OPTION_MAP (\v. (FST v,SND v,md)) (ALOOKUP xs k) -/
theorem ALOOKUP_add_metadata {α β γ δ : Type} :
    ∀ (md : δ) (xs : List (α × β × γ)) k,
      ALOOKUP (add_metadata md xs) k =
      OPTION_MAP (fun v => (Prod.fst v,Prod.snd v,md)) (ALOOKUP xs k) := by
  intro md xs k
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,b,c⟩ := p
    simp only [add_metadata, MAP, List.map_cons, ALOOKUP]
    split <;> first | rfl | exact ih

/- HOL4: MAP FST (add_metadata md xs) = MAP FST xs -/
theorem MAP_FST_add_metadata {α β γ δ : Type} :
    ∀ (md : δ) (xs : List (α × β × γ)),
      List.map Prod.fst (add_metadata md xs) = List.map Prod.fst xs := by
  simp [add_metadata,MAP,Function.comp_def]

/- HOL4: add_metadata md (xs ++ ys) = add_metadata md xs ++ add_metadata md ys -/
theorem add_metadata_APPEND {α β γ δ : Type} :
    ∀ (md : δ) (xs ys : List (α × β × γ)),
      add_metadata md (xs ++ ys) = add_metadata md xs ++ add_metadata md ys := by
  simp [add_metadata,MAP]

/- HOL4: code_inv (SOME g1) l1
      r.code r.compile r.compile_oracle t.code t.compile t.compile_oracle /\
    state_rel g1 l1 r t /\
    r.compile cfg (exps,aux) =
        SOME (bytes,data,next_cfg) /\
    r.compile_oracle 0 = (cfg,exps,aux) /\
    t.compile_oracle 0 = (cfg',progs) /\
    next_cfg = FST (shift_seq 1 r.compile_oracle 0) /\
    DISJOINT l1 (domain (FST g1)) ==>
    DISJOINT (FDOM t.code) (set (MAP FST (SND progs))) /\
    ALL_DISTINCT (MAP FST (SND progs)) /\
    ?exp1 aux1 g2 l2 next_cfg'.
    t.compile cfg' progs = SOME (bytes,data,next_cfg') /\
      progs = (exp1,aux1) /\
      next_cfg' = FST (shift_seq 1 t.compile_oracle 0) /\
      subg g1 g2 /\ l1 ⊆ l2 /\ DISJOINT l2 (domain (FST g2)) /\
      set (code_locs exps) DIFF domain (FST g2) ⊆ l2 /\
      calls exps g1 = (exp1, g2) /\
      state_rel g2 l2
       (r with
        <|compile_oracle := shift_seq 1 r.compile_oracle;
          code := r.code |++ aux|>)
       (t with
        <|compile_oracle := shift_seq 1 t.compile_oracle;
          code := t.code |++ aux1|>) ∧
      code_inv (SOME g2) l2 (r.code |++ aux) r.compile (shift_seq 1 r.compile_oracle)
               (t.code |++ aux1) t.compile (shift_seq 1 t.compile_oracle) /\
      t.code SUBMAP (t.code |++ aux1) /\
      DISJOINT (IMAGE SUC (set (code_locs exps))) (FDOM t.code) -/
theorem code_rel_state_rel_install {κ φ : Type} :
    ∀ g1 l1 (r : state (abs_calls_state × κ) φ) (t : state κ φ)
      cfg exps aux bytes data next_cfg cfg' progs,
      code_inv (some g1) l1 r.code r.compile r.compile_oracle t.code t.compile t.compile_oracle ∧ state_rel g1 l1 r t ∧
      r.compile cfg (exps,aux) = some (bytes,data,next_cfg) ∧ r.compile_oracle 0 = (cfg,exps,aux) ∧
      t.compile_oracle 0 = (cfg',progs) ∧ next_cfg = Prod.fst (misc.shift_seq 1 r.compile_oracle 0) ∧ DISJOINT l1 (sptree.domain (Prod.fst g1)) →
      DISJOINT (FDOM t.code) (LIST_TO_SET (List.map Prod.fst (Prod.snd progs))) ∧ ALL_DISTINCT (List.map Prod.fst (Prod.snd progs)) ∧
      ∃ exp1 aux1 g2 l2 next_cfg',
      t.compile cfg' progs = some (bytes,data,next_cfg') ∧ progs = (exp1,aux1) ∧
      next_cfg' = Prod.fst (misc.shift_seq 1 t.compile_oracle 0) ∧ subg g1 g2 ∧ l1 ⊆ₛ l2 ∧ DISJOINT l2 (sptree.domain (Prod.fst g2)) ∧
      LIST_TO_SET (code_locs exps) ∖ₛ sptree.domain (Prod.fst g2) ⊆ₛ l2 ∧ calls exps g1 = (exp1,g2) ∧
      state_rel g2 l2 { r with compile_oracle := misc.shift_seq 1 r.compile_oracle, code := r.code +ₘ aux }
      { t with compile_oracle := misc.shift_seq 1 t.compile_oracle, code := t.code +ₘ aux1 } ∧
      code_inv (some g2) l2 (r.code +ₘ aux) r.compile (misc.shift_seq 1 r.compile_oracle) (t.code +ₘ aux1) t.compile
      (misc.shift_seq 1 t.compile_oracle) ∧ t.code ⊑ₘ t.code +ₘ aux1 ∧
      DISJOINT (IMAGE Nat.succ (LIST_TO_SET (code_locs exps))) (FDOM t.code) := by
  rintro g l r t cfg es aux bytes data next cfg' progs ⟨inv,sr,hc,ho,ht,hn,dis⟩
  obtain ⟨rc,cc,co,⟨d,old,w,hg,mon,tab,eg⟩,ok⟩ := inv
  have ge := Option.some.inj (eg trivial)
  subst g
  obtain ⟨⟨fn,_,nd⟩,ha⟩ := ok 0
  rw [ho] at ha fn nd hg
  dsimp only at ha fn nd hg
  subst aux
  obtain ⟨ys,m,ls,he⟩ := show ∃ a b c, calls es (d,[]) = (a,b,c) from ⟨_,_,_,rfl⟩
  have he' := calls_acc _ _ old _ _ _ he
  rw [cc] at hc
  simp only [state_cc,clos_call.compile_inc,hg,he] at hc
  rw [co] at ht
  simp only [state_co,ho,clos_call.compile_inc,hg,he,Prod.mk.injEq] at ht
  obtain ⟨rfl,rfl⟩ := ht
  cases ht' : t.compile cfg.2 (ys,add_metadata empty_metadata ls) with
  | none => rw [ht'] at hc; contradiction
  | some z =>
    obtain ⟨b,y,u⟩ := z
    rw [ht'] at hc
    cases hc
    have init (j) (hj : sptree.domain d j ∨ l j) (hk : j ∈ code_locs es) : False := by
      have h := mon.2 0 j j ⟨hj,by rw [ho]; exact hk⟩
      exact Nat.lt_irrefl _ h
    have sep : DISJOINT (IMAGE Nat.succ (LIST_TO_SET (code_locs es))) (LIST_TO_SET (old.map Prod.fst)) := by
      funext i
      apply propext
      refine ⟨?_,fun h => False.elim h⟩
      rintro ⟨⟨j,rfl,hj⟩,hx⟩
      obtain ⟨k,e,hk⟩ := (Iff.of_eq (congrFun w.1 _)).mp hx
      have := Nat.succ.inj e
      subst k
      exact init j (.inl hk) hj
    have sub := calls_subg _ _ _ _ ⟨he',w.2,nd,sep⟩
    have wf := calls_wfg _ _ _ _ ⟨he',nd,sep,fn,w⟩
    have hd : ALL_DISTINCT (List.map Prod.fst (add_metadata empty_metadata ls)) := by
      rw [MAP_FST_add_metadata]
      exact (distinct _).mpr (List.nodup_append.mp (by simpa using (distinct _).mp sub.2.2)).1
    have oldkey (i) (hi : FDOM t.code i) : i ∈ old.map Prod.fst := by
      rw [tab] at hi
      simp only [FDOM,Aux.look_alist_to_fmap] at hi
      apply Classical.byContradiction
      intro h
      rw [(Aux.ALOOKUP_none_iff _ _).mpr (by rw [MAP_FST_add_metadata]; exact h)] at hi
      contradiction
    have sep' : DISJOINT (FDOM t.code) (LIST_TO_SET (List.map Prod.fst (add_metadata empty_metadata ls))) := by
      rw [MAP_FST_add_metadata]
      funext i
      apply propext
      refine ⟨fun ⟨hi,hj⟩ => ?_,fun h => False.elim h⟩
      rcases calls_add_SUC_code_locs _ _ _ _ he i hj with a|a
      · exact False.elim (List.not_mem_nil a)
      · exact (Iff.of_eq (congrFun sep i)).mp ⟨a,oldkey i hi⟩
    have sm := SUBMAP_FUPDATE_LIST _ _ ⟨hd,sep'⟩
    let extra := LIST_TO_SET (code_locs es) ∖ₛ sptree.domain m
    let l' := l ∪ₛ extra
    have sl : l ⊆ₛ l' := fun _ h => Or.inl h
    have dom := calls_domain_locs _ _ _ _ he
    have d' : DISJOINT l' (sptree.domain m) := by
      funext i
      apply propext
      refine ⟨fun ⟨hi,hj⟩ => ?_,fun h => False.elim h⟩
      rcases hi with hi | hi
      · rcases dom i hj with a|a
        · exact (Iff.of_eq (congrFun dis i)).mp ⟨hi,a⟩
        · exact init i (.inr hi) a
      · exact hi.2 hj
    refine ⟨sep',hd,ys,add_metadata empty_metadata ls,(m,ls++old),l',u,rfl,rfl,?_,sub,sl,d',
        fun _ h => Or.inr h,he',?_,?_,sm,?_⟩
    · rw [co]
      exact congrArg (fun z => z.2) hn
    · have lift (a b) (h : v_rel (d,old) l t.code a b) :=
        v_rel_SUBMAP_subg _ _ _ _ _ _ _ _ ⟨h,sm,sl,sub⟩
      refine ⟨sr.1,sr.2.1,sr.2.2.1,?_,?_,rc,sr.2.2.2.2.2.2⟩
      · exact relMono sr.2.2.2.1 (by
          intro a _ b _ h
          cases a <;> cases b <;> first | exact h | contradiction | exact lift _ _ h)
      · obtain ⟨ed,hr⟩ := sr.2.2.2.2.1
        refine ⟨ed,?_⟩
        intro i hi
        have h := hr i hi
        dsimp only
        cases hx : FAPPLY r.refs i <;> cases hy : FAPPLY t.refs i <;>
          rw [hx,hy] at h <;> simp only [ref_rel] at h ⊢ <;>
          first | exact h | contradiction | exact relMono h (fun _ _ _ _ => lift _ _) | exact ⟨h.1,lift _ _ h.2⟩
    · refine ⟨rc,cc,?_,⟨m,ls++old,wf,?_,?_,?_,fun _ => rfl⟩,fun i => ok (i+1)⟩
      · rw [co]; rfl
      · exact (congrArg Prod.fst hn).symm
      · apply oracle_monotonic_shift_seq _ _ _ _ _ 1
        refine ⟨mon,by omega,?_⟩
        intro i hi
        simp only [Nat.sub_self,ho]
        rcases hi with hi|hi
        · exact (dom i hi).elim (fun z => Or.inr (Or.inl z)) Or.inl
        · exact hi.elim (fun z => Or.inr (Or.inr z)) (fun z => Or.inl z.1)
      · rw [add_metadata_APPEND]
        apply Aux.fmap_ext
        intro i
        rw [Aux.look_FUPDATE_LIST,Aux.ALOOKUP_reverse_distinct _ _ hd,tab,
          Aux.look_alist_to_fmap,Aux.look_alist_to_fmap,appendLook]
    · funext i
      apply propext
      exact ⟨fun ⟨a,b⟩ => (Iff.of_eq (congrFun sep i)).mp ⟨a,oldkey i b⟩,fun h => False.elim h⟩

/- HOL4: ∀n i tra. fv v (GENLIST_Var tra i n) ⇔ v < n -/
theorem fv_GENLIST_Var_alt :
    ∀ v,
      ∀ n i tra, fv v (GENLIST_Var tra i n) ↔ v < n := by
  exact fun v n i t => fv_GENLIST_Var_tra v n t i

/- HOL4: !vars. EVERY (wfv g1 l1 code) env ==>
           ?env5. env_rel (v_rel g1 l1 code) env env5 0 vars /\
                  LENGTH env5 = LENGTH env -/
theorem env_rel_env_exists :
    ∀ g1 l1 code env,
      ∀ vars, EVERY (wfv g1 l1 code) env → ∃ env5, env_rel (v_rel g1 l1 code) env env5 0 vars ∧ List.length env5 = List.length env := by
  intro g l c env vars h
  suffices ∃ ys, LIST_REL (v_rel g l c) env ys ∧ ys.length = env.length by
    obtain ⟨ys,hr,hl⟩ := this
    exact ⟨ys,by simpa [env_rel,hl] using hr,hl⟩
  induction env with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := v_rel_exists g l c x h.1
    obtain ⟨ys,hr,hl⟩ := ih h.2
    exact ⟨y::ys,⟨hy,hr⟩,by simp [hl]⟩

/- HOL4: !xs env s res s1 g1.
      includes_state g1 s1.compile_oracle /\
      closSem$evaluate (xs,env,s) = (res,s1) ==>
      includes_state g1 s.compile_oracle -/
theorem evaluate_includes_state {α β κ φ : Type} :
    ∀ xs env (s : state (α × κ) φ) res (s1 : state (α × κ) φ) (g1 : α × β),
      includes_state g1 s1.compile_oracle ∧ evaluate (xs,env,s) = (res,s1) → includes_state g1 s.compile_oracle := by
  rintro xs env s res u g ⟨⟨k,hk⟩,h⟩
  obtain ⟨n,ho,_⟩ := evaluate_code h
  rw [ho] at hk
  exact ⟨k+n,hk⟩

/- HOL4: !xs env s res s1 g1.
      includes_state g1 s1.compile_oracle /\
      closSem$evaluate_app loco x vs s = (res,s1) ==>
      includes_state g1 s.compile_oracle -/
theorem evaluate_app_includes_state {α β κ φ γ δ : Type} :
    ∀ loco x vs,
      ∀ (_xs : γ) (_env : δ) (s : state (α × κ) φ) res (s1 : state (α × κ) φ) (g1 : α × β),
      includes_state g1 s1.compile_oracle ∧ evaluate_app loco x vs s = (res,s1) → includes_state g1 s.compile_oracle := by
  rintro loc x vs _ _ s res u g ⟨⟨k,hk⟩,h⟩
  obtain ⟨n,ho,_⟩ := evaluate_app_code h
  rw [ho] at hk
  exact ⟨k+n,hk⟩

/- HOL4: evaluate_app x y z s1 = (vs,s2) ⇒ s1.code ⊑ s2.code -/
theorem evaluate_app_mono {κ φ : Type} :
    ∀ x y z (s1 : state κ φ) vs s2,
      evaluate_app x y z s1 = (vs,s2) → s1.code ⊑ₘ s2.code := by
  intro x y z s r u h
  obtain ⟨n,_,e,a,b⟩ := evaluate_app_code h
  rw [e]
  exact SUBMAP_FUPDATE_LIST _ _ ⟨a,b⟩

/- HOL4: ∀xs g es g1.
    EVERY pure xs /\ calls xs g = (es,g1) ==> EVERY pure es -/
theorem calls_pure :
    ∀ xs g es g1, EVERY closLang.pure xs ∧ calls xs g = (es,g1) → EVERY closLang.pure es := by
  rintro xs g es f ⟨h,e⟩
  have aux (xs g) : EVERY closLang.pure xs → EVERY closLang.pure (calls_sing_list xs g).1 := by
    apply calls_sing_list.induct
      (motive_1 := fun x g => closLang.pure x → closLang.pure (calls_sing x g).1)
      (motive_2 := fun _ _ => True)
      (motive_3 := fun xs g => EVERY closLang.pure xs → EVERY closLang.pure (calls_sing_list xs g).1)
    all_goals intros
    all_goals try trivial
    all_goals simp_all +zetaDelta only [calls_sing_list, calls_sing, closLang.pure, EVERY, ite_true, ite_false]
    all_goals try (split <;> simp_all [closLang.pure])
    all_goals grind [evMem]
  have a := aux xs g h
  rw [← callList,e] at a
  exact a

/- HOL4: pure x1 /\ calls [x1] g = ([e1],g1) ==> pure e1 -/
theorem calls_pure_sing :
    ∀ x1 g e1 g1,
      closLang.pure x1 ∧ calls [x1] g = ([e1],g1) → closLang.pure e1 := by
  rintro x g e f ⟨h,k⟩
  exact (calls_pure [x] g [e] f ⟨⟨h,trivial⟩,k⟩).1

/- HOL4: wfg g ==> subg g g -/
theorem wfg_subg_refl {α β : Type} :
    ∀ (g : spt α × List (Nat × β)),
      wfg g → subg g g := by
  exact fun g h => subg_refl g h.2

/- HOL4: wfg g /\ P g ==> ?g2. subg g g2 /\ P g2 -/
theorem wfg_subg_EX_helper {α β : Type} :
    ∀ (g : spt α × List (Nat × β)) (P : spt α × List (Nat × β) → Prop),
      wfg g ∧ P g → ∃ g2, subg g g2 ∧ P g2 := by
  exact fun g P h => ⟨g,wfg_subg_refl g h.1,h.2⟩

/- HOL4: pure e /\ evaluate ([e], env, s) = (res, s') ==>
    (case res of Rval vs => s' = s ∧ LENGTH vs = 1 | Rerr (Rraise _) => F
        | Rerr (Rabort a) => a = Rtype_error) -/
theorem pure_correct_eq {κ φ : Type} :
    ∀ e env (s : state κ φ) res s',
      closLang.pure e ∧ evaluate ([e],env,s) = (res,s') →
      match res with | Rval vs => s' = s ∧ List.length vs = 1 | Rerr (Rraise v2) => False | Rerr (Rabort a) => a = Rtype_error := by
  rintro e env s r t ⟨hp,h⟩
  have k := pure_correct (env := env) (s := s) hp
  rw [h] at k
  cases r with
  | Rval => exact k
  | Rerr e => cases e <;> exact k

/- HOL4: (state_rel g l s1 s2 ∧ FLOOKUP s1.refs n = r1 ⇒
     ∃r2. FLOOKUP s2.refs n = r2 ∧
          OPTREL (ref_rel (v_rel g l s2.code)) r1 r2) ∧
  (state_rel g l s1 s2 ∧ FLOOKUP s2.refs n = r2 ⇒
     ∃r1. FLOOKUP s1.refs n = r1 ∧
          OPTREL (ref_rel (v_rel g l s2.code)) r1 r2) -/
theorem state_rel_opt_rel_refs {κ φ : Type} :
    ∀ g l s1 (s2 : state κ φ) n r1 r2,
      (state_rel g l s1 s2 ∧ FLOOKUP s1.refs n = r1 →
      ∃ r2, FLOOKUP s2.refs n = r2 ∧
      OPTREL (ref_rel (v_rel g l s2.code)) r1 r2) ∧
      (state_rel g l s1 s2 ∧ FLOOKUP s2.refs n = r2 →
      ∃ r1, FLOOKUP s1.refs n = r1 ∧
      OPTREL (ref_rel (v_rel g l s2.code)) r1 r2) := by
  intro g l s t n a b
  constructor <;> rintro ⟨h,rfl⟩ <;> exact ⟨_,rfl,optRefs h.2.2.2.2.1 n⟩

end clos_callProof
namespace Aux.M10PartC
open HOL closLang closSem closProps clos_call clos_callProof backend_common Aux.M10PartC
open sptree (domain subspt)
open semanticPrimitives (result error_result Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel exc_rel every_result every_error_result)
set_option maxHeartbeats 1000000

/-! ## Lists -/

theorem genMem {α : Type} (f : Nat → α) (n : Nat) (x : α) :
    x ∈ GENLIST f n ↔ ∃ i, i < n ∧ x = f i := by
  have sn (z : α) (xs : List α) : SNOC z xs = xs ++ [z] := by
    induction xs <;> simp [SNOC, *]
  induction n with
  | zero => simp [GENLIST]
  | succ n ih =>
    rw [GENLIST, sn, List.mem_append]
    refine (or_congr_left ih).trans ?_
    constructor
    · rintro (⟨i,h,e⟩|h)
      · exact ⟨i,by omega,e⟩
      · exact ⟨n,by omega,by simpa using h⟩
    · rintro ⟨i,h,e⟩
      by_cases hi : i = n
      · subst i; simp [e]
      · exact .inl ⟨i,by omega,e⟩

theorem genLen {α : Type} (f : Nat → α) (n : Nat) : (GENLIST f n).length = n := by
  have sn (z : α) (xs : List α) : SNOC z xs = xs ++ [z] := by
    induction xs <;> simp [SNOC, *]
  induction n with
  | zero => rfl
  | succ n ih => rw [GENLIST,sn,List.length_append,ih]; rfl

theorem elMap {α β : Type} [Nonempty α] [Nonempty β] (f : α → β) (xs : List α) (i : Nat)
    (h : i < xs.length) : EL i (xs.map f) = f (EL i xs) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

theorem elZip {β : Type} [Nonempty β] (xs : List (Nat × β)) (ys : List β) (j : Nat)
    (hx : j < xs.length) (hy : j < ys.length) :
    EL j (ZIP (xs.map Prod.fst,ys)) = ((EL j xs).1, EL j ys) := by
  induction j generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp_all [ZIP,EL,HD]
  | succ j ih =>
    cases xs <;> cases ys <;> simp only [List.length_cons,List.length_nil] at hx hy <;> try omega
    rw [List.map_cons,ZIP]
    exact ih _ _ (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

theorem zipLen {β : Type} (xs : List (Nat × β)) (ys : List β) (h : ys.length = xs.length) :
    (ZIP (xs.map Prod.fst,ys)).length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [ZIP]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys => rw [List.map_cons,ZIP]; simp [ih ys (by simpa using h)]

theorem relEl {α β : Type} [Nonempty α] [Nonempty β] {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : LIST_REL R xs ys) (i : Nat) (hi : i < xs.length) : R (EL i xs) (EL i ys) := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem elAppL {α : Type} [Nonempty α] (xs ys : List α) (i : Nat) (h : i < xs.length) :
    EL i (xs ++ ys) = EL i xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

theorem elAppR {α : Type} [Nonempty α] (xs ys : List α) (i : Nat) :
    EL (i + xs.length) (xs ++ ys) = EL i ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem elTake {α : Type} [Nonempty α] (xs : List α) (i n : Nat) (h : i < n) (hn : n ≤ xs.length) :
    EL i (xs.take n) = EL i xs := by
  have := elAppL (xs.take n) (xs.drop n) i (by simp; omega)
  rwa [List.take_append_drop, eq_comm] at this

theorem codeMem {xs : List exp} {i : Nat} (h : i < xs.length) :
    (code_locs [EL i xs]).Sublist (code_locs xs) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    rw [code_locs_cons x xs]
    cases i with
    | zero => exact List.sublist_append_left _ _
    | succ i => exact (ih (by simpa using h)).trans (List.sublist_append_right _ _)

/-! ## Compiler states -/

abbrev Code := clos_callProof.Aux.Code
abbrev keys (g : calls_state) : List Nat := g.2.map Prod.fst

theorem wfKey {g : calls_state} (w : wfg g) (i : Nat) : i + 1 ∈ keys g ↔ domain g.1 i := by
  have h := Iff.of_eq (congrFun w.1 (i+1))
  constructor
  · intro hi
    obtain ⟨j,e,hj⟩ := h.mp hi
    rw [Nat.succ.inj e]; exact hj
  · exact fun hi => h.mpr ⟨i,rfl,hi⟩

theorem disIff {α : Type} {p q : HOL.set α} : DISJOINT p q ↔ ∀ a, p a → ¬ q a := by
  constructor
  · intro h a hp hq
    exact (Iff.of_eq (congrFun h a)).mp ⟨hp,hq⟩
  · intro h
    funext a
    exact propext ⟨fun ⟨ha,hb⟩ => h a ha hb,False.elim⟩

theorem disKeys {L : List Nat} {K : List Nat} :
    DISJOINT (IMAGE Nat.succ (LIST_TO_SET L)) (LIST_TO_SET K) ↔ ∀ i ∈ L, i + 1 ∉ K := by
  rw [disIff]
  constructor
  · exact fun h i hi => h _ ⟨i,rfl,hi⟩
  · rintro h _ ⟨i,rfl,hi⟩; exact h i hi

theorem callsLen (xs g) : (calls xs g).1.length = xs.length := by
  rw [callList]
  induction xs generalizing g <;> simp [calls_sing_list, *]

theorem callsFns (fs : List (Nat × exp)) (g : calls_state) :
    clos_call.Aux.calls_fns fs g = calls (fs.map Prod.snd) g := by
  rw [callList]
  induction fs generalizing g with
  | nil => rfl
  | cons z fs ih => cases z; simp [clos_call.Aux.calls_fns,calls_sing_list,ih]

theorem callsOne (x g) : calls [x] g = ([(calls_sing x g).1],(calls_sing x g).2) := rfl

theorem tallyWfg {L : List Nat} {g h : calls_state} (t : tally L g h) (w : wfg g) (nd : L.Nodup)
    (dj : ∀ i ∈ L, i + 1 ∉ keys g) :
    wfg h ∧ ∀ i, domain h.1 i → domain g.1 i ∨ i ∈ L := by
  obtain ⟨n,sub,hd,dom,ks⟩ := t
  refine ⟨⟨?_,?_⟩,fun i hi => ((dom i).mp hi).elim (fun z => .inr (sub z)) .inl⟩
  · rw [ks]
    funext k
    apply propext
    constructor
    · intro hk
      rcases List.mem_append.mp hk with hm|hm
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
        exact ⟨j,rfl,(dom j).mpr (.inl hj)⟩
      · obtain ⟨j,rfl,hj⟩ := (Iff.of_eq (congrFun w.1 k)).mp hm
        exact ⟨j,rfl,(dom j).mpr (.inr hj)⟩
    · rintro ⟨j,rfl,hj⟩
      rcases (dom j).mp hj with hm|hm
      · exact List.mem_append_left _ (List.mem_map_of_mem hm)
      · exact List.mem_append_right _ ((wfKey w j).mpr hm)
  · rw [ks,distinct,List.nodup_append]
    refine ⟨(hd nd).map Nat.succ (fun _ _ h e => h (Nat.succ.inj e)),(distinct _).mp w.2,?_⟩
    rintro _ hm i hi rfl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact dj j (sub hj) hi

theorem suffixSubg {g h : calls_state} (s : subspt g.1 h.1) (e : IS_SUFFIX h.2 g.2)
    (wg : wfg g) (wh : wfg h) : subg g h := by
  refine ⟨s,?_,wh.2⟩
  intro k x hx
  apply (misc.MEM_ALOOKUP _ _ _ wh.2).mp
  obtain ⟨l,e⟩ := e
  rw [e]
  exact List.mem_append_right _ ((misc.MEM_ALOOKUP _ _ _ wg.2).mpr hx)

theorem subgDom {g h : calls_state} (s : subg g h) (i : Nat) (hi : domain g.1 i) : domain h.1 i :=
  misc.subspt_domain_SUBSET _ _ s.1 i hi

/-- All static facts about compiling `xs`, relative to a final graph `G`, code `c` and locations `l`. -/
structure St (xs : List exp) (g0 : calls_state) (ys : List exp) (g : calls_state)
    (G : calls_state) (l : HOL.set Nat) (c : Code) : Prop where
  eq : calls xs g0 = (ys,g)
  fn : every_Fn_SOME xs
  vs : every_Fn_vs_NONE xs
  w : wfg g0
  nd : (code_locs xs).Nodup
  dj : ∀ i ∈ code_locs xs, i + 1 ∉ keys g0
  sb : subg g G
  rest : ∀ i ∈ code_locs xs, ¬ domain g.1 i → l i
  inc : code_includes g.2 c

theorem midFacts {xs g0 ys g} (eq : calls xs g0 = (ys,g)) (w : wfg g0) (nd : (code_locs xs).Nodup)
    (dj : ∀ i ∈ code_locs xs, i + 1 ∉ keys g0) :
    wfg g ∧ subg g0 g ∧ ∀ i, domain g.1 i → domain g0.1 i ∨ i ∈ code_locs xs := by
  have t := tallyCalls xs g0
  rw [eq] at t
  obtain ⟨a,b⟩ := tallyWfg t w nd dj
  exact ⟨a,suffixSubg (calls_subspt _ _ _ _ eq) (calls_IS_SUFFIX _ _ _ _ eq) w a,b⟩

theorem splitSt {xs ys g0 a m b g G l c} (h1 : calls xs g0 = (a,m)) (h2 : calls ys m = (b,g))
    (f1 : every_Fn_SOME xs) (f2 : every_Fn_SOME ys) (v1 : every_Fn_vs_NONE xs) (v2 : every_Fn_vs_NONE ys)
    (w : wfg g0) (nd : (code_locs xs ++ code_locs ys).Nodup)
    (dj : ∀ i, i ∈ code_locs xs ∨ i ∈ code_locs ys → i + 1 ∉ keys g0) (sb : subg g G)
    (rest : ∀ i, i ∈ code_locs xs ∨ i ∈ code_locs ys → ¬ domain g.1 i → l i) (inc : code_includes g.2 c) :
    St xs g0 a m G l c ∧ St ys m b g G l c := by
  obtain ⟨n1,n2,dd⟩ := List.nodup_append.mp nd
  obtain ⟨wm,s1,d1⟩ := midFacts h1 w n1 (fun i hi => dj i (.inl hi))
  have dj2 : ∀ i ∈ code_locs ys, i + 1 ∉ keys m := by
    intro i hi hk
    rcases d1 i ((wfKey wm i).mp hk) with h|h
    · exact dj i (.inr hi) ((wfKey w i).mpr h)
    · exact dd i h i hi rfl
  obtain ⟨wg,s2,d2⟩ := midFacts h2 wm n2 dj2
  refine ⟨⟨h1,f1,v1,w,n1,fun i hi => dj i (.inl hi),subg_trans _ _ _ ⟨s2,sb⟩,?_,
    code_includes_subg _ _ _ s2 inc⟩,⟨h2,f2,v2,wm,n2,dj2,sb,fun i hi => rest i (.inr hi),inc⟩⟩
  intro i hi hn
  apply rest i (.inl hi)
  intro h
  rcases d2 i h with h|h
  · exact hn h
  · exact dd i hi i h rfl

theorem St.lift {xs g0 ys g G l c G' l' c'} (h : St xs g0 ys g G l c) (a : subg G G')
    (b : SUBSET l l') (d : SUBMAP c c') : St xs g0 ys g G' l' c' :=
  ⟨h.eq,h.fn,h.vs,h.w,h.nd,h.dj,subg_trans _ _ _ ⟨h.sb,a⟩,fun i hi hn => b _ (h.rest i hi hn),
    code_includes_SUBMAP _ _ _ ⟨h.inc,d⟩⟩

/-! ## Closures -/

abbrev isClosed (z : Nat × exp) (p : exp) : Prop := ∀ j, db_vars.has_var j (free [p]).2 → j < z.1

theorem closedRel (fs : List (Nat × exp)) (ys : List exp) :
    LIST_REL (fun z b => clos_call.closed (.Fn (mlstring.mlit "") none none z.1 b)) fs ys ↔
    LIST_REL isClosed fs ys := by
  have e : (fun (z : Nat × exp) b => clos_call.closed (.Fn (mlstring.mlit "") none none z.1 b)) = isClosed := by
    funext z b
    exact propext (closed_Fn _ _ _ _ _)
  rw [e]

/-- The locations of a function block. -/
abbrev blk (loc n : Nat) : List Nat := GENLIST (fun i => loc + 2*i) n

theorem blkTally {fs : List (Nat × exp)} {loc : Nat} {g0 : calls_state} :
    let p := calls (fs.map Prod.snd) (insert_each loc fs.length g0)
    tally (code_locs (fs.map Prod.snd) ++ blk loc fs.length) g0
      (code_list loc (ZIP (fs.map Prod.fst,p.1)) p.2) := by
  refine tallyBlock _ _ _ ?_ (tallyCalls _ _)
  exact zipLen _ _ (by simp [callsLen])

theorem blkFacts {fs : List (Nat × exp)} {loc : Nat} {g0 : calls_state}
    (w : wfg g0) (nd : (code_locs (fs.map Prod.snd) ++ blk loc fs.length).Nodup)
    (dj : ∀ i ∈ code_locs (fs.map Prod.snd) ++ blk loc fs.length, i + 1 ∉ keys g0) :
    let p := calls (fs.map Prod.snd) (insert_each loc fs.length g0)
    let m := code_list loc (ZIP (fs.map Prod.fst,p.1)) p.2
    wfg m ∧ subg g0 m ∧ ∀ i, domain m.1 i → domain g0.1 i ∨ i ∈ code_locs (fs.map Prod.snd) ++ blk loc fs.length := by
  intro p m
  obtain ⟨a,b⟩ := tallyWfg blkTally w nd dj
  refine ⟨a,suffixSubg ?_ ?_ w a,b⟩
  · rw [FST_code_list]
    exact subTrans _ _ _ (insert_each_subspt _ _ _) (calls_subspt _ _ _ _ rfl)
  · obtain ⟨x,hx⟩ := code_list_IS_SUFFIX loc (ZIP (fs.map Prod.fst,p.1)) p.2
    obtain ⟨y,hy⟩ := calls_IS_SUFFIX _ _ _ _ (show calls (fs.map Prod.snd) (insert_each loc fs.length g0) = (p.1,p.2) from rfl)
    refine ⟨x++y,?_⟩
    rw [hx,hy,SND_insert_each,List.append_assoc]

/-- The compiler state after a function block. -/
def blkOut (fs : List (Nat × exp)) (loc : Nat) (g0 : calls_state) : List (Nat × exp) × calls_state :=
  let p := calls (fs.map Prod.snd) (insert_each loc fs.length g0)
  if LIST_REL isClosed fs p.1 then
    (calls_list .None 1 loc fs,code_list loc (ZIP (fs.map Prod.fst,p.1)) p.2)
  else
    let q := calls (fs.map Prod.snd) g0
    (ZIP (fs.map Prod.fst,q.1),q.2)

theorem blkRel {fs : List (Nat × exp)} {loc : Nat} {g0 gs m G l c}
    (e : blkOut fs loc g0 = (gs,m))
    (fn : every_Fn_SOME (fs.map Prod.snd)) (vs : every_Fn_vs_NONE (fs.map Prod.snd))
    (w : wfg g0) (nd : (code_locs (fs.map Prod.snd) ++ blk loc fs.length).Nodup)
    (dj : ∀ i ∈ code_locs (fs.map Prod.snd) ++ blk loc fs.length, i + 1 ∉ keys g0) :
    wfg m ∧ subg g0 m ∧
    (∀ i, domain m.1 i → domain g0.1 i ∨ i ∈ code_locs (fs.map Prod.snd) ++ blk loc fs.length) ∧
    (subg m G → (∀ i ∈ code_locs (fs.map Prod.snd) ++ blk loc fs.length, ¬ domain m.1 i → l i) →
      code_includes m.2 c → recclosure_rel G l c loc fs gs) := by
  obtain ⟨n1,n2,dd⟩ := List.nodup_append.mp nd
  have wf : recclosure_wf loc fs := by
    refine ⟨fn,vs,?_,(distinct _).mpr n1⟩
    rw [disIff]
    intro i hi hc
    obtain ⟨j,hj,rfl⟩ := (genMem _ _ _).mp hi
    exact dd _ hc _ ((genMem _ _ _).mpr ⟨j,hj,Nat.add_comm _ _⟩) rfl
  have d1 : DISJOINT (IMAGE Nat.succ (LIST_TO_SET (code_locs (fs.map Prod.snd)))) (LIST_TO_SET (keys g0)) :=
    disKeys.mpr fun i hi => dj i (List.mem_append_left _ hi)
  have d2 : DISJOINT (LIST_TO_SET (GENLIST (fun i => 2*i+loc+1) fs.length)) (LIST_TO_SET (keys g0)) := by
    rw [disIff]
    intro i hi
    obtain ⟨j,hj,rfl⟩ := (genMem _ _ _).mp hi
    rw [Nat.add_comm (2*j)]
    exact dj _ (List.mem_append_right _ ((genMem _ _ _).mpr ⟨j,hj,rfl⟩))
  unfold blkOut at e
  dsimp only at e
  split at e
  · rename_i hc
    cases e
    obtain ⟨a,b,d⟩ := blkFacts w nd dj
    refine ⟨a,b,d,fun s r i => ⟨g0,wf,w,d1,d2,?_⟩⟩
    dsimp only
    rw [if_pos hc]
    refine ⟨⟨_,_,rfl⟩,s,?_,i⟩
    rintro k ⟨hk,hn⟩
    exact r k (List.mem_append_left _ hk) (by rw [FST_code_list]; exact hn)
  · rename_i hc
    cases e
    obtain ⟨a,b,d⟩ := midFacts (show calls (fs.map Prod.snd) g0 = (_,_) from rfl) w n1
      (fun i hi => dj i (List.mem_append_left _ hi))
    refine ⟨a,b,fun i hi => (d i hi).imp id (List.mem_append_left _),fun s r i => ⟨g0,wf,w,d1,d2,?_⟩⟩
    dsimp only
    rw [if_neg hc]
    refine ⟨rfl,s,?_,?_,i⟩
    · rintro k ⟨hk,hn⟩
      exact r k (List.mem_append_left _ hk) hn
    · intro k hk
      obtain ⟨j,hj,rfl⟩ := (genMem _ _ _).mp hk
      have hb : 2*j+loc ∈ blk loc fs.length := (genMem _ _ _).mpr ⟨j,hj,Nat.add_comm _ _⟩
      apply r _ (List.mem_append_right _ hb)
      intro h
      rcases d _ h with h|h
      · exact dj _ (List.mem_append_right _ hb) ((wfKey w _).mpr h)
      · exact dd _ h _ hb rfl

/-- What a related closure body looks like when it is entered. -/
theorem openRec {G : calls_state} {l : HOL.set Nat} {c : Code} {loc : Nat} {fs gs : List (Nat × exp)} {i : Nat}
    (r : recclosure_rel G l c loc fs gs) (hi : i < fs.length) :
    (∃ t e ga gb md, (EL i gs).2 = Call t 0 (2*i+loc+1) (GENLIST_Var t 1 (EL i fs).1) ∧
      (∀ j, fv j [e] → j < (EL i fs).1) ∧
      FLOOKUP c (2*i+loc+1) = some ((EL i fs).1,e,md) ∧ St [(EL i fs).2] ga [e] gb G l c) ∨
    (∃ ga gb, St [(EL i fs).2] ga [(EL i gs).2] gb G l c) := by
  obtain ⟨h,⟨fn,vs,dl,nd⟩,w,d1,d2,r⟩ := r
  have nd := (distinct _).mp nd
  have d1 := disKeys.mp d1
  have hi' : i < (fs.map Prod.snd).length := by simpa using hi
  have fni : every_Fn_SOME [EL i (fs.map Prod.snd)] :=
    (evMem _ _).mp ((every_Fn_SOME_EVERY _).mp fn) _ (elMem i _ hi')
  have vsi : every_Fn_vs_NONE [EL i (fs.map Prod.snd)] :=
    (evMem _ _).mp ((every_Fn_vs_NONE_EVERY _).mp vs) _ (elMem i _ hi')
  have ndi := nd.sublist (codeMem hi')
  have em := elMap Prod.snd fs i hi
  dsimp only at r
  split at r
  case isFalse =>
    right
    obtain ⟨rfl,s,sl,_,inc⟩ := r
    obtain ⟨ga,gb,e,_,_,s3,wa,_,dk,_,rr⟩ := calls_el_sing _ _ _ _ i
      ⟨(show calls (fs.map Prod.snd) h = (_,_) from rfl),hi',w.2,(distinct _).mpr nd,disKeys.mpr d1,w,fn⟩
    refine ⟨ga,gb,?_⟩
    rw [elZip _ _ _ hi (by simpa [callsLen] using hi)]
    rw [em] at e fni vsi ndi dk rr
    exact ⟨e,fni,vsi,wa,ndi,disKeys.mp dk,subg_trans _ _ _ ⟨s3,s⟩,
      fun k hk hn => sl k (rr k ⟨hk,hn⟩),code_includes_subg _ _ _ s3 inc⟩
  case isTrue hc =>
    left
    obtain ⟨⟨t,n,rfl⟩,s,sl,inc⟩ := r
    have bdj : ∀ j ∈ blk loc fs.length, j + 1 ∉ keys h := by
      intro j hj hk
      obtain ⟨k,hk',rfl⟩ := (genMem _ _ _).mp hj
      exact disIff.mp d2 (loc+2*k+1) ((genMem _ _ _).mpr ⟨k,hk',by omega⟩) hk
    have bnd : (blk loc fs.length).Nodup := by
      clear hc s sl inc bdj d2 dl hi hi'
      generalize fs.length = n
      have sn (z : Nat) (xs : List Nat) : SNOC z xs = xs ++ [z] := by
        induction xs <;> simp [SNOC, *]
      induction n with
      | zero => exact List.nodup_nil
      | succ n ih =>
        rw [blk,GENLIST,sn,List.nodup_append]
        refine ⟨ih,by simp,?_⟩
        intro a ha b hb e
        obtain ⟨k,hk,rfl⟩ := (genMem _ _ _).mp ha
        simp at hb
        omega
    have dcb : ∀ a ∈ code_locs (fs.map Prod.snd), a ∉ blk loc fs.length := by
      intro a ha hb
      obtain ⟨k,hk,rfl⟩ := (genMem _ _ _).mp hb
      exact disIff.mp dl _ ((genMem _ _ _).mpr ⟨k,hk,Nat.add_comm _ _⟩) ha
    have nd2 : (code_locs (fs.map Prod.snd) ++ blk loc fs.length).Nodup :=
      List.nodup_append.mpr ⟨nd,bnd,fun a ha b hb e => dcb a ha (e ▸ hb)⟩
    obtain ⟨wm,_,_⟩ := blkFacts w nd2 (fun j hj => (List.mem_append.mp hj).elim (d1 j) (bdj j))
    generalize hp : calls (fs.map Prod.snd) (insert_each loc fs.length h) = p at *
    obtain ⟨es,q⟩ := p
    dsimp only at *
    have hlen : es.length = fs.length := by
      have := callsLen (fs.map Prod.snd) (insert_each loc fs.length h)
      rw [hp] at this; simpa using this
    obtain ⟨ls,hls⟩ := calls_IS_SUFFIX _ _ _ _ hp
    let T := (code_list loc (ZIP (fs.map Prod.fst,es)) q).2
    let u := insert_each' T loc fs.length h
    have hu : calls (fs.map Prod.snd) u = (es,q.1,ls ++ u.2) := by
      apply calls_replace_SND _ _ _ _ _ ls ⟨hp,?_,hls⟩
      exact (FST_insert_each' _ _ _ _).symm
    have wu : wfg u := by
      apply wfg_insert_each' _ _ _ _ ⟨w,?_⟩
      rw [disIff]
      exact fun j hj hk => bdj j hj ((wfKey w j).mpr hk)
    have du : ∀ j ∈ code_locs (fs.map Prod.snd), j + 1 ∉ keys u := by
      intro j hj hk
      have hd := (wfKey wu j).mp hk
      rw [FST_insert_each',domain_FST_insert_each] at hd
      rcases hd with hd|hd
      · exact disIff.mp dl _ hd hj
      · exact d1 j hj ((wfKey w j).mpr hd)
    obtain ⟨ga,gb,e,_,_,s3,wa,_,dk,_,rr⟩ := calls_el_sing _ _ _ _ i
      ⟨hu,hi',wu.2,(distinct _).mpr nd,disKeys.mpr du,wu,fn⟩
    have look (j : Nat) (hj : j < fs.length) :
        ALOOKUP T (2*j+loc+1) = some ((EL j fs).1,EL j es) := by
      unfold T
      rw [ALOOKUP_code_list]
      unfold option_some
      have hx : ∃ k, k < (ZIP (fs.map Prod.fst,es)).length ∧ 2*j+loc+1 = loc+2*k+1 :=
        ⟨j,by rw [zipLen _ _ hlen]; exact hj,by omega⟩
      rw [dif_pos hx]
      have hy := Classical.epsilon_spec hx
      rw [show Classical.epsilon (fun k => k < (ZIP (fs.map Prod.fst,es)).length ∧
          2*j+loc+1 = loc+2*k+1) = j by omega]
      exact congrArg some (elZip _ _ _ hj (by omega))
    have s4 : subg (q.1,ls ++ u.2) (code_list loc (ZIP (fs.map Prod.fst,es)) q) := by
      rw [SND_insert_each] at hls
      apply subg_insert_each' q ls loc h gb fs es T ⟨s3,hls,hlen.symm,w,?_,?_,look⟩
      · rw [disIff]
        rintro a ha ⟨b,rfl,hb⟩
        obtain ⟨k,hk,e⟩ := (genMem _ _ _).mp ha
        apply bdj b ((genMem _ _ _).mpr ⟨k,hk,by omega⟩) ((wfKey w b).mpr hb)
      · rw [disIff]
        rintro a ha ⟨b,rfl,hb⟩
        have hh := (distinct _).mp wm.2
        rw [MAP_FST_code_list,hls,List.map_append] at hh
        have := (List.nodup_append.mp (List.nodup_append.mp hh).2.1).2.2
        exact this _ ha _ ((wfKey w b).mpr hb) rfl
    have s5 := subg_trans _ _ _ ⟨s3,s4⟩
    obtain ⟨md,hm⟩ := inc _ _ (look i hi)
    refine ⟨t,EL i es,ga,gb,md,?_,?_,hm,?_⟩
    · rw [atCall _ _ _ _ _ hi]
    · intro j hj
      exact relEl hc i hi j ((free_thm [EL i es] j).2.mp hj)
    · rw [em] at e fni vsi ndi dk rr
      exact ⟨e,fni,vsi,wa,ndi,disKeys.mp dk,subg_trans _ _ _ ⟨s5,s⟩,
        fun k hk hn => sl k (rr k ⟨hk,hn⟩),code_includes_subg _ _ _ s5 inc⟩

variable {κ φ : Type}

/-! ## Environments -/

/-- `env_rel` with the set of needed variables given as a predicate. -/
def ER (R : v → v → Prop) (a b : List v) (F : Nat → Prop) : Prop :=
  if a.length = b.length then LIST_REL R a b else
  ∀ i, F i → i < a.length ∧ i < b.length ∧ R (EL i a) (EL i b)

theorem ER.mono {R a b F F'} (h : ER R a b F) (s : ∀ i, F' i → F i) : ER R a b F' := by
  unfold ER at *
  split at h
  · rw [if_pos (by assumption)]; exact h
  · rw [if_neg (by assumption)]; exact fun i hi => h i (s i hi)

theorem ER.lift {R R' a b F} (h : ER R a b F) (s : ∀ x y, R x y → R' x y) : ER R' a b F := by
  unfold ER at *
  split at h
  · rw [if_pos (by assumption)]; exact relMono h fun x _ y _ => s x y
  · rw [if_neg (by assumption)]
    exact fun i hi => ⟨(h i hi).1,(h i hi).2.1,s _ _ (h i hi).2.2⟩

theorem ER.app {R a b F F' x y} (h : ER R a b F) (r : LIST_REL R x y)
    (s : ∀ i, F' (i + x.length) → F i) : ER R (x++a) (y++b) F' := by
  have hl := llen r
  unfold ER at *
  simp only [List.length_append]
  split at h
  · rw [if_pos (by omega)]; exact relAp r h
  · rw [if_neg (by omega)]
    intro i hi
    by_cases hx : i < x.length
    · rw [elAppL _ _ _ hx,elAppL _ _ _ (by omega)]
      exact ⟨by omega,by omega,relEl r i hx⟩
    · obtain ⟨j,rfl⟩ : ∃ j, i = j + x.length := ⟨i - x.length,by omega⟩
      obtain ⟨h1,h2,h3⟩ := h j (s j hi)
      refine ⟨by omega,by omega,?_⟩
      rw [elAppR]
      rw [hl,elAppR]
      exact h3

theorem ER.of {R a b k ys} {F : Nat → Prop} (h : env_rel R a b k ys)
    (s : ∀ i, F i → EXISTS (fun z => fv1 (z.1+k+i) z.2) ys) : ER R a b F := by
  unfold env_rel at h
  unfold ER
  split at h
  · rw [if_pos (by assumption)]; exact h
  · rw [if_neg (by assumption)]; exact fun i hi => h i (s i hi)

theorem ER.to {R a b k ys} {F : Nat → Prop} (h : ER R a b F)
    (s : ∀ i, EXISTS (fun z => fv1 (z.1+k+i) z.2) ys → F i) : env_rel R a b k ys := by
  unfold ER at h
  unfold env_rel
  split at h
  · rw [if_pos (by assumption)]; exact h
  · rw [if_neg (by assumption)]; exact fun i hi => h i (s i hi)

theorem existsMem {α : Type} (P : α → Prop) (xs : List α) : EXISTS P xs ↔ ∃ x ∈ xs, P x := by
  induction xs <;> simp_all [EXISTS]

theorem envFrom {g l c a b k ys} (h : env_rel (v_rel g l c) a b k ys) :
    clos_callProof.Aux.env g l c a b k ys := by
  unfold env_rel at h
  split at h
  · exact .same _ _ (vsFrom h)
  · exact .diff (by assumption) (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1) (fun i hi => (h i hi).2.2)

/-! ## Invariants -/

abbrev Src (κ φ : Type) := state (abs_calls_state × κ) φ

structure Inv (g : calls_state) (l : HOL.set Nat) (s : Src κ φ) (t : state κ φ) : Prop where
  ci : code_inv (some g) l s.code s.compile s.compile_oracle t.code t.compile t.compile_oracle
  ws : wfv_state g l t.code s
  wg : wfg g
  dis : DISJOINT l (domain g.1)
  rel : state_rel g l s t

structure Ext (g : calls_state) (l : HOL.set Nat) (c : Code) (g' : calls_state) (l' : HOL.set Nat) (c' : Code) : Prop where
  sg : subg g g'
  sl : SUBSET l l'
  sc : SUBMAP c c'

theorem Ext.refl {g l c} (w : wfg g) : Ext g l c g l c :=
  ⟨wfg_subg_refl g w,fun _ h => h,fun _ h => ⟨h,rfl⟩⟩

theorem Ext.trans {g l c g' l' c' g2 l2 c2} (a : Ext g l c g' l' c') (b : Ext g' l' c' g2 l2 c2) :
    Ext g l c g2 l2 c2 :=
  ⟨subg_trans _ _ _ ⟨a.sg,b.sg⟩,fun x h => b.sl x (a.sl x h),
    fun x h => ⟨(b.sc x (a.sc x h).1).1,(a.sc x h).2.trans (b.sc x (a.sc x h).1).2⟩⟩

theorem Ext.v {g l c g' l' c' x y} (e : Ext g l c g' l' c') (h : v_rel g l c x y) : v_rel g' l' c' x y :=
  v_rel_SUBMAP_subg _ _ _ _ _ _ _ _ ⟨h,e.sc,e.sl,e.sg⟩

theorem Ext.vs {g l c g' l' c' x y} (e : Ext g l c g' l' c') (h : LIST_REL (v_rel g l c) x y) :
    LIST_REL (v_rel g' l' c') x y :=
  LIST_REL_v_rel_subg _ _ _ _ _ _ _ _ ⟨h,e.sg,e.sl,e.sc⟩

theorem Ext.wf {g l c g' l' c' x} (e : Ext g l c g' l' c') (h : wfv g l c x) : wfv g' l' c' x :=
  wfv_subg _ _ _ _ _ _ _ ⟨h,e.sc,e.sg,e.sl⟩

theorem Ext.wfs {g l c g' l' c' x} (e : Ext g l c g' l' c') (h : EVERY (wfv g l c) x) : EVERY (wfv g' l' c') x :=
  EVERY_wfv_subg _ _ _ _ _ _ _ ⟨h,e.sc,e.sg,e.sl⟩

theorem Ext.st {g l c g' l' c' xs g0 ys h} (e : Ext g l c g' l' c') (s : St xs g0 ys h g l c) :
    St xs g0 ys h g' l' c' := s.lift e.sg e.sl e.sc

theorem Ext.er {g l c g' l' c' a b F} (e : Ext g l c g' l' c') (h : ER (v_rel g l c) a b F) :
    ER (v_rel g' l' c') a b F := h.lift fun _ _ => e.v

theorem Inv.clk {g l} {s : Src κ φ} {t : state κ φ} (h : Inv g l s t) (n : Nat) :
    Inv g l {s with clock := n} {t with clock := n} :=
  ⟨h.ci,h.ws,h.wg,h.dis,state_rel_with_clock _ _ _ _ _ h.rel⟩

theorem Inv.dec {g l} {s : Src κ φ} {t : state κ φ} (h : Inv g l s t) (n : Nat) :
    Inv g l (dec_clock n s) (dec_clock n t) := by
  have e := h.rel.2.1
  unfold dec_clock
  rw [e]
  exact h.clk _

theorem Inv.incl {g l} {s : Src κ φ} {t : state κ φ} (h : Inv g l s t) : code_includes g.2 t.code := by
  obtain ⟨_,_,_,⟨d,a,_,_,_,tab,eg⟩,_⟩ := h.ci
  have e := Option.some.inj (eg trivial)
  subst e
  intro k x hx
  refine ⟨empty_metadata,?_⟩
  unfold FLOOKUP
  rw [tab,Aux.look_alist_to_fmap,ALOOKUP_add_metadata,show ALOOKUP a k = some x from hx]
  rfl

/-! ## Simulations -/

def inc (t : state κ φ) (k : Nat) : state κ φ := {t with clock := t.clock + k}

theorem inc0 (t : state κ φ) : inc t 0 = t := rfl
theorem incAdd (t : state κ φ) (n m : Nat) : inc t (n+m) = inc (inc t n) m := by
  simp only [inc,Nat.add_assoc]

theorem decInc {d : Nat} {t : state κ φ} (h : d ≤ t.clock) (k : Nat) :
    dec_clock d (inc t k) = inc (dec_clock d t) k := by
  simp only [inc,dec_clock,show t.clock + k - d = t.clock - d + k by omega]

def Sim (g : calls_state) (l : HOL.set Nat) (t : state κ φ) (r : result (List v) v × Src κ φ)
    (run : state κ φ → result (List v) v × state κ φ) : Prop :=
  ∃ k r' u g' l', run (inc t k) = (r',u) ∧ Inv g' l' r.2 u ∧ Ext g l t.code g' l' u.code ∧
    every_result (EVERY (wfv g' l' u.code)) (wfv g' l' u.code) r.1 ∧
    result_rel (LIST_REL (v_rel g' l' u.code)) (v_rel g' l' u.code) r.1 r'

theorem Sim.step {g l} {t : state κ φ} {r run g' l'} {u : state κ φ} {run2} (k : Nat)
    (e : Ext g l t.code g' l' u.code) (h : Sim g' l' u r run2)
    (eq : ∀ n, run (inc t (k+n)) = run2 (inc u n)) : Sim g l t r run := by
  obtain ⟨n,r',w,g2,l2,er,i,x,ev,rr⟩ := h
  exact ⟨k+n,r',w,g2,l2,(eq n).trans er,i,e.trans x,ev,rr⟩

theorem Sim.val {g l} {t : state κ φ} {run g' l'} {s : Src κ φ} {u : state κ φ} {x y} (k : Nat)
    (eq : run (inc t k) = (Rval y,u)) (i : Inv g' l' s u) (e : Ext g l t.code g' l' u.code)
    (w : EVERY (wfv g' l' u.code) x) (r : LIST_REL (v_rel g' l' u.code) x y) :
    Sim g l t (Rval x,s) run := ⟨k,_,u,g',l',eq,i,e,w,r⟩

theorem Sim.err {g l} {t : state κ φ} {run g' l'} {s : Src κ φ} {u : state κ φ} {x y} (k : Nat)
    (eq : run (inc t k) = (Rerr y,u)) (i : Inv g' l' s u) (e : Ext g l t.code g' l' u.code)
    (w : every_error_result (wfv g' l' u.code) x) (r : exc_rel (v_rel g' l' u.code) x y) :
    Sim g l t (Rerr x,s) run := ⟨k,_,u,g',l',eq,i,e,w,r⟩

theorem more {xs a} {s u : state κ φ} {r k} (e : evaluate (xs,a,inc s k) = (r,u))
    (h : r ≠ Rerr (Rabort Rtimeout_error)) (n : Nat) :
    evaluate (xs,a,inc s (k+n)) = (r,inc u n) := by
  rw [incAdd]
  exact evaluate_add_clock _ _ _ _ _ ⟨e,h⟩ n

theorem simCases {xs a ys b g l} {s : Src κ φ} {t : state κ φ}
    (h : Sim g l t (evaluate (xs,a,s)) (fun t => evaluate (ys,b,t))) :
    ∃ k u g' l' w, Inv g' l' w u ∧ Ext g l t.code g' l' u.code ∧ w.clock ≤ s.clock ∧
    ((∃ x y, EVERY (wfv g' l' u.code) x ∧ LIST_REL (v_rel g' l' u.code) x y ∧ LENGTH xs = LENGTH x ∧
      evaluate (xs,a,s) = (Rval x,w) ∧ ∀ n, evaluate (ys,b,inc t (k+n)) = (Rval y,inc u n)) ∨
     (∃ x y, every_error_result (wfv g' l' u.code) x ∧ exc_rel (v_rel g' l' u.code) x y ∧
      evaluate (xs,a,s) = (Rerr x,w) ∧ evaluate (ys,b,inc t k) = (Rerr y,u))) := by
  obtain ⟨k,r',u,g',l',eq,i,e,w,r⟩ := h
  generalize hz : evaluate (xs,a,s) = z at *
  obtain ⟨q,w'⟩ := z
  refine ⟨k,u,g',l',w',i,e,evaluate_clock_help.1 (xs,a,s) _ _ hz,?_⟩
  cases q <;> cases r' <;> simp only [result_rel] at r <;> try contradiction
  · exact .inl ⟨_,_,w,r,evaluate_IMP_LENGTH hz,rfl,more eq (by simp)⟩
  · exact .inr ⟨_,_,w,r,rfl,eq⟩

def PE (xs : List exp) (s : Src κ φ) : Prop :=
  ∀ {g0 ys g G l a b} {t : state κ φ}, (evaluate (xs,a,s)).1 ≠ Rerr (Rabort Rtype_error) →
    St xs g0 ys g G l t.code → Inv G l s t → EVERY (wfv G l t.code) a →
    ER (v_rel G l t.code) a b (fun i => fv i ys) →
    Sim G l t (evaluate (xs,a,s)) (fun t => evaluate (ys,b,t))

def PA (xs : List v) (s : Src κ φ) : Prop :=
  ∀ {o f f' xs' G l} {t : state κ φ}, (evaluate_app o f xs s).1 ≠ Rerr (Rabort Rtype_error) →
    Inv G l s t → wfv G l t.code f → EVERY (wfv G l t.code) xs → v_rel G l t.code f f' →
    LIST_REL (v_rel G l t.code) xs xs' →
    Sim G l t (evaluate_app o f xs s) (fun t => evaluate_app o f' xs' t)

/-! ## Calls -/

theorem callEq {es env vs e md tr k dest} {u u1 : state κ φ}
    (h : evaluate (es,env,u) = (Rval vs,u1)) (c : FLOOKUP u1.code dest = some (vs.length,e,md)) :
    evaluate ([Call tr k dest es],env,u) =
      if u1.clock < k + 1 then (Rerr (Rabort Rtimeout_error),{u1 with clock := 0})
      else evaluate ([e],vs,dec_clock (k+1) u1) := by
  have q := (evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.1 es tr k u env dest
  rw [q,h]
  simp only [find_code,c,LENGTH,if_true]

theorem varsEq {env : List v} {n : Nat} (u : state κ φ) (tr i) (h : n ≤ env.length) :
    evaluate (GENLIST_Var tr i n,env,u) = (Rval (TAKE n env),u) := by
  rw [evaluate_GENLIST_Var_tra,if_pos h]

/-- A direct call of a known function does the same as the application of the closure. -/
theorem knownApp {G l loc f f' xs xs' x tr es env} {u t : state κ φ}
    (hd : dest_closure t.max_app (some loc) f xs = some x) (vf : v_rel G l t.code f f')
    (vx : LIST_REL (v_rel G l t.code) xs xs') (ne : xs ≠ []) (wG : wfg G) (dom : domain G.1 loc) (nl : ¬ l loc)
    (hi : code_includes G.2 t.code)
    (hu : evaluate (es,env,u) = (Rval xs',t)) :
    evaluate ([Call tr xs'.length (loc+1) es],env,u) = evaluate_app (some loc) f' xs' t := by
  have hl := llen vx
  have ne' : xs' ≠ [] := by
    rintro rfl
    exact ne (List.eq_nil_of_length_eq_zero hl)
  obtain ⟨e,l1,fs,n,ls,_,_,l2,t2,_,_,_,_,_,_,look,hd2,_⟩ :=
    dest_closure_v_rel_lookup (α := Nat) _ _ _ _ _ _ _ _ _ _ ⟨hd,vf,vx,wG,dom,nl⟩
  obtain ⟨md,hm⟩ := hi _ _ look
  dsimp only at hm
  rw [hl] at hm hd2
  rw [callEq hu hm,evaluate_app_rw _ _ _ _ ne',hd2]
  simp only [LENGTH,List.length_nil,Nat.sub_zero]
  by_cases h1 : t.clock < xs'.length
  · rw [if_pos h1,if_pos (by omega)]
  rw [if_neg h1]
  have hv := varsEq (env := xs' ++ l2) (n := xs'.length) (dec_clock xs'.length t) t2 1 (by simp)
  rw [show TAKE xs'.length (xs' ++ l2) = xs' by simp [TAKE]] at hv
  rw [callEq (tr := t2) (k := 0) hv hm]
  by_cases h2 : t.clock < xs'.length + 1
  · rw [if_pos h2,if_pos (by simp only [dec_clock]; omega)]
    rfl
  · rw [if_neg h2,if_neg (by simp only [dec_clock]; omega)]
    have hs : dec_clock (0+1) (dec_clock xs'.length t) = dec_clock (xs'.length+1) t := by
      simp only [dec_clock,Nat.sub_sub,Nat.zero_add]
    rw [hs]
    generalize evaluate ([EL n ls],xs',dec_clock (xs'.length+1) t) = z
    rcases z with ⟨(_|⟨w,_|_⟩)|_,_⟩ <;> simp only [evaluate_app_NIL]

/-! ## Applications -/

theorem appStep (xs : List v) (s : Src κ φ)
    (ie : ∀ es (w : Src κ φ), w.clock ≤ s.clock ∧
      (w.clock = s.clock → exp3_alt_size es < LENGTH xs) → PE es w)
    (ia : ∀ ys (w : Src κ φ), w.clock ≤ s.clock ∧
      (w.clock = s.clock → LENGTH ys < LENGTH xs) → PA ys w) : PA xs s := by
  intro o f f' xs' G l t nt iv wf wx vf vx
  have hc : s.clock = t.clock := iv.rel.2.1
  have hm : s.max_app = t.max_app := iv.rel.2.2.1
  have hl := llen vx
  have rf := Ext.refl (l := l) (c := t.code) iv.wg
  by_cases ne : xs = []
  · subst ne
    cases xs' with
    | cons => contradiction
    | nil =>
      simp only [evaluate_app_NIL]
      exact Sim.val 0 rfl iv rf ⟨wf,trivial⟩ ⟨vf,trivial⟩
  have ne' : xs' ≠ [] := by
    rintro rfl
    exact ne (List.eq_nil_of_length_eq_zero hl)
  have ap := evaluate_app_rw xs o f s ne
  have aq (u : state κ φ) := evaluate_app_rw xs' o f' u ne'
  cases hd : dest_closure s.max_app o f xs with
  | none => rw [ap,hd] at nt; exact absurd rfl nt
  | some x =>
    obtain ⟨x2,hd2,hx⟩ := dest_closure_v_rel _ _ _ _ _ _ _ _ _ _ ⟨hd,vf,vx⟩
    have hd3 (k : Nat) : dest_closure (inc t k).max_app o f' xs' = some x2 := by
      rw [← hd2,hm]; rfl
    cases x with
    | Partial_app c1 =>
      obtain ⟨c2,rfl,hv⟩ := hx
      have wc := dest_closure_partial_wfv _ _ _ _ _ _ _ _ ⟨hd,wx,wf⟩
      rw [hd] at ap
      dsimp only at ap
      by_cases hk : s.clock < LENGTH xs
      · rw [ap,if_pos hk]
        refine Sim.err (y := Rabort Rtimeout_error) 0 ?_ (iv.clk 0) rf trivial rfl
        dsimp only
        rw [aq,hd3 0]
        exact if_pos (show t.clock < xs'.length by simp only [LENGTH] at hk; omega)
      · rw [ap,if_neg hk]
        refine Sim.val (y := [c2]) 0 ?_ (iv.dec (LENGTH xs)) rf ⟨wc,trivial⟩ ⟨hv,trivial⟩
        dsimp only
        rw [aq,hd3 0]
        dsimp only
        rw [if_neg (show ¬ (inc t 0).clock < LENGTH xs' by simp only [LENGTH,inc] at hk ⊢; omega)]
        rw [show LENGTH xs = LENGTH xs' from hl]
        rfl
    | Full_app e1 args1 rest1 =>
      obtain ⟨fs,loc,i,gs,args2,rest2,n,rfl,hb,lr,rr,hi,hel⟩ := hx
      dsimp only at hb
      generalize (if is_Recclosure f' then List.length gs else 0) = m at hb
      obtain ⟨la,lb,lt,le⟩ := hb
      obtain ⟨_,_,_,_,_,_,wa,wr,_⟩ := dest_closure_full_wfv (α := Nat) (β := Nat) _ _ _ _ _ _ _ _ _ _ ⟨hd,wf,wx⟩
      have hlt := dest_closure_length _ _ _ _ _ _ _ () hd
      have hr := llen lr
      obtain ⟨d,hdd⟩ : ∃ d, d = LENGTH xs - LENGTH rest1 := ⟨_,rfl⟩
      have hdd' : LENGTH xs' - LENGTH rest2 = d := by simp only [LENGTH] at *; omega
      have dp : 0 < d := by omega
      simp only [hd,← hdd] at ap
      by_cases hk : s.clock < d
      · rw [ap,if_pos hk]
        refine Sim.err (y := Rabort Rtimeout_error) 0 ?_ (iv.clk 0) rf trivial rfl
        dsimp only
        rw [aq,hd3 0]
        dsimp only
        rw [hdd']
        exact if_pos (show t.clock < d by omega)
      rw [if_neg hk] at ap
      have aq' (k : Nat) : evaluate_app o f' xs' (inc t k) =
          match evaluate ([(EL i gs).2],args2,inc (dec_clock d t) k) with
          | (.Rval [w], s1) => evaluate_app o w rest2 s1
          | res => res := by
        rw [aq,hd3 k]
        dsimp only
        rw [hdd',if_neg (show ¬ (inc t k).clock < d by simp only [inc]; omega),decInc (by omega)]
        generalize evaluate ([(EL i gs).2],args2,inc (dec_clock d t) k) = z
        rcases z with ⟨(_|⟨_,_|_⟩)|_,_⟩ <;> rfl
      have nt1 : (evaluate ([e1],args1,dec_clock d s)).1 ≠ Rerr (Rabort Rtype_error) := by
        intro he
        apply nt
        rw [ap]
        generalize evaluate ([e1],args1,dec_clock d s) = z at he
        obtain ⟨_,_⟩ := z
        dsimp only at he
        subst he
        rfl
      have cl : (dec_clock d s).clock < s.clock := by simp only [dec_clock]; omega
      have core : Sim G l (dec_clock d t) (evaluate ([e1],args1,dec_clock d s))
          (fun t => evaluate ([(EL i gs).2],args2,t)) := by
        have hn : (EL i fs).1 = n := by rw [hel]
        have he1 : (EL i fs).2 = e1 := by rw [hel]
        have ie1 : PE [e1] (dec_clock d s) := ie _ _ ⟨by omega,by omega⟩
        rcases openRec rr hi with ⟨t1,e,ga,gb,md,h1,h2,h3,h4⟩|⟨ga,gb,h4⟩
        · rw [hn] at h1 h2 h3
          rw [he1] at h4
          have er : ER (v_rel G l t.code) args1 (TAKE n args2) (fun i => fv i [e]) := by
            unfold ER
            have hm2 : (TAKE n args2).length = n := by simp; omega
            split
            · rename_i heq
              rw [hm2] at heq
              have m0 : m = 0 := by omega
              rw [m0,Nat.add_zero] at lt
              rw [show TAKE n args1 = args1 from List.take_of_length_le (Nat.le_of_eq heq)] at lt
              exact lt
            · intro j hj
              have hj' := h2 j hj
              refine ⟨by omega,by omega,?_⟩
              have z := relEl lt j (by simp; omega)
              rw [elTake args1 j (n+m) (by omega) la,elTake args2 j (n+m) (by omega) lb] at z
              rw [elTake args2 j n hj' (by omega)]
              exact z
          have sim := ie1 (t := dec_clock d t) nt1 h4 (iv.dec d) wa er
          refine Sim.step (t := dec_clock d t) 1 (show Ext G l (dec_clock d t).code G l (dec_clock d t).code from rf) sim ?_
          intro k
          dsimp only
          rw [h1]
          have hv := varsEq (env := args2) (n := n) (inc (dec_clock d t) (1+k)) t1 1 (by omega)
          rw [callEq hv (md := md) (e := e) (by
            rw [show (TAKE n args2).length = n by simp; omega]; exact h3)]
          rw [if_neg (by simp only [inc]; omega)]
          congr 3
          simp only [dec_clock,inc]
          congr 1
          omega
        · rw [he1] at h4
          apply ie1 (t := dec_clock d t) nt1 h4 (iv.dec d) wa
          have hz := (arity _ _ _ _ _ _ rr).2 i hi
          rw [hn] at hz
          have hy : EL i gs = (n,(EL i gs).2) := Prod.ext hz rfl
          generalize (EL i gs).2 = e2 at hy
          rw [hy] at le
          have := envStep _ _ args1 args2 _ 0 [(n,e2)] [(0,e2)] (by
            intro j hj
            simp only [EXISTS,or_false] at hj ⊢
            rw [show n + m + j = 0 + 0 + (n + m + j) by omega]
            exact hj) le lt la lb
          exact ER.of this (fun j hj => by
            simp only [EXISTS,or_false,Nat.zero_add]; exact hj)
      obtain ⟨k,u,g',l',w,iv',ex,cw,⟨x,y,wx',rx,len,ev,et⟩|⟨x,y,wx',rx,ev,et⟩⟩ := simCases core
      · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len.symm
        obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp ((llen rx).symm.trans len.symm)
        rw [ev] at ap
        dsimp only at ap
        rw [ap] at nt ⊢
        have ia1 : PA rest1 w := ia _ _ ⟨by omega,by omega⟩
        refine Sim.step (t := t) k (show Ext G l t.code g' l' u.code from ex)
          (ia1 nt iv' wx'.1 (ex.wfs wr) rx.1 (ex.vs lr)) ?_
        intro j
        dsimp only
        rw [aq',et j]
      · rw [ev] at ap
        dsimp only at ap
        rw [ap]
        refine Sim.err k ?_ iv' ex wx' rx
        dsimp only
        rw [aq',et]

/-! ## Installation of code -/

theorem installInv {xs : List v} {s s1 : state κ φ} {r} (h : do_install xs s = (r,s1))
    (nt : r ≠ Rerr (Rabort Rtype_error)) :
    ∃ v1 v2 bytes data, xs = [v1,v2] ∧ v_to_mlstring v1 = some bytes ∧ v_to_words v2 = some data ∧
      s.compile (s.compile_oracle 0).1 (s.compile_oracle 0).2 =
        some (bytes,data,(misc.shift_seq 1 s.compile_oracle 0).1) ∧
      (s.compile_oracle 0).2.1 ≠ [] ∧
      s1 = {s with
        code := FUPDATE_LIST s.code (s.compile_oracle 0).2.2
        compile_oracle := misc.shift_seq 1 s.compile_oracle
        ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle
        clock := s.clock - 1} ∧
      r = if s.clock = 0 then Rerr (Rabort Rtimeout_error) else Rval (s.compile_oracle 0).2.1 := by
  unfold do_install at h
  split at h <;> try (cases h; exact absurd rfl nt)
  rename_i v1 v2
  split at h <;> try (cases h; exact absurd rfl nt)
  rename_i bytes data h1 h2
  dsimp only at h
  split at h <;> try (cases h; exact absurd rfl nt)
  split at h <;> try (cases h; exact absurd rfl nt)
  rename_i b d c hc
  split at h <;> try (cases h; exact absurd rfl nt)
  rename_i ht
  obtain ⟨rfl,rfl,rfl,hn⟩ := ht
  refine ⟨v1,v2,bytes,data,rfl,h1,h2,hc,hn,?_⟩
  split at h <;> cases h <;> simp_all

theorem installMk {v1 v2 bytes data} {s : state κ φ}
    (h1 : v_to_mlstring v1 = some bytes) (h2 : v_to_words v2 = some data)
    (hc : s.compile (s.compile_oracle 0).1 (s.compile_oracle 0).2 =
        some (bytes,data,(misc.shift_seq 1 s.compile_oracle 0).1))
    (hn : (s.compile_oracle 0).2.1 ≠ [])
    (d : DISJOINT (FDOM s.code) (LIST_TO_SET (MAP Prod.fst (s.compile_oracle 0).2.2)))
    (a : ALL_DISTINCT (MAP Prod.fst (s.compile_oracle 0).2.2)) :
    do_install [v1,v2] s =
      (if s.clock = 0 then Rerr (Rabort Rtimeout_error) else Rval (s.compile_oracle 0).2.1,
       {s with
        code := FUPDATE_LIST s.code (s.compile_oracle 0).2.2
        compile_oracle := misc.shift_seq 1 s.compile_oracle
        ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle
        clock := s.clock - 1}) := by
  unfold do_install
  simp only [h1,h2,hc]
  rw [if_pos ⟨d,a⟩]
  simp only [ne_eq,hn,not_false_eq_true,and_self,if_true]
  split <;> rfl

theorem installStep {G l} {s s1 : Src κ φ} {t : state κ φ} {xs xs' r} (iv : Inv G l s t)
    (vx : LIST_REL (v_rel G l t.code) xs xs') (h : do_install xs s = (r,s1))
    (nt : r ≠ Rerr (Rabort Rtype_error)) :
    ∃ t1 g' l', Inv g' l' s1 t1 ∧ Ext G l t.code g' l' t1.code ∧
      ((r = Rerr (Rabort Rtimeout_error) ∧ do_install xs' t = (Rerr (Rabort Rtimeout_error),t1)) ∨
       ∃ es es', r = Rval es ∧ es ≠ [] ∧ do_install xs' t = (Rval es',t1) ∧ St es G es' g' g' l' t1.code) := by
  obtain ⟨v1,v2,bytes,data,rfl,h1,h2,hc,hn,rfl,hr⟩ := installInv h nt
  rcases xs' with _|⟨w1,_|⟨w2,_|_⟩⟩ <;> simp only [LIST_REL,and_false] at vx <;> try contradiction
  have h1' := v_to_mlstring_thm _ _ _ _ _ _ ⟨h1,vx.1⟩
  have h2' := v_to_words_thm _ _ _ _ _ _ ⟨h2,vx.2.1⟩
  rcases ho : s.compile_oracle 0 with ⟨cfg,exps,aux⟩
  rcases ho' : t.compile_oracle 0 with ⟨cfg',progs⟩
  obtain ⟨hd,ha,exp1,aux1,g2,l2,nc,tc,rfl,rfl,sg,sl,dis,locs,hcalls,srel,cinv,sm,dj⟩ :=
    code_rel_state_rel_install G l s t cfg exps aux bytes data _ cfg' progs
      ⟨iv.ci,iv.rel,by rw [ho] at hc; exact hc,ho,ho',rfl,iv.dis⟩
  have syn := (iv.ci.2.2.2.2 0).1
  rw [ho] at syn hn
  dsimp only at syn hn hd ha
  have nd := (distinct _).mp syn.2.2
  have dj' : ∀ i ∈ code_locs exps, i + 1 ∉ keys G := by
    intro i hi hk
    obtain ⟨⟨k,z⟩,hz,hk'⟩ := List.mem_map.mp hk
    obtain ⟨md,hm⟩ := iv.incl _ _ ((misc.MEM_ALOOKUP _ _ _ iv.wg.2).mp hz)
    apply disIff.mp dj (i+1) ⟨i,rfl,hi⟩
    simp only [FDOM]
    unfold FLOOKUP at hm
    dsimp only at hk'
    rw [← hk',hm]; rfl
  obtain ⟨wg2,_,_⟩ := midFacts hcalls iv.wg nd dj'
  have ex : Ext G l t.code g2 l2 (FUPDATE_LIST t.code aux1) := ⟨sg,sl,sm⟩
  have hn1 : exp1 ≠ [] := by
    rintro rfl
    have := callsLen exps G
    rw [hcalls] at this
    exact hn (List.eq_nil_of_length_eq_zero this.symm)
  have hi := installMk (s := t) h1' h2' (by rw [ho']; exact tc) (by rw [ho']; exact hn1)
    (by rw [ho']; exact hd) (by rw [ho']; exact ha)
  have hck : s.clock = t.clock := iv.rel.2.1
  have hp : t.ptr_eq_oracle = s.ptr_eq_oracle := iv.rel.2.2.2.2.2.2
  rw [ho'] at hi
  dsimp only at hi
  have hinv : Inv g2 l2 {s with
        code := FUPDATE_LIST s.code aux
        compile_oracle := misc.shift_seq 1 s.compile_oracle
        ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle
        clock := s.clock - 1} {t with
        code := FUPDATE_LIST t.code aux1
        compile_oracle := misc.shift_seq 1 t.compile_oracle
        ptr_eq_oracle := misc.shift_seq 1 t.ptr_eq_oracle
        clock := t.clock - 1} := by
    have ws := wfv_state_subg _ _ _ _ _ _ _ ⟨iv.ws,sm,sg,sl⟩
    refine ⟨cinv,⟨ws.1,ws.2.1,cinv.1⟩,wg2,dis,?_⟩
    refine ⟨srel.1,?_,srel.2.2.1,srel.2.2.2.1,srel.2.2.2.2.1,srel.2.2.2.2.2.1,?_⟩
    · dsimp only; rw [hck]
    · dsimp only; rw [hp]
  refine ⟨_,g2,l2,hinv,ex,?_⟩
  rw [ho] at hr
  dsimp only at hr
  rw [← hck] at hi
  by_cases hz : s.clock = 0
  · rw [if_pos hz] at hi hr
    exact .inl ⟨hr,by rw [hi,hck]⟩
  · rw [if_neg hz] at hi hr
    refine .inr ⟨exps,exp1,hr,hn,by rw [hi,hck],hcalls,syn.1,syn.2.1,iv.wg,nd,dj',wfg_subg_refl _ wg2,
      fun i hi hx => locs i ⟨hi,hx⟩,hinv.incl⟩

/-! ## Primitive operations -/

theorem Inv.same {G l} {s s1 : Src κ φ} {t t1 : state κ φ} (iv : Inv G l s t)
    (a : s1.code = s.code) (b : s1.compile = s.compile) (c : s1.compile_oracle = s.compile_oracle)
    (a' : t1.code = t.code) (b' : t1.compile = t.compile) (c' : t1.compile_oracle = t.compile_oracle)
    (ws : wfv_state G l t.code s1) (rel : state_rel G l s1 t1) : Inv G l s1 t1 :=
  ⟨by rw [a,b,c,a',b',c']; exact iv.ci,by rw [a']; exact ws,iv.wg,iv.dis,rel⟩

theorem appOp {G l op} {s : Src κ φ} {t : state κ φ} {xs xs'} (iv : Inv G l s t)
    (wx : EVERY (wfv G l t.code) xs) (vx : LIST_REL (v_rel G l t.code) xs xs')
    (nt : do_app op (REVERSE xs) s ≠ Rerr (Rabort Rtype_error)) :
    (∃ x y s1 t1, do_app op (REVERSE xs) s = Rval (x,s1) ∧ do_app op (REVERSE xs') t = Rval (y,t1) ∧
      t1.code = t.code ∧ Inv G l s1 t1 ∧ wfv G l t.code x ∧ v_rel G l t.code x y) ∨
    (∃ a, do_app op (REVERSE xs) s = Rerr (Rabort a) ∧ do_app op (REVERSE xs') t = Rerr (Rabort a)) := by
  have h := do_app_thm op xs s G l t xs'
  change (match do_app op (REVERSE xs) s with | _ => _) at h
  rcases e : do_app op (REVERSE xs) s with ⟨x,s1⟩|(_|a)
  · rw [e] at h
    obtain ⟨h1,h2⟩ := h
    obtain ⟨ws,wv⟩ := h1 ⟨iv.ws,wx⟩
    obtain ⟨y,t1,e',hv,hr⟩ := h2 ⟨vx,iv.rel⟩
    obtain ⟨_,_,a,b,c⟩ := do_app_const e
    obtain ⟨_,_,a',b',c'⟩ := do_app_const e'
    exact .inl ⟨x,y,s1,t1,rfl,e',a',iv.same a c b a' c' b' ws hr,wv,hv⟩
  · rw [e] at h; exact h.elim
  · rw [e] at h
    rcases h with rfl|⟨f,rfl,h⟩
    · exact absurd e nt
    · exact .inr ⟨_,rfl,h ⟨vx,iv.rel⟩⟩

/-! ## Thunks -/

theorem refCases {G l} {s : Src κ φ} {t : state κ φ} (iv : Inv G l s t) {p m x}
    (h : FLOOKUP s.refs p = some (.Thunk m x)) :
    ∃ y, FLOOKUP t.refs p = some (.Thunk m y) ∧ v_rel G l t.code x y ∧ wfv G l t.code x := by
  obtain ⟨z,hz,r⟩ := state_rel_flookup_refs _ _ _ _ _ _ ⟨iv.rel,h⟩
  cases z <;> simp only [ref_rel] at r <;> try contradiction
  obtain ⟨rfl,r⟩ := r
  refine ⟨_,hz,r,?_⟩
  unfold FLOOKUP at h
  have := iv.ws.2.1 p (by simp [FDOM,h])
  simp only [Function.comp_apply,FAPPLY,h,every_refv] at this
  exact this

theorem thunkStep {G l} {s : Src κ φ} {t : state κ φ} (iv : Inv G l s t) {xs xs' m x}
    (vx : LIST_REL (v_rel G l t.code) xs xs') (h : dest_thunk xs s.refs = IsThunk m x) :
    ∃ b p y, xs = [RefPtr b p] ∧ xs' = [RefPtr b p] ∧ dest_thunk xs' t.refs = IsThunk m y ∧
      v_rel G l t.code x y ∧ wfv G l t.code x := by
  unfold dest_thunk at h
  split at h <;> try contradiction
  rename_i b p
  rcases xs' with _|⟨w1,_|_⟩ <;> simp only [LIST_REL,and_false] at vx <;> try contradiction
  have hw : w1 = RefPtr b p := by cases vx.1; rfl
  subst hw
  split at h <;> try contradiction
  all_goals
    rename_i w hl
    split at h <;> try contradiction
    rename_i hb
    cases h
    obtain ⟨y,hy,r,wx⟩ := refCases iv hl
    exact ⟨b,p,y,rfl,rfl,by simp only [dest_thunk,hy,if_neg hb],r,wx⟩

theorem toApp {G l} {s : Src κ φ} {t : state κ φ} (h : state_rel G l s t) :
    appState (v_rel G l t.code) t.code s t :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,rfl⟩

theorem updStep {G l} {s : Src κ φ} {t : state κ φ} (iv : Inv G l s t) {xs xs' b p rs}
    (wx : EVERY (wfv G l t.code) xs) (vx : LIST_REL (v_rel G l t.code) xs xs')
    (h : update_thunk [RefPtr b p] s.refs xs = some rs) :
    ∃ rs', update_thunk [RefPtr b p] t.refs xs' = some rs' ∧
      Inv G l {s with refs := rs} {t with refs := rs'} := by
  rcases xs with _|⟨x,_|_⟩ <;> try (simp [update_thunk] at h; done)
  rcases xs' with _|⟨y,_|_⟩ <;> simp only [LIST_REL,and_false] at vx <;> try contradiction
  simp only [update_thunk] at h ⊢
  split at h <;> try contradiction
  rename_i hb
  rw [if_neg hb]
  split at h <;> try contradiction
  rename_i hd
  have hs := toApp iv.rel
  have hd' := (Aux.M9PartB.thunkIff (callSimple G l t.code) (appSimple _ _) hs vx.1).mp hd
  rw [hd']
  dsimp only
  unfold store_thunk at h ⊢
  split at h <;> try contradiction
  rename_i z hz
  cases h
  obtain ⟨y',hy,_,_⟩ := refCases iv hz
  rw [hy]
  refine ⟨_,rfl,?_⟩
  have hu := (appSimple (κ := abs_calls_state × κ) (μ := κ) (φ := φ) (v_rel G l t.code) t.code).2.2.2.2.2.2.2.2.1
    s t p ast.Evaluated x y ⟨hs,vx.1⟩
  refine iv.same rfl rfl rfl rfl rfl rfl ⟨iv.ws.1,?_,iv.ws.2.2⟩
    ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1,hu.2.2.2.2.1,hu.2.2.2.2.2.1,hu.2.2.2.2.2.2.1⟩
  intro k hk
  by_cases e : k = p
  · subst e
    simp only [Function.comp_apply,FAPPLY,FUPDATE,if_true,every_refv]
    exact wx.1
  · have h0 := iv.ws.2.1 k (by simpa [FDOM,FUPDATE,e] using hk)
    simpa [Function.comp_apply,FAPPLY,FUPDATE,e] using h0

theorem unitSt {G l} {s : Src κ φ} {t : state κ φ} (iv : Inv G l s t) :
    St [AppUnit (closLang.Var .None 0)] G [AppUnit (closLang.Var .None 0)] G G l t.code := by
  refine ⟨?_,?_,?_,iv.wg,?_,?_,wfg_subg_refl _ iv.wg,?_,iv.incl⟩
  · rw [callsOne]
    simp [AppUnit,calls_sing,calls_sing_list,IS_SOME]
  · simp [AppUnit,every_Fn_SOME]
  · simp [AppUnit,every_Fn_vs_NONE]
  all_goals simp [AppUnit,code_locs]

/-! ## Function definitions -/

theorem allIff {g l c} (xs : List v) : clos_callProof.Aux.all g l c xs ↔ EVERY (wfv g l c) xs := by
  induction xs <;> simp [clos_callProof.Aux.all,EVERY, *]

theorem everyApp {α : Type} (P : α → Prop) (xs ys : List α) : EVERY P (xs++ys) ↔ EVERY P xs ∧ EVERY P ys := by
  simp only [evMem,List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx),fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem everyGen {α : Type} (P : α → Prop) (f : Nat → α) (n : Nat) (h : ∀ i, P (f i)) : EVERY P (GENLIST f n) := by
  rw [evMem]
  intro x hx
  obtain ⟨i,_,rfl⟩ := (genMem _ _ _).mp hx
  exact h i

theorem genRel {R : v → v → Prop} (f g : Nat → v) (n : Nat) (h : ∀ i, R (f i) (g i)) :
    LIST_REL R (GENLIST f n) (GENLIST g n) := by
  have sn (z : v) (xs : List v) : SNOC z xs = xs ++ [z] := by
    induction xs <;> simp [SNOC, *]
  induction n with
  | zero => trivial
  | succ n ih => rw [GENLIST,GENLIST,sn,sn]; exact relAp ih ⟨h n,trivial⟩

theorem elOf {α : Type} [Nonempty α] {xs : List α} {x : α} (h : x ∈ xs) : ∃ i, i < xs.length ∧ x = EL i xs := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨0,by simp,rfl⟩
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i+1,by simpa using hi,e⟩

theorem fnOut (t loc w n x g0) : ∃ e m,
    calls [.Fn t (some loc) w n x] g0 = ([.Fn t (some loc) w n e],m) ∧
    blkOut [(n,x)] loc g0 = ([(n,e)],m) := by
  rw [callsOne]
  simp only [calls_sing,Option.getD_some,blkOut,List.map_cons,List.map_nil,callsOne,List.length_cons,
    List.length_nil,Nat.zero_add]
  by_cases h : clos_call.closed (.Fn t (some loc) w n (calls_sing x (insert_each loc 1 g0)).1)
  · rw [if_pos h,if_pos (show LIST_REL isClosed [(n,x)] [(calls_sing x (insert_each loc 1 g0)).1] from
      ⟨(closed_Fn _ _ _ _ _).mp h,trivial⟩)]
    refine ⟨_,_,rfl,?_⟩
    generalize calls_sing x (insert_each loc 1 g0) = z
    obtain ⟨a,d,b⟩ := z
    simp [calls_list,ZIP,code_list]
  · rw [if_neg h,if_neg (fun k : LIST_REL isClosed [(n,x)] [(calls_sing x (insert_each loc 1 g0)).1] =>
      h ((closed_Fn _ _ _ _ _).mpr k.1))]
    exact ⟨_,_,rfl,by simp [ZIP]⟩

theorem letOut (t loc w fs x g0) : ∃ gs m e g,
    calls [.Letrec t (some loc) w fs x] g0 = ([.Letrec t (some loc) w gs e],g) ∧
    blkOut fs loc g0 = (gs,m) ∧ calls [x] m = ([e],g) := by
  rw [callsOne]
  simp only [calls_sing,Option.getD_some,blkOut,callsFns,closedRel]
  split <;> exact ⟨_,_,_,_,rfl,rfl,rfl⟩

theorem St.split {ws zs xs ys g0 a m b g G l c} (st : St ws g0 zs g G l c)
    (h1 : calls xs g0 = (a,m)) (h2 : calls ys m = (b,g))
    (fn : every_Fn_SOME xs ∧ every_Fn_SOME ys) (vs : every_Fn_vs_NONE xs ∧ every_Fn_vs_NONE ys)
    (p : (code_locs ws).Perm (code_locs xs ++ code_locs ys)) :
    St xs g0 a m G l c ∧ St ys m b g G l c := by
  have mem (i) (h : i ∈ code_locs xs ∨ i ∈ code_locs ys) : i ∈ code_locs ws :=
    p.mem_iff.mpr (List.mem_append.mpr h)
  exact splitSt h1 h2 fn.1 fn.2 vs.1 vs.2 st.w (p.nodup_iff.mp st.nd) (fun i hi => st.dj i (mem i hi)) st.sb
    (fun i hi => st.rest i (mem i hi)) st.inc

theorem destSome {o f} {s : state κ φ} {xs : List v} (nt : (evaluate_app o f xs s).1 ≠ Rerr (Rabort Rtype_error))
    (ne : xs ≠ []) : ∃ x, dest_closure s.max_app o f xs = some x := by
  rw [evaluate_app_rw _ _ _ _ ne] at nt
  cases h : dest_closure s.max_app o f xs with
  | none => rw [h] at nt; exact absurd rfl nt
  | some x => exact ⟨x,rfl⟩

/-! ## The equations of `evaluate` -/

def qNil {κ φ : Type} := (evaluate_def (κ := κ) (φ := φ)).1
def qCons {κ φ : Type} := (evaluate_def (κ := κ) (φ := φ)).2.1
def qVar {κ φ : Type} := (evaluate_def (κ := κ) (φ := φ)).2.2.1
def qIf {κ φ : Type} := (evaluate_def (κ := κ) (φ := φ)).2.2.2.1
def qLet {κ φ : Type} := (evaluate_def (κ := κ) (φ := φ)).2.2.2.2.1
def qRaise {κ φ : Type} := (evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.1
def qHandle {κ φ : Type} := (evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.1
def qOp {κ φ : Type} := (evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1
def qFn {κ φ : Type} := (evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.1
def qLetrec {κ φ : Type} := (evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.1
def qApp {κ φ : Type} := (evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.2.1
def qTick {κ φ : Type} := (evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.1
def qCall {κ φ : Type} := (evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.1

def IE (xs : List exp) (s : Src κ φ) : Prop := ∀ es (w : Src κ φ), w.clock ≤ s.clock ∧
  (w.clock = s.clock → exp3_alt_size es < exp3_alt_size xs) → PE es w
def IA (xs : List exp) (s : Src κ φ) : Prop := ∀ ys (w : Src κ φ), w.clock ≤ s.clock ∧
  (w.clock = s.clock → LENGTH ys < exp3_alt_size xs) → PA ys w

set_option hygiene false in
/-- The evaluation of a subexpression `z` is no type error when the whole evaluation is none. -/
local macro "sub_nt" n:term "," z:term : tactic => `(tactic| (
  intro he
  apply $n
  generalize $z = r at he ⊢
  obtain ⟨q,w⟩ := r
  dsimp only at he
  subst he
  rfl))

/-- Side conditions on the size of expressions. -/
local macro "exp_sz" : tactic => `(tactic| (simp only [exp3_alt_size,exp_alt_size] <;> omega))

theorem ER.get {R a b F i} (h : ER R a b F) (hi : F i) (ha : i < a.length) :
    i < b.length ∧ R (EL i a) (EL i b) := by
  unfold ER at h
  split at h
  · exact ⟨by omega,relEl h i ha⟩
  · exact (h i hi).2

theorem oneEx {xs : List v} (h : 1 = LENGTH xs) : ∃ x, xs = [x] := List.length_eq_one_iff.mp h.symm

theorem consStep {x y : exp} {xs : List exp} {s : Src κ φ} (ie : IE (x::y::xs) s) : PE (x::y::xs) s := by
  intro g0 ys g G l a b t nt st iv wa er
  rcases h1 : calls_sing x g0 with ⟨x',g1⟩
  rcases h2 : calls (y::xs) g1 with ⟨zs,g2⟩
  have c1 : calls [x] g0 = ([x'],g1) := by rw [callsOne,h1]
  have eq := st.eq
  rw [calls] at eq
  simp only [h1,h2] at eq
  cases eq
  have f := st.fn
  have f' := st.vs
  rw [every_Fn_SOME] at f
  rw [every_Fn_vs_NONE] at f'
  obtain ⟨s1,s2⟩ := st.split c1 h2 f f' (List.Perm.of_eq (code_locs_cons _ _))
  rw [qCons] at nt ⊢
  have sim1 := ie [x] s ⟨Nat.le_refl _,fun _ => by exp_sz⟩ (by sub_nt nt, evaluate ([x],a,s)) s1 iv wa
    (er.mono fun i hi => fv_cons.mpr (.inl hi))
  obtain ⟨k,u,g',l',w,iv',ex,cw,⟨x1,y1,wx,rx,len,ev,et⟩|⟨x1,y1,wx,rx,ev,et⟩⟩ := simCases sim1
  · rw [ev] at nt ⊢
    dsimp only at nt ⊢
    obtain ⟨v1,rfl⟩ := oneEx len
    obtain ⟨v2,rfl⟩ := oneEx (len.trans (llen rx))
    have sim2 := ie (y::xs) w ⟨cw,fun _ => by exp_sz⟩ (by sub_nt nt, evaluate (y::xs,a,w)) (ex.st s2) iv' (ex.wfs wa)
      ((ex.er er).mono fun i hi => fv_cons.mpr (.inr hi))
    obtain ⟨k2,u2,g3,l3,w2,iv2,ex2,cw2,⟨x2,y2,wx2,rx2,len2,ev2,et2⟩|⟨x2,y2,wx2,rx2,ev2,et2⟩⟩ := simCases sim2
    · rw [ev2]
      refine Sim.val (y := v2::y2) (k+(k2+0)) ?_ iv2 (ex.trans ex2) ⟨ex2.wf wx.1,wx2⟩ ⟨ex2.v rx.1,rx2⟩
      dsimp only
      rw [evaluate_CONS,et (k2+0)]
      dsimp only
      rw [et2 0]
      rfl
    · rw [ev2]
      refine Sim.err (k+k2) ?_ iv2 (ex.trans ex2) wx2 rx2
      dsimp only
      rw [evaluate_CONS,et k2]
      dsimp only
      rw [et2]
  · rw [ev]
    refine Sim.err k ?_ iv' ex wx rx
    dsimp only
    rw [evaluate_CONS,et]

theorem varStep {tr n} {s : Src κ φ} : PE [.Var tr n] s := by
  intro g0 ys g G l a b t nt st iv wa er
  have eq := st.eq
  simp only [callsOne,calls_sing] at eq
  cases eq
  rw [qVar] at nt ⊢
  split at nt
  case isFalse => exact absurd rfl nt
  rename_i h
  rw [if_pos h]
  obtain ⟨hb,r⟩ := er.get (i := n) (by simp only [fv]) h
  refine Sim.val (y := [EL n b]) 0 ?_ iv (Ext.refl iv.wg) ⟨(evMem _ _).mp wa _ (elMem _ _ h),trivial⟩ ⟨r,trivial⟩
  dsimp only
  rw [qVar,if_pos hb]
  rfl

theorem ifStep {tr x y z} {s : Src κ φ} (ie : IE [.If tr x y z] s) : PE [.If tr x y z] s := by
  intro g0 ys g G l a b t nt st iv wa er
  rcases h1 : calls_sing x g0 with ⟨x',g1⟩
  rcases h2 : calls_sing y g1 with ⟨y',g2⟩
  rcases h3 : calls_sing z g2 with ⟨z',g3⟩
  have eq := st.eq
  simp only [callsOne,calls_sing,h1,h2,h3] at eq
  cases eq
  have c1 : calls [x] g0 = ([x'],g1) := by rw [callsOne,h1]
  have c2 : calls [y] g1 = ([y'],g2) := by rw [callsOne,h2]
  have c3 : calls [z] g2 = ([z'],g) := by rw [callsOne,h3]
  have c23 : calls [y,z] g1 = ([y',z'],g) := by rw [callList]; simp only [calls_sing_list,h2,h3]
  have f := st.fn
  have f' := st.vs
  rw [every_Fn_SOME] at f
  rw [every_Fn_vs_NONE] at f'
  obtain ⟨s1,s23⟩ := st.split c1 c23 ⟨f.1,by rw [every_Fn_SOME]; exact f.2⟩ ⟨f'.1,by rw [every_Fn_vs_NONE]; exact f'.2⟩
    (List.Perm.of_eq (by rw [code_locs.eq_def,code_locs_cons y]; exact List.append_assoc _ _ _))
  obtain ⟨s2,s3⟩ := s23.split c2 c3 f.2 f'.2 (List.Perm.of_eq (code_locs_cons _ _))
  rw [qIf] at nt ⊢
  have sim1 := ie [x] s ⟨Nat.le_refl _,fun _ => by exp_sz⟩ (by sub_nt nt, evaluate ([x],a,s)) s1 iv wa
    (er.mono fun i hi => by simp only [fv]; exact .inl hi)
  obtain ⟨k,u,g',l',w,iv',ex,cw,⟨x1,y1,wx,rx,len,ev,et⟩|⟨x1,y1,wx,rx,ev,et⟩⟩ := simCases sim1
  · rw [ev] at nt ⊢
    dsimp only at nt ⊢
    obtain ⟨v1,rfl⟩ := oneEx len
    obtain ⟨v2,rfl⟩ := oneEx (len.trans (llen rx))
    simp only [HD] at nt ⊢
    by_cases ht : Boolv True = v1
    · rw [if_pos ht] at nt ⊢
      subst ht
      have hv := (v_rel_Boolv _ _ _ _ _).mp rx.1
      have sim2 := ie [y] w ⟨cw,fun _ => by exp_sz⟩ nt (ex.st s2) iv' (ex.wfs wa)
        ((ex.er er).mono fun i hi => by simp only [fv]; exact .inr (.inl hi))
      refine Sim.step k ex sim2 fun n => ?_
      dsimp only
      rw [qIf,et n]
      dsimp only [HD]
      rw [if_pos hv.symm]
    rw [if_neg ht] at nt ⊢
    by_cases hf : Boolv False = v1
    · rw [if_pos hf] at nt ⊢
      subst hf
      have hv := (v_rel_Boolv _ _ _ _ _).mp rx.1
      have sim2 := ie [z] w ⟨cw,fun _ => by exp_sz⟩ nt (ex.st s3) iv' (ex.wfs wa)
        ((ex.er er).mono fun i hi => by simp only [fv]; exact .inr (.inr hi))
      refine Sim.step k ex sim2 fun n => ?_
      dsimp only
      rw [qIf,et n]
      dsimp only [HD]
      rw [hv,if_neg ht,if_pos rfl]
    · rw [if_neg hf] at nt
      exact absurd rfl nt
  · rw [ev]
    refine Sim.err k ?_ iv' ex wx rx
    dsimp only
    rw [qIf,et]

theorem letStep {tr xs y} {s : Src κ φ} (ie : IE [.Let tr xs y] s) : PE [.Let tr xs y] s := by
  intro g0 ys g G l a b t nt st iv wa er
  rcases h1 : calls xs g0 with ⟨es,g1⟩
  rcases h2 : calls_sing y g1 with ⟨y',g2⟩
  have eq := st.eq
  simp only [callsOne,calls_sing,← callList,h1,h2] at eq
  cases eq
  have c2 : calls [y] g1 = ([y'],g) := by rw [callsOne,h2]
  have f := st.fn
  have f' := st.vs
  rw [every_Fn_SOME] at f
  rw [every_Fn_vs_NONE] at f'
  obtain ⟨s1,s2⟩ := st.split h1 c2 ⟨f.2,f.1⟩ ⟨f'.2,f'.1⟩ (List.Perm.of_eq (by rw [code_locs.eq_def]))
  rw [qLet] at nt ⊢
  have sim1 := ie xs s ⟨Nat.le_refl _,fun _ => by exp_sz⟩ (by sub_nt nt, evaluate (xs,a,s)) s1 iv wa
    (er.mono fun i hi => by simp only [fv]; exact .inl hi)
  obtain ⟨k,u,g',l',w,iv',ex,cw,⟨x1,y1,wx,rx,len,ev,et⟩|⟨x1,y1,wx,rx,ev,et⟩⟩ := simCases sim1
  · rw [ev] at nt ⊢
    dsimp only at nt ⊢
    have hl : es.length = x1.length := by
      have := callsLen xs g0
      rw [h1] at this
      exact this.trans len
    have sim2 := ie [y] w ⟨cw,fun _ => by exp_sz⟩ nt (ex.st s2) iv' ((everyApp _ _ _).mpr ⟨wx,ex.wfs wa⟩)
      ((ex.er er).app rx fun i hi => by simp only [fv,LENGTH,hl]; exact .inr hi)
    refine Sim.step k ex sim2 fun n => ?_
    dsimp only
    rw [qLet,et n]
  · rw [ev]
    refine Sim.err k ?_ iv' ex wx rx
    dsimp only
    rw [qLet,et]

theorem raiseStep {tr x} {s : Src κ φ} (ie : IE [.Raise tr x] s) : PE [.Raise tr x] s := by
  intro g0 ys g G l a b t nt st iv wa er
  rcases h1 : calls_sing x g0 with ⟨x',g1⟩
  have eq := st.eq
  simp only [callsOne,calls_sing,h1] at eq
  cases eq
  have c1 : calls [x] g0 = ([x'],g) := by rw [callsOne,h1]
  have f := st.fn
  have f' := st.vs
  rw [every_Fn_SOME] at f
  rw [every_Fn_vs_NONE] at f'
  have hc : code_locs [.Raise tr x] = code_locs [x] := by rw [code_locs.eq_def]
  have s1 : St [x] g0 [x'] g G l t.code :=
    ⟨c1,f,f',st.w,by rw [← hc]; exact st.nd,by rw [← hc]; exact st.dj,st.sb,by rw [← hc]; exact st.rest,st.inc⟩
  rw [qRaise] at nt ⊢
  have sim1 := ie [x] s ⟨Nat.le_refl _,fun _ => by exp_sz⟩ (by sub_nt nt, evaluate ([x],a,s)) s1 iv wa
    (er.mono fun i hi => by simp only [fv]; exact hi)
  obtain ⟨k,u,g',l',w,iv',ex,cw,⟨x1,y1,wx,rx,len,ev,et⟩|⟨x1,y1,wx,rx,ev,et⟩⟩ := simCases sim1
  · rw [ev]
    obtain ⟨v1,rfl⟩ := oneEx len
    obtain ⟨v2,rfl⟩ := oneEx (len.trans (llen rx))
    refine Sim.err (y := Rraise v2) (k+0) ?_ iv' ex (show every_error_result _ (Rraise v1) from wx.1)
      (show exc_rel _ (Rraise v1) (Rraise v2) from rx.1)
    dsimp only
    rw [qRaise,et 0]
    rfl
  · rw [ev]
    refine Sim.err k ?_ iv' ex wx rx
    dsimp only
    rw [qRaise,et]

theorem handleStep {tr x y} {s : Src κ φ} (ie : IE [.Handle tr x y] s) : PE [.Handle tr x y] s := by
  intro g0 ys g G l a b t nt st iv wa er
  rcases h1 : calls_sing x g0 with ⟨x',g1⟩
  rcases h2 : calls_sing y g1 with ⟨y',g2⟩
  have eq := st.eq
  simp only [callsOne,calls_sing,h1,h2] at eq
  cases eq
  have c1 : calls [x] g0 = ([x'],g1) := by rw [callsOne,h1]
  have c2 : calls [y] g1 = ([y'],g) := by rw [callsOne,h2]
  have f := st.fn
  have f' := st.vs
  rw [every_Fn_SOME] at f
  rw [every_Fn_vs_NONE] at f'
  obtain ⟨s1,s2⟩ := st.split c1 c2 f f' (List.Perm.of_eq (by rw [code_locs.eq_def]))
  rw [qHandle] at nt ⊢
  have sim1 := ie [x] s ⟨Nat.le_refl _,fun _ => by exp_sz⟩ (by sub_nt nt, evaluate ([x],a,s)) s1 iv wa
    (er.mono fun i hi => by simp only [fv]; exact .inl hi)
  obtain ⟨k,u,g',l',w,iv',ex,cw,⟨x1,y1,wx,rx,len,ev,et⟩|⟨x1,y1,wx,rx,ev,et⟩⟩ := simCases sim1
  · rw [ev]
    refine Sim.val (k+0) ?_ iv' ex wx rx
    dsimp only
    rw [qHandle,et 0]
    rfl
  · rw [ev] at nt ⊢
    cases x1 <;> cases y1 <;> simp only [exc_rel] at rx <;> try contradiction
    · rename_i v1 v2
      dsimp only at nt ⊢
      have sim2 := ie [y] w ⟨cw,fun _ => by exp_sz⟩ nt (ex.st s2) iv' (a := v1::a) ⟨wx,ex.wfs wa⟩
        (ER.app (x := [v1]) (y := [v2]) (F' := fun i => fv i [y']) (ex.er er) ⟨rx,trivial⟩ fun i hi => by
          simp only [fv]; exact .inr hi)
      refine Sim.step k ex sim2 fun n => ?_
      dsimp only
      rw [qHandle,more et (by simp) n]
      rfl
    · subst rx
      refine Sim.err (y := Rabort _) k ?_ iv' ex trivial rfl
      dsimp only
      rw [qHandle,et]

theorem tickStep {tr x} {s : Src κ φ} (ie : IE [.Tick tr x] s) : PE [.Tick tr x] s := by
  intro g0 ys g G l a b t nt st iv wa er
  rcases h1 : calls_sing x g0 with ⟨x',g1⟩
  have eq := st.eq
  simp only [callsOne,calls_sing,h1] at eq
  cases eq
  have c1 : calls [x] g0 = ([x'],g) := by rw [callsOne,h1]
  have f := st.fn
  have f' := st.vs
  rw [every_Fn_SOME] at f
  rw [every_Fn_vs_NONE] at f'
  have hc : code_locs [.Tick tr x] = code_locs [x] := by rw [code_locs.eq_def]
  have s1 : St [x] g0 [x'] g G l t.code :=
    ⟨c1,f,f',st.w,by rw [← hc]; exact st.nd,by rw [← hc]; exact st.dj,st.sb,by rw [← hc]; exact st.rest,st.inc⟩
  have hk : s.clock = t.clock := iv.rel.2.1
  have rf := Ext.refl (l := l) (c := t.code) iv.wg
  rw [qTick] at nt ⊢
  by_cases hz : s.clock = 0
  · rw [if_pos hz]
    refine Sim.err (y := Rabort Rtimeout_error) 0 ?_ iv rf trivial rfl
    dsimp only
    rw [qTick,if_pos (show (inc t 0).clock = 0 by simp only [inc]; omega)]
    rfl
  · rw [if_neg hz] at nt ⊢
    have cl : (dec_clock 1 s).clock < s.clock := by simp only [dec_clock]; omega
    have sim1 := ie [x] (dec_clock 1 s) ⟨by omega,by omega⟩ (t := dec_clock 1 t) nt s1 (iv.dec 1) wa
      (er.mono fun i hi => by simp only [fv]; exact hi)
    refine Sim.step (u := dec_clock 1 t) 0 rf sim1 fun n => ?_
    dsimp only
    rw [qTick,if_neg (show ¬ (inc t (0+n)).clock = 0 by simp only [inc]; omega),decInc (by omega),Nat.zero_add]

theorem callStep {tr k0 d xs} {s : Src κ φ} (ie : IE [.Call tr k0 d xs] s) : PE [.Call tr k0 d xs] s := by
  intro g0 ys g G l a b t nt st iv wa er
  rcases h1 : calls xs g0 with ⟨es,g1⟩
  have eq := st.eq
  simp only [callsOne,calls_sing,← callList,h1] at eq
  cases eq
  have f := st.fn
  have f' := st.vs
  rw [every_Fn_SOME] at f
  rw [every_Fn_vs_NONE] at f'
  have hc : code_locs [.Call tr k0 d xs] = code_locs xs := by rw [code_locs.eq_def]
  have s1 : St xs g0 es g G l t.code :=
    ⟨h1,f,f',st.w,by rw [← hc]; exact st.nd,by rw [← hc]; exact st.dj,st.sb,by rw [← hc]; exact st.rest,st.inc⟩
  rw [qCall] at nt ⊢
  have sim1 := ie xs s ⟨Nat.le_refl _,fun _ => by exp_sz⟩ (by sub_nt nt, evaluate (xs,a,s)) s1 iv wa
    (er.mono fun i hi => by simp only [fv]; exact hi)
  obtain ⟨k,u,g',l',w,iv',ex,cw,⟨x1,y1,wx,rx,len,ev,et⟩|⟨x1,y1,wx,rx,ev,et⟩⟩ := simCases sim1
  · rw [ev] at nt
    have hw : w.code = FEMPTY := iv'.rel.2.2.2.2.2.1
    have hf : find_code d x1 w.code = none := by simp [find_code,hw,FLOOKUP,FEMPTY]
    dsimp only at nt
    rw [hf] at nt
    exact absurd rfl nt
  · rw [ev]
    refine Sim.err k ?_ iv' ex wx rx
    dsimp only
    rw [qCall,et]

theorem fnStep {nm p w0 n x} {s : Src κ φ} : PE [.Fn nm p w0 n x] s := by
  intro g0 ys g G l a b t nt st iv wa er
  have f := st.fn
  have f' := st.vs
  rw [every_Fn_SOME] at f
  rw [every_Fn_vs_NONE] at f'
  cases p with
  | none => exact absurd f.1 (by simp [IS_SOME])
  | some loc =>
  cases w0 with
  | some => exact absurd f'.1 (by simp [IS_NONE])
  | none =>
  obtain ⟨e,m,h1,h2⟩ := fnOut nm loc none n x g0
  have eq := st.eq
  rw [h1] at eq
  cases eq
  have hc : code_locs [.Fn nm (some loc) none n x] = code_locs [x] ++ blk loc 1 := by
    rw [code_locs.eq_def]; simp [blk,GENLIST,SNOC]
  have nd := st.nd
  have dj := st.dj
  have rest := st.rest
  rw [hc] at nd dj rest
  obtain ⟨_,_,_,rel⟩ := blkRel (G := G) (l := l) (c := t.code) h2 f.2 f'.2 st.w nd dj
  have r := rel st.sb rest st.inc
  have hm : s.max_app = t.max_app := iv.rel.2.2.1
  rw [qFn] at nt ⊢
  split at nt
  case isFalse => exact absurd rfl nt
  rename_i h
  rw [if_pos h]
  dsimp only
  have en : env_rel (v_rel G l t.code) a b 0 [(n,e)] := er.to fun i hi => by
    simp only [EXISTS,or_false] at hi
    simp only [fv]
    rw [show i + n = n + 0 + i by omega]
    exact hi
  refine Sim.val (y := [Closure (some loc) [] b n e]) 0 ?_ iv (Ext.refl iv.wg) ⟨?_,trivial⟩
    ⟨.closure r .nil (envFrom en),trivial⟩
  · dsimp only
    rw [qFn,if_pos (by rw [show (inc t 0).max_app = s.max_app from hm.symm]; exact h)]
    rfl
  · rw [wfv]
    exact ⟨trivial,(allIff _).mpr wa,_,r⟩

theorem letrecStep {nm p w0 fs x} {s : Src κ φ} (ie : IE [.Letrec nm p w0 fs x] s) : PE [.Letrec nm p w0 fs x] s := by
  intro g0 ys g G l a b t nt st iv wa er
  have f := st.fn
  have f' := st.vs
  rw [every_Fn_SOME] at f
  rw [every_Fn_vs_NONE] at f'
  cases p with
  | none => exact absurd f.1 (by simp [IS_SOME])
  | some loc =>
  cases w0 with
  | some => exact absurd f'.1 (by simp [IS_NONE])
  | none =>
  obtain ⟨gs,m,e,g1,h1,h2,h3⟩ := letOut nm loc none fs x g0
  have eq := st.eq
  rw [h1] at eq
  cases eq
  have hc : code_locs [.Letrec nm (some loc) none fs x] =
      (code_locs (fs.map Prod.snd) ++ blk loc fs.length) ++ code_locs [x] := by
    rw [code_locs.eq_def]
  have nd := st.nd
  have dj := st.dj
  have rest := st.rest
  rw [hc] at nd dj rest
  obtain ⟨n1,n2,dd⟩ := List.nodup_append.mp nd
  obtain ⟨wm,sm,dm,rel⟩ := blkRel (G := G) (l := l) (c := t.code) h2 f.2.1 f'.2.1 st.w n1
    (fun i hi => dj i (List.mem_append_left _ hi))
  have dj2 : ∀ i ∈ code_locs [x], i + 1 ∉ keys m := by
    intro i hi hk
    rcases dm i ((wfKey wm i).mp hk) with h|h
    · exact dj i (List.mem_append_right _ hi) ((wfKey st.w i).mpr h)
    · exact dd i h i hi rfl
  obtain ⟨wg1,s2,d2⟩ := midFacts h3 wm n2 dj2
  have r := rel (subg_trans _ _ _ ⟨s2,st.sb⟩) (by
    intro i hi hn
    apply rest i (List.mem_append_left _ hi)
    intro h
    rcases d2 i h with h|h
    · exact hn h
    · exact dd i hi i h rfl) (code_includes_subg _ _ _ s2 st.inc)
  have s1 : St [x] m [e] g G l t.code := ⟨h3,f.2.2,f'.2.2,wm,n2,dj2,st.sb,
    fun i hi => rest i (List.mem_append_right _ hi),st.inc⟩
  have hm : s.max_app = t.max_app := iv.rel.2.2.1
  obtain ⟨gl,ga⟩ := arity _ _ _ _ _ _ r
  rw [qLetrec] at nt ⊢
  split at nt
  case isFalse => exact absurd rfl nt
  rename_i h
  rw [if_pos h]
  dsimp only at nt ⊢
  have ht (k : Nat) : EVERY (fun p : Nat × closLang.exp => p.1 ≤ (inc t k).max_app ∧ p.1 ≠ 0) gs := by
    rw [show (inc t k).max_app = s.max_app from hm.symm]
    rw [evMem] at h ⊢
    intro z hz
    obtain ⟨i,hi,rfl⟩ := elOf hz
    rw [ga i (by omega)]
    exact h _ (elMem i fs (by omega))
  have en : env_rel (v_rel G l t.code) a b gs.length gs := er.to fun i hi => by
    obtain ⟨z,hz,hv⟩ := (existsMem _ _).mp hi
    simp only [fv]
    refine .inl ⟨z,hz,?_⟩
    rw [show i + z.1 + LENGTH gs = z.1 + gs.length + i by simp only [LENGTH]; omega]
    exact hv
  have wr : EVERY (wfv G l t.code) (GENLIST (Recclosure (some loc) [] a fs) fs.length) :=
    everyGen _ _ _ fun i => by rw [wfv]; exact ⟨trivial,(allIff _).mpr wa,_,r⟩
  have rr : LIST_REL (v_rel G l t.code) (GENLIST (Recclosure (some loc) [] a fs) fs.length)
      (GENLIST (Recclosure (some loc) [] b gs) fs.length) :=
    genRel _ _ _ fun i => .recclosure i r .nil (envFrom en)
  have sim := ie [x] s ⟨Nat.le_refl _,fun _ => by exp_sz⟩ nt s1 iv ((everyApp _ _ _).mpr ⟨wr,wa⟩)
    (er.app rr fun i hi => by
      rw [genLen] at hi
      simp only [fv,LENGTH,gl]
      exact .inr hi)
  refine Sim.step 0 (Ext.refl iv.wg) sim fun k => ?_
  dsimp only
  rw [qLetrec,if_pos (ht _),LENGTH,gl,Nat.zero_add]

theorem appShape {tr p x xs g0 es g1 f g2 ys g} (h1 : calls xs g0 = (es,g1)) (h2 : calls_sing x g1 = (f,g2))
    (eq : calls [.App tr p x xs] g0 = (ys,g)) :
    g = g2 ∧ (ys = [.App tr p f es] ∨ ∃ loc, p = some loc ∧ domain g2.1 loc ∧
      (closLang.pure x ∧ ys = [.Call tr es.length (loc+1) es] ∨
       ∃ t1 t2, ys = [.Let t1 (es++[f]) (.Call t2 es.length (loc+1) (GENLIST_Var .None 2 es.length))])) := by
  simp only [callsOne,calls_sing,← callList,h1,h2] at eq
  by_cases hc : IS_SOME p ∧ IS_SOME (sptree.lookup (p.getD 0) g2.1)
  · rw [if_pos hc] at eq
    cases p with
    | none => exact absurd hc.1 (by simp [IS_SOME])
    | some loc =>
      have hd : domain g2.1 loc := by
        rw [Aux.domain_iff]
        have := hc.2
        simp only [Option.getD_some] at this
        cases hl : sptree.lookup loc g2.1 with
        | none => rw [hl] at this; exact absurd this (by simp [IS_SOME])
        | some z => exact ⟨z,rfl⟩
      by_cases hp : closLang.pure x
      · rw [if_pos hp] at eq
        cases eq
        exact ⟨rfl,.inr ⟨loc,rfl,hd,.inl ⟨hp,rfl⟩⟩⟩
      · rw [if_neg hp] at eq
        cases eq
        exact ⟨rfl,.inr ⟨loc,rfl,hd,.inr ⟨_,_,rfl⟩⟩⟩
  · rw [if_neg hc] at eq
    cases eq
    exact ⟨rfl,.inl rfl⟩

theorem sizeLen (xs : List exp) : LENGTH xs ≤ exp3_alt_size xs := by
  induction xs <;> simp only [LENGTH,List.length_cons,List.length_nil,exp3_alt_size] at * <;> omega

theorem appEStep {tr p x xs} {s : Src κ φ} (ie : IE [.App tr p x xs] s) (ia : IA [.App tr p x xs] s) :
    PE [.App tr p x xs] s := by
  intro g0 ys g G l a b t nt st iv wa er
  rcases h1 : calls xs g0 with ⟨es,g1⟩
  rcases h2 : calls_sing x g1 with ⟨f,g2⟩
  have c2 : calls [x] g1 = ([f],g2) := by rw [callsOne,h2]
  obtain ⟨rfl,shape⟩ := appShape h1 h2 st.eq
  have fn := st.fn
  have fn' := st.vs
  rw [every_Fn_SOME] at fn
  rw [every_Fn_vs_NONE] at fn'
  obtain ⟨s1,s2⟩ := st.split h1 c2 ⟨fn.2,fn.1⟩ ⟨fn'.2,fn'.1⟩ (by
    rw [show code_locs [.App tr p x xs] = code_locs [x] ++ code_locs xs by rw [code_locs.eq_def]]
    exact List.perm_append_comm)
  rw [qApp] at nt ⊢
  by_cases hpos : LENGTH xs > 0
  case neg => rw [if_neg hpos] at nt; exact absurd rfl nt
  rw [if_pos hpos] at nt ⊢
  have hel : es.length = xs.length := by
    have := callsLen xs g0
    rwa [h1] at this
  have hpos' : LENGTH es > 0 := by simp only [LENGTH] at *; omega
  have fes : ∀ i, fv i es → fv i ys := by
    intro i hi
    rcases shape with rfl|⟨_,_,_,⟨_,rfl⟩|⟨_,_,rfl⟩⟩
    · simp only [fv]; exact .inr hi
    · simp only [fv]; exact hi
    · simp only [fv,fv_append]; exact .inl (.inl hi)
  have erA : ∀ (T w : state κ φ) q, evaluate (es,b,T) = (Rerr q,w) → evaluate (ys,b,T) = (Rerr q,w) := by
    intro T w q h
    rcases shape with rfl|⟨_,_,_,⟨_,rfl⟩|⟨_,_,rfl⟩⟩
    · rw [qApp,if_pos hpos',h]
    · rw [qCall,h]
    · rw [qLet,evaluate_APPEND,h]
  have sim1 := ie xs s ⟨Nat.le_refl _,fun _ => by exp_sz⟩ (by sub_nt nt, evaluate (xs,a,s)) s1 iv wa (er.mono fes)
  obtain ⟨k,u,g',l',w,iv',ex,cw,⟨x1,y1,wx,rx,len,ev,et⟩|⟨x1,y1,wx,rx,ev,et⟩⟩ := simCases sim1
  rotate_left
  · rw [ev]
    exact Sim.err k (erA _ _ _ et) iv' ex wx rx
  rw [ev] at nt ⊢
  dsimp only at nt ⊢
  have ntx : (evaluate ([x],a,w)).1 ≠ Rerr (Rabort Rtype_error) := by sub_nt nt, evaluate ([x],a,w)
  have hyl : y1.length = es.length := by
    have := llen rx
    simp only [LENGTH] at len
    omega
  have ne1 : x1 ≠ [] := by
    rintro rfl
    simp only [LENGTH,List.length_nil] at len hpos
    omega
  have iex : PE [x] w := @ie [x] w ⟨cw,fun _ => by exp_sz⟩
  have hsz : LENGTH x1 < exp3_alt_size [.App tr p x xs] := by
    have := sizeLen xs
    rw [← len]
    exp_sz
  rcases shape with rfl|⟨loc,rfl,dom,⟨pu,rfl⟩|⟨t1,t2,rfl⟩⟩
  · have sim2 := iex ntx (ex.st s2) iv' (ex.wfs wa)
      ((ex.er er).mono fun i hi => by simp only [fv]; exact .inl hi)
    obtain ⟨k2,u2,g3,l3,w2,iv2,ex2,cw2,⟨x2,y2,wx2,rx2,len2,ev2,et2⟩|⟨x2,y2,wx2,rx2,ev2,et2⟩⟩ := simCases sim2
    · rw [ev2] at nt ⊢
      dsimp only at nt ⊢
      obtain ⟨v1,rfl⟩ := oneEx len2
      obtain ⟨v2,rfl⟩ := oneEx (len2.trans (llen rx2))
      have sim3 := ia x1 w2 ⟨by omega,fun _ => hsz⟩ nt iv2 wx2.1 (ex2.wfs wx) rx2.1 (ex2.vs rx)
      refine Sim.step (k+k2) (ex.trans ex2) sim3 fun n => ?_
      dsimp only
      rw [Nat.add_assoc,qApp,if_pos hpos',et (k2+n)]
      dsimp only
      rw [et2 n]
      rfl
    · rw [ev2]
      refine Sim.err (k+k2) ?_ iv2 (ex.trans ex2) wx2 rx2
      dsimp only
      rw [qApp,if_pos hpos',et k2]
      dsimp only
      rw [et2]
  · -- the function expression is pure and is dropped
    obtain ⟨b5,hb,hl⟩ := env_rel_env_exists _ _ _ a [] (ex.wfs wa)
    have er5 (F) : ER (v_rel g' l' u.code) a b5 F := by
      unfold env_rel at hb
      unfold ER
      rw [if_pos hl.symm] at hb ⊢
      exact hb
    have sim2 := iex ntx (ex.st s2) iv' (ex.wfs wa) (er5 _)
    have pf := calls_pure_sing _ _ _ _ ⟨pu,c2⟩
    obtain ⟨k2,u2,g3,l3,w2,iv2,ex2,cw2,⟨x2,y2,wx2,rx2,len2,ev2,et2⟩|⟨x2,y2,wx2,rx2,ev2,et2⟩⟩ := simCases sim2
    · rw [ev2] at nt ⊢
      dsimp only at nt ⊢
      obtain ⟨v1,rfl⟩ := oneEx len2
      obtain ⟨v2,rfl⟩ := oneEx (len2.trans (llen rx2))
      have sim3 := ia x1 w2 ⟨by omega,fun _ => hsz⟩ nt iv2 wx2.1 (ex2.wfs wx) rx2.1 (ex2.vs rx)
      obtain ⟨z,hz⟩ := destSome nt ne1
      have dom2 : domain g3.1 loc := subgDom ex2.sg _ (subgDom ex.sg _ (subgDom st.sb _ dom))
      refine Sim.step (k+k2) (ex.trans ex2) sim3 fun n => ?_
      dsimp only
      have same : inc u2 n = inc u (k2+n) := (pure_correct_eq _ _ _ _ _ ⟨pf,et2 n⟩).1
      rw [Nat.add_assoc,← hyl]
      exact knownApp (t := inc u2 n) (by
          rw [show (inc u2 n).max_app = w2.max_app from iv2.rel.2.2.1.symm]; exact hz)
        rx2.1 (ex2.vs rx) ne1 iv2.wg dom2 (fun h => disIff.mp iv2.dis _ h dom2) iv2.incl
        (by rw [same]; exact et (k2+n))
    · have hh := pure_correct_eq _ _ _ _ _ ⟨pu,ev2⟩
      rw [ev2] at ntx
      cases x2 with
      | Rraise => exact hh.elim
      | Rabort q => dsimp only at hh; subst hh; exact absurd rfl ntx
  · have sim2 := iex ntx (ex.st s2) iv' (ex.wfs wa)
      ((ex.er er).mono fun i hi => by simp only [fv,fv_append]; exact .inl (.inr hi))
    obtain ⟨k2,u2,g3,l3,w2,iv2,ex2,cw2,⟨x2,y2,wx2,rx2,len2,ev2,et2⟩|⟨x2,y2,wx2,rx2,ev2,et2⟩⟩ := simCases sim2
    · rw [ev2] at nt ⊢
      dsimp only at nt ⊢
      obtain ⟨v1,rfl⟩ := oneEx len2
      obtain ⟨v2,rfl⟩ := oneEx (len2.trans (llen rx2))
      have sim3 := ia x1 w2 ⟨by omega,fun _ => hsz⟩ nt iv2 wx2.1 (ex2.wfs wx) rx2.1 (ex2.vs rx)
      obtain ⟨z,hz⟩ := destSome nt ne1
      have dom2 : domain g3.1 loc := subgDom ex2.sg _ (subgDom ex.sg _ (subgDom st.sb _ dom))
      refine Sim.step (k+k2) (ex.trans ex2) sim3 fun n => ?_
      dsimp only
      rw [Nat.add_assoc,qLet,evaluate_APPEND,et (k2+n)]
      dsimp only
      rw [et2 n]
      dsimp only
      rw [← hyl]
      refine knownApp (t := inc u2 n) (by
          rw [show (inc u2 n).max_app = w2.max_app from iv2.rel.2.2.1.symm]; exact hz)
        rx2.1 (ex2.vs rx) ne1 iv2.wg dom2 (fun h => disIff.mp iv2.dis _ h dom2) iv2.incl ?_
      rw [varsEq _ _ _ (by simp)]
      simp [TAKE,List.append_assoc]
    · rw [ev2]
      refine Sim.err (k+k2) ?_ iv2 (ex.trans ex2) wx2 rx2
      dsimp only
      rw [qLet,evaluate_APPEND,et k2]
      dsimp only
      rw [et2]

theorem erNil {R F} : ER R [] [] F := by unfold ER; rw [if_pos rfl]; trivial

theorem opStep {tr o xs} {s : Src κ φ} (ie : IE [.Op tr o xs] s) : PE [.Op tr o xs] s := by
  intro g0 ys g G l a b t nt st iv wa er
  rcases h1 : calls xs g0 with ⟨es,g1⟩
  have eq := st.eq
  simp only [callsOne,calls_sing,← callList,h1] at eq
  cases eq
  have f := st.fn
  have f' := st.vs
  rw [every_Fn_SOME] at f
  rw [every_Fn_vs_NONE] at f'
  have hc : code_locs [.Op tr o xs] = code_locs xs := by rw [code_locs.eq_def]
  have s1 : St xs g0 es g G l t.code :=
    ⟨h1,f,f',st.w,by rw [← hc]; exact st.nd,by rw [← hc]; exact st.dj,st.sb,by rw [← hc]; exact st.rest,st.inc⟩
  rw [qOp] at nt ⊢
  have sim1 := ie xs s ⟨Nat.le_refl _,fun _ => by exp_sz⟩ (by sub_nt nt, evaluate (xs,a,s)) s1 iv wa
    (er.mono fun i hi => by simp only [fv]; exact hi)
  obtain ⟨k,u,g',l',w,iv',ex,cw,⟨x1,y1,wx,rx,len,ev,et⟩|⟨x1,y1,wx,rx,ev,et⟩⟩ := simCases sim1
  case inr =>
    rw [ev]
    refine Sim.err k ?_ iv' ex wx rx
    dsimp only
    rw [qOp,et]
  rw [ev] at nt ⊢
  dsimp only at nt ⊢
  by_cases hi : o = Install
  · rw [if_pos hi] at nt ⊢
    rcases hd : do_install (REVERSE x1) w with ⟨r,w1⟩
    rw [hd] at nt
    have ntr : r ≠ Rerr (Rabort Rtype_error) := by
      rintro rfl; exact nt rfl
    obtain ⟨u1,g2,l2,iv1,ex1,⟨rfl,ht⟩|⟨fs,fs',rfl,hne,ht,s2⟩⟩ := installStep iv' (relRev rx) hd ntr
    · dsimp only
      refine Sim.err (y := Rabort Rtimeout_error) (k+0) ?_ iv1 (ex.trans ex1) trivial rfl
      dsimp only
      rw [qOp,et 0]
      dsimp only
      rw [if_pos hi,inc0,ht]
    · dsimp only at nt ⊢
      obtain ⟨c1,c2⟩ := do_install_clock hd
      have sim2 := ie fs w1 ⟨by omega,by omega⟩ (by sub_nt nt, evaluate (fs,[],w1)) s2 iv1 (a := []) trivial erNil
      obtain ⟨k2,u2,g3,l3,w2,iv2,ex2,cw2,⟨x2,y2,wx2,rx2,len2,ev2,et2⟩|⟨x2,y2,wx2,rx2,ev2,et2⟩⟩ := simCases sim2
      · rw [ev2]
        have hx2 : x2 ≠ [] := by
          rintro rfl
          exact hne (List.eq_nil_of_length_eq_zero len2)
        have hl : LAST x2 ∈ x2 := by
          clear ev2 wx2 rx2 len2
          induction x2 with
          | nil => contradiction
          | cons z zs ih =>
            cases zs with
            | nil => simp [LAST]
            | cons z' zs => exact List.mem_cons_of_mem _ (ih (by simp))
        refine Sim.val (y := [LAST y2]) (k+(k2+0)) ?_ iv2 ((ex.trans ex1).trans ex2)
          ⟨(evMem _ _).mp wx2 _ hl,trivial⟩ ⟨LIST_REL_LAST _ ⟨rx2,hx2⟩,trivial⟩
        dsimp only
        rw [qOp,et (k2+0)]
        dsimp only
        rw [if_pos hi,show do_install (REVERSE y1) (inc u (k2+0)) = (Rval fs',inc u1 (k2+0)) from
          do_install_add_to_clock ht]
        dsimp only
        rw [et2 0]
        rfl
      · rw [ev2]
        refine Sim.err (k+k2) ?_ iv2 ((ex.trans ex1).trans ex2) wx2 rx2
        dsimp only
        rw [qOp,et k2]
        dsimp only
        rw [if_pos hi,show do_install (REVERSE y1) (inc u k2) = (Rval fs',inc u1 k2) from
          do_install_add_to_clock ht]
        dsimp only
        rw [et2]
  rw [if_neg hi] at nt ⊢
  by_cases hth : o = ThunkOp ast.ForceThunk
  · rw [if_pos hth] at nt ⊢
    cases hd : dest_thunk x1 w.refs with
    | BadRef => rw [hd] at nt; exact absurd rfl nt
    | NotThunk => rw [hd] at nt; exact absurd rfl nt
    | IsThunk m v =>
      obtain ⟨bb,ptr,v',rfl,rfl,hd',rv,wv⟩ := thunkStep iv' rx hd
      rw [hd] at nt
      have hdn (n : Nat) : dest_thunk [RefPtr bb ptr] (inc u n).refs = IsThunk m v' := hd'
      cases m with
      | Evaluated =>
        dsimp only
        refine Sim.val (y := [v']) (k+0) ?_ iv' ex ⟨wv,trivial⟩ ⟨rv,trivial⟩
        dsimp only
        rw [qOp,et 0]
        dsimp only
        rw [if_neg hi,if_pos hth,hdn]
        rfl
      | NotEvaluated =>
        dsimp only at nt ⊢
        have sim2 := ie [AppUnit (closLang.Var .None 0)] w ⟨cw,fun _ => by
            have hsz := closSem.Aux.force_size
            simp only [exp3_alt_size,exp_alt_size,hth,if_true] at hsz ⊢
            omega⟩ (by sub_nt nt, evaluate ([AppUnit (closLang.Var .None 0)],[v],w))
          (unitSt iv') iv' (a := [v]) (b := [v']) ⟨wv,trivial⟩
          (by unfold ER; rw [if_pos (show [v].length = [v'].length from rfl)]; exact ⟨rv,trivial⟩)
        obtain ⟨k2,u2,g3,l3,w2,iv2,ex2,cw2,⟨x2,y2,wx2,rx2,len2,ev2,et2⟩|⟨x2,y2,wx2,rx2,ev2,et2⟩⟩ := simCases sim2
        · rw [ev2] at nt ⊢
          dsimp only at nt ⊢
          cases hu : update_thunk [RefPtr bb ptr] w2.refs x2 with
          | none => rw [hu] at nt; exact absurd rfl nt
          | some rs =>
            obtain ⟨rs',hu',iv3⟩ := updStep iv2 wx2 rx2 hu
            dsimp only
            refine Sim.val (k+(k2+0)) ?_ iv3 (show Ext G l t.code g3 l3 u2.code from ex.trans ex2) wx2 rx2
            dsimp only
            rw [qOp,et (k2+0)]
            dsimp only
            rw [if_neg hi,if_pos hth,hdn]
            dsimp only
            rw [et2 0]
            dsimp only
            rw [inc0,hu']
        · rw [ev2]
          refine Sim.err (k+k2) ?_ iv2 (ex.trans ex2) wx2 rx2
          dsimp only
          rw [qOp,et k2]
          dsimp only
          rw [if_neg hi,if_pos hth,hdn]
          dsimp only
          rw [et2]
  rw [if_neg hth] at nt ⊢
  have ntr : do_app o (REVERSE x1) w ≠ Rerr (Rabort Rtype_error) := by
    intro h; rw [h] at nt; exact nt rfl
  rcases appOp iv' wx rx ntr with ⟨x,y,w1,u1,e1,e2,hcode,iv1,wv,rv⟩|⟨q,e1,e2⟩
  · rw [e1]
    refine Sim.val (y := [y]) (k+0) ?_ iv1 (by rw [hcode]; exact ex) ⟨by rw [hcode]; exact wv,trivial⟩
      ⟨by rw [hcode]; exact rv,trivial⟩
    dsimp only
    rw [qOp,et 0]
    dsimp only
    rw [if_neg hi,if_neg hth,inc0,e2]
  · rw [e1]
    refine Sim.err (y := Rabort q) (k+0) ?_ iv' ex trivial rfl
    dsimp only
    rw [qOp,et 0]
    dsimp only
    rw [if_neg hi,if_neg hth,inc0,e2]

theorem expStep (xs : List exp) (s : Src κ φ) (ie : IE xs s) (ia : IA xs s) : PE xs s := by
  rcases xs with _|⟨e,_|⟨f,fs⟩⟩
  · intro g0 ys g G l a b t nt st iv wa er
    have eq := st.eq
    rw [calls] at eq
    cases eq
    rw [qNil]
    exact Sim.val (y := []) 0 (by rw [qNil]; rfl) iv (Ext.refl iv.wg) trivial trivial
  · cases e with
    | Var => exact varStep
    | If => exact ifStep ie
    | Let => exact letStep ie
    | Raise => exact raiseStep ie
    | Handle => exact handleStep ie
    | Tick => exact tickStep ie
    | Call => exact callStep ie
    | App => exact appEStep ie ia
    | Fn => exact fnStep
    | Letrec => exact letrecStep ie
    | Op => exact opStep ie
  · exact consStep ie

theorem mainSim : (∀ xs (s : Src κ φ), PE xs s) ∧ ∀ xs (s : Src κ φ), PA xs s :=
  evaluate_better_ind (P1 := PE) (P2 := PA) ⟨expStep,appStep⟩

theorem envER {R : v → v → Prop} {a b ys} (h : env_rel R a b 0 (ys.map fun x => (0,x))) :
    ER R a b (fun i => fv i ys) :=
  ER.of h fun i hi => by
    rw [existsMem]
    obtain ⟨x,hx,hv⟩ := (existsMem _ _).mp ((fv_exists _).mp hi)
    exact ⟨(0,x),List.mem_map.mpr ⟨x,hx,rfl⟩,by simpa using hv⟩

end Aux.M10PartC
namespace clos_callProof
open HOL closLang closSem closProps backend_common backendProps clos_call Aux.M10PartC
open db_vars (has_var)
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel exc_rel)
open ffi (Fail)
set_option maxHeartbeats 4000000
local infixl:65 " ∪ₛ " => HOL.UNION
local infixl:65 " ∖ₛ " => HOL.DIFF
local infix:50 " ⊆ₛ " => HOL.SUBSET
local infix:50 " ⊑ₘ " => HOL.SUBMAP
local infixl:70 " +ₘ " => HOL.FUPDATE_LIST
local infixl:65 " ∪ₘ " => HOL.FUNION

/- HOL4: (∀tmp xs env1 s0 g0 g env2 ^t0 ys res s l l1 g1.
    tmp = (xs,env1,s0) ∧
    evaluate (xs,env1,s0) = (res,s) ∧
    res ≠ Rerr (Rabort Rtype_error) ∧
    calls xs g0 = (ys,g) ∧
    code_inv (SOME g1) l1 s0.code s0.compile s0.compile_oracle
                          t0.code t0.compile t0.compile_oracle ∧
    every_Fn_SOME xs ∧ every_Fn_vs_NONE xs ∧
    EVERY (wfv g1 l1 t0.code) env1 ∧ wfv_state g1 l1 t0.code s0 ∧ wfg g0 ∧
    ALL_DISTINCT (code_locs xs) ∧
    DISJOINT (IMAGE SUC (set (code_locs xs))) (set (MAP FST (SND g0))) ∧
    l = set (code_locs xs) DIFF domain (FST g) ∧
    subg g g1 ∧ l ⊆ l1 ∧ DISJOINT l1 (domain (FST g1)) ∧ wfg g1 ∧
    env_rel (v_rel g1 l1 t0.code) env1 env2 0 (MAP (λx. (0,x)) ys) ∧
    state_rel g1 l1 s0 t0 ∧ code_includes (SND g) t0.code
    ⇒
    ∃ck res' t g2 l2.
      code_inv (SOME g2) l2 s.code s.compile s.compile_oracle
                            t.code t.compile t.compile_oracle ∧
      wfv_state g2 l2 t.code s ∧
      subg g1 g2 ∧ wfg g2 ∧ l1 ⊆ l2 ∧ DISJOINT l2 (domain (FST g2)) ∧
      every_result (EVERY (wfv g2 l2 t.code)) (wfv g2 l2 t.code) res ∧
      evaluate (ys,env2,t0 with clock := t0.clock + ck) = (res',t) ∧
      state_rel g2 l2 s t ∧
      result_rel (LIST_REL (v_rel g2 l2 t.code)) (v_rel g2 l2 t.code) res res') ∧
  (∀loco f args s0 loc g l ^t0 res s f' args'.
    evaluate_app loco f args s0 = (res,s) ∧
    res ≠ Rerr (Rabort Rtype_error) ∧
    code_inv (SOME g) l s0.code s0.compile s0.compile_oracle
                        t0.code t0.compile t0.compile_oracle ∧
    wfv g l t0.code f ∧ EVERY (wfv g l t0.code) args ∧
    wfv_state g l t0.code s0 ∧
    wfg g ∧ DISJOINT l (domain (FST g)) ∧
    v_rel g l t0.code f f' ∧ LIST_REL (v_rel g l t0.code) args args' ∧
    state_rel g l s0 t0 ⇒
    ∃ck res' t g2 l2.
      code_inv (SOME g2) l2 s.code s.compile s.compile_oracle
                            t.code t.compile t.compile_oracle ∧
      wfv_state g2 l2 t.code s ∧
      every_result (EVERY (wfv g2 l2 t.code)) (wfv g2 l2 t.code) res ∧
      evaluate_app loco f' args' (t0 with clock := t0.clock + ck) = (res',t) ∧
      state_rel g2 l2 s t ∧
      subg g g2 ∧ wfg g2 ∧ l ⊆ l2 ∧ DISJOINT l2 (domain (FST g2)) ∧
      result_rel (LIST_REL (v_rel g2 l2 t.code)) (v_rel g2 l2 t.code) res res') -/
theorem calls_correct {α κ φ : Type} :
    (∀ tmp xs env1 (s0 : state (abs_calls_state × κ) φ) g0 g env2 (t0 : state κ φ) ys res s l l1 g1,
      tmp = (xs,env1,s0) ∧ evaluate (xs,env1,s0) = (res,s) ∧ res ≠ Rerr (Rabort Rtype_error) ∧ calls xs g0 = (ys,g) ∧
      code_inv (some g1) l1 s0.code s0.compile s0.compile_oracle t0.code t0.compile t0.compile_oracle ∧
      every_Fn_SOME xs ∧ every_Fn_vs_NONE xs ∧ EVERY (wfv g1 l1 t0.code) env1 ∧ wfv_state g1 l1 t0.code s0 ∧ wfg g0 ∧
      ALL_DISTINCT (code_locs xs) ∧ DISJOINT (IMAGE Nat.succ (LIST_TO_SET (code_locs xs))) (LIST_TO_SET (List.map Prod.fst (Prod.snd g0))) ∧
      l = LIST_TO_SET (code_locs xs) ∖ₛ sptree.domain (Prod.fst g) ∧ subg g g1 ∧ l ⊆ₛ l1 ∧ DISJOINT l1 (sptree.domain (Prod.fst g1)) ∧ wfg g1 ∧
      env_rel (v_rel g1 l1 t0.code) env1 env2 0 (List.map (fun x => (0,x)) ys) ∧ state_rel g1 l1 s0 t0 ∧
      code_includes (Prod.snd g) t0.code →
      ∃ ck res', ∃ t : state κ φ, ∃ g2 l2,
      code_inv (some g2) l2 s.code s.compile s.compile_oracle t.code t.compile t.compile_oracle ∧
      wfv_state g2 l2 t.code s ∧ subg g1 g2 ∧ wfg g2 ∧ l1 ⊆ₛ l2 ∧ DISJOINT l2 (sptree.domain (Prod.fst g2)) ∧
      semanticPrimitivesProps.every_result (EVERY (wfv g2 l2 t.code)) (wfv g2 l2 t.code) res ∧
      evaluate (ys,env2,{ t0 with clock := t0.clock + ck }) = (res',t) ∧ state_rel g2 l2 s t ∧
      result_rel (LIST_REL (v_rel g2 l2 t.code)) (v_rel g2 l2 t.code) res res') ∧
      ∀ loco f args (s0 : state (abs_calls_state × κ) φ) (_loc : α) g l (t0 : state κ φ) res s f' args',
      evaluate_app loco f args s0 = (res,s) ∧ res ≠ Rerr (Rabort Rtype_error) ∧
      code_inv (some g) l s0.code s0.compile s0.compile_oracle t0.code t0.compile t0.compile_oracle ∧ wfv g l t0.code f ∧
      EVERY (wfv g l t0.code) args ∧ wfv_state g l t0.code s0 ∧ wfg g ∧ DISJOINT l (sptree.domain (Prod.fst g)) ∧
      v_rel g l t0.code f f' ∧ LIST_REL (v_rel g l t0.code) args args' ∧ state_rel g l s0 t0 →
      ∃ ck res', ∃ t : state κ φ, ∃ g2 l2,
      code_inv (some g2) l2 s.code s.compile s.compile_oracle t.code t.compile t.compile_oracle ∧
      wfv_state g2 l2 t.code s ∧ semanticPrimitivesProps.every_result (EVERY (wfv g2 l2 t.code)) (wfv g2 l2 t.code) res ∧
      evaluate_app loco f' args' ({ t0 with clock := t0.clock + ck }) = (res',t) ∧ state_rel g2 l2 s t ∧ subg g g2 ∧
      wfg g2 ∧ l ⊆ₛ l2 ∧ DISJOINT l2 (sptree.domain (Prod.fst g2)) ∧
      result_rel (LIST_REL (v_rel g2 l2 t.code)) (v_rel g2 l2 t.code) res res' := by
  constructor
  · rintro _ xs a s0 g0 g b t0 ys res s l l1 g1
      ⟨rfl,ev,nt,hc,ci,fn,vs,wa,ws,w0,nd,dj,rfl,sg,sl,dis,w1,er,rel,incl⟩
    have h := Aux.M10PartC.mainSim.1 xs s0 (by rw [ev]; exact nt)
      ⟨hc,fn,vs,w0,(distinct _).mp nd,Aux.M10PartC.disKeys.mp dj,sg,fun i hi hn => sl i ⟨hi,hn⟩,incl⟩
      ⟨ci,ws,w1,dis,rel⟩ wa (Aux.M10PartC.envER er)
    rw [ev] at h
    obtain ⟨k,r',u,g2,l2,e,iv,ex,wr,rr⟩ := h
    exact ⟨k,r',u,g2,l2,iv.ci,iv.ws,ex.sg,iv.wg,ex.sl,iv.dis,wr,e,iv.rel,rr⟩
  · rintro o f xs s0 _ g l t0 res s f' xs' ⟨ev,nt,ci,wf,wx,ws,w1,dis,vf,vx,rel⟩
    have h := Aux.M10PartC.mainSim.2 xs s0 (o := o) (f := f) (by rw [ev]; exact nt) ⟨ci,ws,w1,dis,rel⟩ wf wx vf vx
    rw [ev] at h
    obtain ⟨k,r',u,g2,l2,e,iv,ex,wr,rr⟩ := h
    exact ⟨k,r',u,g2,l2,iv.ci,iv.ws,wr,e,iv.rel,ex.sg,iv.wg,ex.sl,iv.dis,rr⟩

/- HOL4: ∀ls n tr i. code_locs (MAP SND (calls_list tr i n ls)) = [] -/
theorem code_locs_calls_list {α : Type} :
    ∀ (ls : List (Nat × α)) n tr i, code_locs (List.map Prod.snd (calls_list tr i n ls)) = [] := by
  intro fs n t i
  induction fs generalizing n i with
  | nil => simp [calls_list,code_locs]
  | cons p fs ih =>
    cases p
    rw [calls_list, List.map_cons, code_locs_cons]
    simp [code_locs, code_locs_GENLIST_Var, ih]

/- HOL4: ∀ls n rest x.
  MEM x (code_locs (MAP (SND o SND) (SND (code_list n ls rest)))) ⇔
  MEM x (code_locs (MAP (SND o SND) (SND rest)++MAP SND ls)) -/
theorem code_locs_code_list_MEM {α β : Type} :
    ∀ (ls : List (α × exp)) n (rest : β × List (Nat × α × exp)) x,
      MEM x (code_locs (List.map (Prod.snd ∘ Prod.snd) (Prod.snd (code_list n ls rest)))) ↔
      MEM x (code_locs (List.map (Prod.snd ∘ Prod.snd) (Prod.snd rest)++List.map Prod.snd ls)) := by
  exact fun ls n r x => (locPerm ls n r).mem_iff

/- HOL4: ∀ls n rest.
  ALL_DISTINCT (code_locs (MAP (SND o SND) (SND (code_list n ls rest)))) ⇔
  ALL_DISTINCT (code_locs (MAP (SND o SND) (SND rest)++MAP SND ls)) -/
theorem code_locs_code_list_ALL_DISTINCT {α β : Type} :
    ∀ (ls : List (α × exp)) n (rest : β × List (Nat × α × exp)),
      ALL_DISTINCT (code_locs (List.map (Prod.snd ∘ Prod.snd) (Prod.snd (code_list n ls rest)))) ↔
      ALL_DISTINCT (code_locs (List.map (Prod.snd ∘ Prod.snd) (Prod.snd rest)++List.map Prod.snd ls)) := by
  intro ls n r
  rw [distinct, distinct]
  exact (locPerm ls n r).nodup_iff

/- HOL4: ∀xs g0 ys g. calls xs g0 = (ys,g) ⇒
   ∀x.
    (MEM x (code_locs ys) ∨
    MEM x (code_locs (MAP (SND o SND) (SND g)))) ⇒
    (MEM x (code_locs xs) ∨
    MEM x (code_locs (MAP (SND o SND) (SND g0)))) -/
theorem calls_code_locs_MEM :
    ∀ xs g0 ys g,
      calls xs g0 = (ys,g) →
      ∀ x, MEM x (code_locs ys) ∨ MEM x (code_locs (List.map (Prod.snd ∘ Prod.snd) (Prod.snd g))) →
      MEM x (code_locs xs) ∨ MEM x (code_locs (List.map (Prod.snd ∘ Prod.snd) (Prod.snd g0))) := by
  intro xs g ys f e i hi
  have h := countCalls i xs g
  rw [e] at h
  dsimp only at h
  simp only [MEM,← List.count_pos_iff] at hi ⊢
  omega

/- HOL4: ∀xs g0 ys g. calls xs g0 = (ys,g) ⇒
    ALL_DISTINCT (code_locs xs ++ code_locs (MAP (SND o SND) (SND g0))) ⇒
    ALL_DISTINCT (code_locs ys ++ code_locs (MAP (SND o SND) (SND g))) -/
theorem calls_code_locs_ALL_DISTINCT :
    ∀ xs g0 ys g,
      calls xs g0 = (ys,g) →
      ALL_DISTINCT (code_locs xs ++ code_locs (List.map (Prod.snd ∘ Prod.snd) (Prod.snd g0))) →
      ALL_DISTINCT (code_locs ys ++ code_locs (List.map (Prod.snd ∘ Prod.snd) (Prod.snd g))) := by
  intro xs g ys f e
  have nd (l : List Nat) : l.Nodup ↔ ∀ i, l.count i ≤ 1 := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.nodup_cons,ih,← List.count_pos_iff]
      constructor
      · rintro ⟨hx,hl⟩ i
        by_cases e : x = i
        · subst i; simp [List.count_cons]; omega
        · simpa [List.count_cons,e,Ne.symm e] using hl i
      · intro h
        constructor
        · specialize h x; simp [List.count_cons] at h; omega
        · intro i
          specialize h i
          rw [List.count_cons] at h
          omega
  rw [distinct,distinct,nd,nd]
  intro hd i
  have h := countCalls i xs g
  rw [e] at h
  rw [List.count_append]
  exact Nat.le_trans h (by simpa only [List.count_append] using hd i)

/- HOL4: oracle_monotonic f R (A UNION B) co <=>
    oracle_monotonic f R A co /\ oracle_monotonic f R B co -/
theorem oracle_monotonic_init_UNION {α β : Type} :
    ∀ (f : α → set β) R A B co,
      oracle_monotonic f R (A ∪ₛ B) co ↔ oracle_monotonic f R A co ∧ oracle_monotonic f R B co := by
  intro f R A B co
  constructor
  · rintro ⟨h,k⟩
    exact ⟨⟨h,fun i x y a => k i x y ⟨Or.inl a.1,a.2⟩⟩,⟨h,fun i x y a => k i x y ⟨Or.inr a.1,a.2⟩⟩⟩
  · rintro ⟨⟨h,a⟩,_,b⟩
    refine ⟨h,?_⟩
    rintro i x y ⟨ha|hb,hy⟩
    · exact a i x y ⟨ha,hy⟩
    · exact b i x y ⟨hb,hy⟩

/- HOL4: semantics (ffi:'ffi ffi_state) max_app FEMPTY co cc pe x <> Fail ==>
   compile T x = (y,g0,aux) /\ every_Fn_SOME x ∧ every_Fn_vs_NONE x /\
   ALL_DISTINCT (code_locs x) /\
   FST (FST (co 0)) = g0 /\
   code_inv NONE (set (code_locs x)) FEMPTY cc co (FEMPTY |++ add_metadata empty_metadata aux) cc1 co1 ==>
   semantics (ffi:'ffi ffi_state) max_app (FEMPTY |++ add_metadata empty_metadata aux) co1 cc1 pe y =
   semantics (ffi:'ffi ffi_state) max_app FEMPTY co cc pe x -/
theorem semantics_calls {κ φ : Type} :
    ∀ (ffi : ffi.ffi_state φ) max_app (co : clos_co (abs_calls_state × κ)) cc pe x y g0 aux cc1 co1,
      semantics ffi max_app FEMPTY co cc pe x ≠ Fail →
      compile True x = (y,g0,aux) ∧ every_Fn_SOME x ∧ every_Fn_vs_NONE x ∧ ALL_DISTINCT (code_locs x) ∧ Prod.fst (Prod.fst (co 0)) = g0 ∧
      code_inv none (LIST_TO_SET (code_locs x)) FEMPTY cc co (FEMPTY +ₘ add_metadata empty_metadata aux) cc1 co1 →
      semantics ffi max_app (FEMPTY +ₘ add_metadata empty_metadata aux) co1 cc1 pe y =
      semantics ffi max_app FEMPTY co cc pe x := by
  rintro io m co cc pe xs ys d out cc' co' hn ⟨hc,fn,vs,nd,he,hc'⟩
  have hdist := compile_ALL_DISTINCT _ _ _ _ _ ⟨hc,nd⟩
  rw [clos_call.compile,if_pos trivial] at hc
  obtain ⟨h0,h1,h2,⟨d',a,wa,eq,mon,tab,_⟩,ok⟩ := hc'
  have de : d' = d := eq.symm.trans he
  rw [de] at wa mon
  let code := FUPDATE_LIST FEMPTY (add_metadata empty_metadata out)
  let loc := LIST_TO_SET (code_locs xs) ∖ₛ sptree.domain d
  have look (i) : code.look i = OPTION_MAP (fun z => (z.1,z.2,empty_metadata)) (ALOOKUP out i) := by
    have hd : ALL_DISTINCT ((add_metadata empty_metadata out).map Prod.fst) := by
      rw [MAP_FST_add_metadata]; exact hdist
    unfold code
    rw [Aux.look_FUPDATE_LIST,Aux.ALOOKUP_reverse_distinct _ _ hd,ALOOKUP_add_metadata]
    cases ALOOKUP out i <;> rfl
  have sub : subg (d,out) (d,a) := by
    refine ⟨subRefl _,?_,wa.2⟩
    intro k x hx
    have h := look k
    unfold code at h
    rw [tab,Aux.look_alist_to_fmap,ALOOKUP_add_metadata,hx] at h
    cases e : ALOOKUP a k <;> simp [e,OPTION_MAP] at h
    exact congrArg some (Prod.ext h.1 h.2)
  have inc : code_includes out code := by
    intro k x hx
    exact ⟨empty_metadata,by unfold FLOOKUP; rw [look,hx]; rfl⟩
  have inv : code_inv (some (d,a)) loc FEMPTY cc co code cc' co' := by
    refine ⟨h0,h1,h2,⟨d,a,wa,he,?_,tab,fun _ => rfl⟩,ok⟩
    refine ⟨mon.1,?_⟩
    rintro i x y ⟨hx,hy⟩
    apply mon.2 i x y
    exact ⟨hx.elim Or.inl (fun z => Or.inr z.1),hy⟩
  have dis : DISJOINT loc (sptree.domain d) := by
    funext i; simp [loc,INTER,DIFF,EMPTY]
  have wi : wfg ((LN,[]) : calls_state) := by
    refine ⟨?_,trivial⟩
    funext i; simp [LIST_TO_SET,IMAGE,Aux.domain_iff,sptree.lookup]
  refine IMP_semantics_eq (rel := fun _ _ _ _ _ _ _ _ => True) ⟨?_,hn⟩ trivial
  rintro k r s ⟨hev,hr,_⟩
  let u := initial_state io m FEMPTY co cc pe k
  let t := initial_state io m code co' cc' pe k
  have wu : wfv_state (d,a) loc code u :=
    ⟨trivial,by intro i hi; contradiction,rfl⟩
  have rel : state_rel (d,a) loc u t :=
    ⟨rfl,rfl,rfl,trivial,⟨rfl,by intro i hi; contradiction⟩,rfl,rfl⟩
  obtain ⟨ck,r',s',g',l',_,_,_,_,_,_,_,ev,st,res⟩ :=
    (calls_correct (α := Nat)).1 (xs,[],u) xs [] u (LN,[]) (d,out) [] t ys r s loc loc (d,a)
      ⟨rfl,hev,hr.resolve_left id,hc,inv,fn,vs,trivial,wu,wi,nd,
       by funext i; simp [INTER,EMPTY,LIST_TO_SET],rfl,sub,fun _ h => h,dis,wa,
       by simp [env_rel,LIST_REL],rel,inc⟩
  refine ⟨ck,r',s',ev,?_,st.1⟩
  have er (x y : semanticPrimitives.error_result v) (h : exc_rel (v_rel g' l' s'.code) x y) :
      exc_rel (fun _ _ => True) x y := by
    cases x <;> cases y <;> simp only [exc_rel] at h ⊢ <;> trivial
  cases r <;> cases r' <;> simp only [result_rel] at res ⊢ <;> first | trivial | exact er _ _ res

/- HOL4: semantics ffi max_app FEMPTY co cc pe x ≠ Fail ∧
   compile do_call x = (y,g1,aux) ∧
   (if do_call then
    syntax_ok x ∧ g1 = FST (FST (co 0)) ∧
    code_inv NONE (set (code_locs x)) FEMPTY cc co (FEMPTY |++ add_metadata empty_metadata aux) cc1 co1
    else cc = state_cc (CURRY I) cc1 ∧
         co1 = state_co (CURRY I) co) ⇒
   semantics ffi max_app (FEMPTY |++ add_metadata empty_metadata aux) co1 cc1 pe y
   =
   semantics ffi max_app FEMPTY co cc pe x -/
theorem semantics_compile {κ φ : Type} :
    ∀ (ffi : ffi.ffi_state φ) max_app (co : clos_co (abs_calls_state × κ)) cc pe x do_call y g1 aux cc1 co1,
      semantics ffi max_app FEMPTY co cc pe x ≠ Fail ∧ compile do_call x = (y,g1,aux) ∧
      (if do_call then
      syntax_ok x ∧ g1 = Prod.fst (Prod.fst (co 0)) ∧
      code_inv none (LIST_TO_SET (code_locs x)) FEMPTY cc co (FEMPTY +ₘ add_metadata empty_metadata aux) cc1 co1
      else cc = state_cc (CURRY I) cc1 ∧ co1 = state_co (CURRY I) co) →
      semantics ffi max_app (FEMPTY +ₘ add_metadata empty_metadata aux) co1 cc1 pe y =
      semantics ffi max_app FEMPTY co cc pe x := by
  rintro ffi m co cc pe x d y g aux cc1 co1 ⟨hn,h,hs⟩
  split at hs
  · rename_i hd
    rw [show d = True from propext (iff_true_intro hd)] at h
    exact semantics_calls _ _ _ _ _ _ _ _ _ _ _ hn
      ⟨h,hs.1.1,hs.1.2.1,hs.1.2.2,hs.2.1.symm,hs.2.2⟩
  · rename_i hd
    rw [clos_call.compile,if_neg hd] at h
    cases h
    obtain ⟨rfl,rfl⟩ := hs
    exact semantics_CURRY_I hn

/- HOL4: DISJOINT (FDOM code) (set (MAP FST aux)) ==>
    FUNION code (FEMPTY |++ add_metadata empty_metadata aux) =
    code |++ add_metadata empty_metadata aux -/
theorem FUNION_FEMPTY_FUPDATE_LIST {α β γ : Type} :
    ∀ (code : fmap α (β × γ × metadata)) aux,
      DISJOINT (FDOM code) (LIST_TO_SET (List.map Prod.fst aux)) →
      code ∪ₘ (FEMPTY +ₘ add_metadata empty_metadata aux) = code +ₘ add_metadata empty_metadata aux := by
  intro code aux hd
  have step (xs : List (α × β × γ × metadata)) (k : α) (a b : fmap α (β × γ × metadata))
      (h : a.look k = b.look k ∨ k ∈ xs.map Prod.fst) :
      (FUPDATE_LIST a xs).look k = (FUPDATE_LIST b xs).look k := by
    induction xs generalizing a b with
    | nil => simpa using h
    | cons p xs ih =>
      apply ih
      simp only [FUPDATE]
      simp only [List.map_cons,List.mem_cons] at h
      split <;> grind
  have miss (xs : List (α × β × γ × metadata)) (k : α) (a : fmap α (β × γ × metadata))
      (h : k ∉ xs.map Prod.fst) : (FUPDATE_LIST a xs).look k = a.look k := by
    induction xs generalizing a with
    | nil => rfl
    | cons p xs ih =>
      simp only [List.map_cons,List.mem_cons,not_or] at h
      exact (ih (FUPDATE a p) h.2).trans (if_neg h.1)
  have ext (a b : fmap α (β × γ × metadata)) (h : a.look = b.look) : a = b := by
    cases a; cases b; simp_all
  apply ext
  funext k
  simp only [FUNION]
  cases e : code.look k with
  | none => exact step _ _ _ _ (Or.inl e.symm)
  | some x =>
    rw [miss _ _ code, e]
    rw [MAP_FST_add_metadata]
    intro hk
    have he := congrFun hd k
    have hx : INTER (FDOM code) (LIST_TO_SET (aux.map Prod.fst)) k := ⟨by simp [FDOM,e],hk⟩
    rw [he] at hx
    exact hx

/- HOL4: ∀n i t. every_Fn_SOME (GENLIST_Var t i n) ∧
       every_Fn_vs_NONE (GENLIST_Var t i n) -/
theorem every_Fn_GENLIST_Var :
    ∀ n i t, every_Fn_SOME (GENLIST_Var t i n) ∧ every_Fn_vs_NONE (GENLIST_Var t i n) := by
  intro n i t
  rw [every_Fn_SOME_EVERY, every_Fn_vs_NONE_EVERY, evMem, evMem]
  constructor <;> intro x hx <;> obtain ⟨j,rfl⟩ := genVarMem hx <;>
    simp [every_Fn_SOME, every_Fn_vs_NONE]

/- HOL4: ∀ls n i t. every_Fn_SOME (MAP SND (calls_list t i n ls)) ∧
         every_Fn_vs_NONE (MAP SND (calls_list t i n ls)) -/
theorem every_Fn_calls_list {α : Type} :
    ∀ (ls : List (Nat × α)) n i t, every_Fn_SOME (List.map Prod.snd (calls_list t i n ls)) ∧ every_Fn_vs_NONE (List.map Prod.snd (calls_list t i n ls)) := by
  intro fs n i t
  induction fs generalizing n i with
  | nil => simp [calls_list, every_Fn_SOME, every_Fn_vs_NONE]
  | cons p fs ih =>
    obtain ⟨a,b⟩ := p
    rw [calls_list, List.map_cons, every_Fn_SOME_EVERY, every_Fn_vs_NONE_EVERY, EVERY, EVERY,
        ← every_Fn_SOME_EVERY, ← every_Fn_vs_NONE_EVERY]
    obtain ⟨h,k⟩ := ih (n+2) (i+1)
    exact ⟨⟨by simpa [every_Fn_SOME] using (every_Fn_GENLIST_Var a 1 t).1,h⟩,
      ⟨by simpa [every_Fn_vs_NONE] using (every_Fn_GENLIST_Var a 1 t).2,k⟩⟩

/- HOL4: ∀ls n rest.
  (every_Fn_SOME (MAP (SND o SND) (SND (code_list n ls rest))) ⇔
  every_Fn_SOME (MAP SND ls) ∧
  every_Fn_SOME (MAP (SND o SND) (SND rest))) ∧
  (every_Fn_vs_NONE (MAP (SND o SND) (SND (code_list n ls rest))) ⇔
  every_Fn_vs_NONE (MAP SND ls) ∧
  every_Fn_vs_NONE (MAP (SND o SND) (SND rest))) -/
theorem every_Fn_code_list {α β : Type} :
    ∀ (ls : List (α × exp)) n (rest : β × List (Nat × α × exp)),
      (every_Fn_SOME (List.map (Prod.snd ∘ Prod.snd) (Prod.snd (code_list n ls rest))) ↔
      every_Fn_SOME (List.map Prod.snd ls) ∧ every_Fn_SOME (List.map (Prod.snd ∘ Prod.snd) (Prod.snd rest))) ∧
      (every_Fn_vs_NONE (List.map (Prod.snd ∘ Prod.snd) (Prod.snd (code_list n ls rest))) ↔
      every_Fn_vs_NONE (List.map Prod.snd ls) ∧ every_Fn_vs_NONE (List.map (Prod.snd ∘ Prod.snd) (Prod.snd rest))) := by
  intro fs n r
  have cs (x : exp) (xs : List exp) :
      every_Fn_SOME (x::xs) ↔ every_Fn_SOME [x] ∧ every_Fn_SOME xs := by
    cases xs <;> simp [every_Fn_SOME]
  have cn (x : exp) (xs : List exp) :
      every_Fn_vs_NONE (x::xs) ↔ every_Fn_vs_NONE [x] ∧ every_Fn_vs_NONE xs := by
    cases xs <;> simp [every_Fn_vs_NONE]
  induction fs generalizing n r with
  | nil => simp [code_list, every_Fn_SOME, every_Fn_vs_NONE]
  | cons p fs ih =>
    obtain ⟨k,x⟩ := p
    obtain ⟨a,b⟩ := r
    rw [code_list]
    specialize ih (n+2) (a, (n+1,k,x)::b)
    simp only [List.map_cons, Function.comp_apply] at ih ⊢
    rw [ih.1, ih.2, cs, cs x (List.map Prod.snd fs), cn, cn x (List.map Prod.snd fs)]
    grind

/- HOL4: ∀xs g0 ys g. calls xs g0 = (ys,g) ⇒
    every_Fn_SOME xs ∧ every_Fn_SOME (MAP (SND o SND) (SND g0)) ⇒
    every_Fn_SOME ys ∧ every_Fn_SOME (MAP (SND o SND) (SND g)) -/
theorem calls_preserves_every_Fn_SOME :
    ∀ xs g0 ys g,
      calls xs g0 = (ys,g) →
      every_Fn_SOME xs ∧ every_Fn_SOME (List.map (Prod.snd ∘ Prod.snd) (Prod.snd g0)) →
      every_Fn_SOME ys ∧ every_Fn_SOME (List.map (Prod.snd ∘ Prod.snd) (Prod.snd g)) := by
  intro xs g ys f h
  refine syntaxCalls every_Fn_SOME (fun _ => True) (fun p _ => IS_SOME p) (fun _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ xs g ys f h
  case refine_2 => intro x xs; cases xs <;> simp [every_Fn_SOME]
  all_goals intros
  all_goals simp [every_Fn_SOME,and_comm]

/- HOL4: ∀xs g0 ys g. calls xs g0 = (ys,g) ⇒
    every_Fn_vs_NONE xs ∧ every_Fn_vs_NONE (MAP (SND o SND) (SND g0)) ⇒
    every_Fn_vs_NONE ys ∧ every_Fn_vs_NONE (MAP (SND o SND) (SND g)) -/
theorem calls_preserves_every_Fn_vs_NONE :
    ∀ xs g0 ys g,
      calls xs g0 = (ys,g) →
      every_Fn_vs_NONE xs ∧ every_Fn_vs_NONE (List.map (Prod.snd ∘ Prod.snd) (Prod.snd g0)) →
      every_Fn_vs_NONE ys ∧ every_Fn_vs_NONE (List.map (Prod.snd ∘ Prod.snd) (Prod.snd g)) := by
  intro xs g ys f h
  refine syntaxCalls every_Fn_vs_NONE (fun _ => True) (fun _ w => IS_NONE w) (fun _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ xs g ys f h
  case refine_2 => intro x xs; cases xs <;> simp [every_Fn_vs_NONE]
  all_goals intros
  all_goals simp [every_Fn_vs_NONE,and_comm]

/- HOL4: !k1 loc g.
      state_syntax f (insert_each loc k1 g) = state_syntax f g -/
theorem state_syntax_insert_each :
    ∀ f,
      ∀ k1 loc g, state_syntax f (insert_each loc k1 g) ↔ state_syntax f g := by
  intros; simp [state_syntax, SND_insert_each]

/- HOL4: !n xs g.
      state_syntax f (code_list n xs g) <=>
      state_syntax f g /\ EVERY f (MAP SND xs) -/
theorem state_syntax_code_list :
    ∀ f,
      ∀ n xs g, state_syntax f (code_list n xs g) ↔ state_syntax f g ∧ EVERY f (List.map Prod.snd xs) := by
  intro f n xs g
  induction xs generalizing n g with
  | nil => simp [code_list,EVERY]
  | cons x xs ih =>
    cases x; cases g
    rw [code_list, ih]
    simp [state_syntax, EVERY, and_assoc, and_left_comm, and_comm]

/- HOL4: !n l w. EVERY (obeys_max_app k) (GENLIST_Var n l w) -/
theorem obeys_max_app_GENLIST_Var :
    ∀ k,
      ∀ n l w, EVERY (obeys_max_app k) (GENLIST_Var n l w) := by
  intro k t i n
  rw [evMem]
  intro x hx
  obtain ⟨j,rfl⟩ := genVarMem hx
  simp [obeys_max_app]

/- HOL4: !t k1 loc fns. EVERY (obeys_max_app k) (MAP SND (calls_list t k1 loc fns)) -/
theorem obeys_max_app_calls_list {α : Type} :
    ∀ k,
      ∀ t k1 loc (fns : List (Nat × α)), EVERY (obeys_max_app k) (List.map Prod.snd (calls_list t k1 loc fns)) := by
  intro k t i p fs
  induction fs generalizing i p with
  | nil => trivial
  | cons a fs ih =>
    cases a
    simp [calls_list, EVERY, ih, obeys_max_app]
    exact (evMem _ _).mp (obeys_max_app_GENLIST_Var _ _ _ _)

/- HOL4: !xs g ys g1.
      calls xs g = (ys,g1) /\ state_syntax (obeys_max_app k) g /\
      EVERY (obeys_max_app k) xs ==>
      EVERY (obeys_max_app k) ys /\ state_syntax (obeys_max_app k) g1 -/
theorem calls_obeys_max_app :
    ∀ k,
      ∀ xs g ys g1,
      calls xs g = (ys,g1) ∧ state_syntax (obeys_max_app k) g ∧ EVERY (obeys_max_app k) xs →
      EVERY (obeys_max_app k) ys ∧ state_syntax (obeys_max_app k) g1 := by
  rintro k xs g ys f ⟨h,hs,hx⟩
  have sy (s : calls_state) : state_syntax (obeys_max_app k) s ↔
      EVERY (obeys_max_app k) (s.2.map (Prod.snd ∘ Prod.snd)) := by
    simp [state_syntax,evMem] <;> grind
  rw [sy] at hs ⊢
  refine syntaxCalls (EVERY (obeys_max_app k)) (fun _ => True) (fun _ _ => True) (fun n => n ≤ k)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ xs g ys f h ⟨hx,hs⟩
  all_goals intros
  all_goals try (rw [EVERY,EVERY _ [_]]; simp [EVERY]; done)
  all_goals simp [evMem,obeys_max_app,LENGTH] <;> grind

/- HOL4: !n l w. EVERY no_Labels (GENLIST_Var n l w) -/
theorem no_Labels_GENLIST_Var :
    ∀ n l w, EVERY no_Labels (GENLIST_Var n l w) := by
  intro t i n
  rw [evMem]
  intro x hx
  obtain ⟨j,rfl⟩ := genVarMem hx
  simp [no_Labels]

/- HOL4: !t k1 loc fns. EVERY no_Labels (MAP SND (calls_list t k1 loc fns)) -/
theorem no_Labels_calls_list {α : Type} :
    ∀ t k1 loc (fns : List (Nat × α)), EVERY no_Labels (List.map Prod.snd (calls_list t k1 loc fns)) := by
  intro t i p fs
  induction fs generalizing i p with
  | nil => trivial
  | cons a fs ih =>
    cases a
    simp [calls_list, EVERY, ih, no_Labels]
    exact (evMem _ _).mp (no_Labels_GENLIST_Var _ _ _)

/- HOL4: !xs g ys g1.
      calls xs g = (ys,g1) /\ state_syntax no_Labels g /\
      EVERY no_Labels xs ==>
      EVERY no_Labels ys /\ state_syntax no_Labels g1 -/
theorem calls_no_Labels :
    ∀ xs g ys g1,
      calls xs g = (ys,g1) ∧ state_syntax no_Labels g ∧ EVERY no_Labels xs →
      EVERY no_Labels ys ∧ state_syntax no_Labels g1 := by
  rintro xs g ys f ⟨h,hs,hx⟩
  have sy (s : calls_state) : state_syntax (no_Labels) s ↔
      EVERY (no_Labels) (s.2.map (Prod.snd ∘ Prod.snd)) := by
    simp [state_syntax,evMem] <;> grind
  rw [sy] at hs ⊢
  refine syntaxCalls (EVERY (no_Labels)) (fun o => ∀ n, o ≠ closLang.Label n) (fun _ _ => True) (fun _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ xs g ys f h ⟨hx,hs⟩
  all_goals intros
  all_goals try (rw [EVERY,EVERY _ [_]]; simp [EVERY]; done)
  all_goals simp [evMem,no_Labels,LENGTH] <;> grind

end clos_callProof
