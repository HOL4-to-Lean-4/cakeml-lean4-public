import CakeML.Compiler.Backend.BvlInline
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.Proofs.BvlHandleProof
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Aux.M11PartG.InlineSim
open Classical
noncomputable section
namespace bvl_inlineProof
open HOL bvl bvlSem bvl_inline backend_common misc

/- HOL4: state_rel s t ⇔ t = s with <| code := map (I ## (λx. HD (remove_ticks [x])) ## I) s.code; compile := t.compile; compile_oracle := (I ## MAP (I ## I ## (λx. HD (remove_ticks [x])) ## I)) o s.compile_oracle |> ∧ s.compile = (λcfg prog. t.compile cfg (MAP (I ## I ## (λx. HD (remove_ticks [x])) ## I) prog)) -/
/- HOL4: state_rel s t ⇔
    t = s with <| code := map (I ## (λx. HD (remove_ticks [x])) ## I) s.code
                ; compile := t.compile
                ; compile_oracle := (I ## MAP (I ## I ## (λx. HD (remove_ticks [x])) ## I)) o s.compile_oracle |> ∧
    s.compile = λcfg prog. t.compile cfg (MAP (I ## I ## (λx. HD (remove_ticks [x])) ## I) prog) -/
def state_rel {κ φ : Type} (s t : bvlSem.state κ φ) : Prop :=
  t = { s with
    code := sptree.map (fun (a, e, md) => (a, (remove_ticks [e]).headD (.Var 0), md)) s.code
    compile := t.compile
    compile_oracle := fun n => let (cfg, ps) := s.compile_oracle n
      (cfg, ps.map (fun (a, ar, e, md) => (a, ar, (remove_ticks [e]).headD (.Var 0), md))) } ∧
  s.compile = (fun cfg prog => t.compile cfg
    (prog.map (fun (a, ar, e, md) => (a, ar, (remove_ticks [e]).headD (.Var 0), md))))
/- HOL4: remove_ticks_cc cc =
    (λcfg prog'. cc cfg (MAP (I ## I ## (λx. HD (remove_ticks [x])) ## I) prog')) -/
def remove_ticks_cc {α β γ δ ε : Type} (cc : α → List (β × γ × bvl.exp × δ) → ε) : α → List (β × γ × bvl.exp × δ) → ε :=
  fun cfg prog => cc cfg (prog.map (fun (n,a,e,m) => (n,a,(remove_ticks [e]).headD (.Var 0),m)))
/- HOL4: remove_ticks_co = I ## MAP (I ## I ## (λx. HD (remove_ticks [x])) ## I) -/
def remove_ticks_co {α β γ δ : Type} (x : α × List (β × γ × bvl.exp × δ)) :
    α × List (β × γ × bvl.exp × δ) :=
  let (cfg,ps) := x
  (cfg, ps.map (fun (n,a,e,m) => (n,a,(remove_ticks [e]).headD (.Var 0),m)))
/- HOL4: md_off (code:(num # bvl$exp # metadata) num_map) = map (I ## FST) code -/
def md_off (code : HOL.num_map (Nat × bvl.exp × metadata)) : HOL.num_map (Nat × bvl.exp) := sptree.map (fun (n,e,m) => (n,e)) code
inductive exp_rel (cs : HOL.num_map (Nat × bvl.exp × metadata)) : List bvl.exp → List bvl.exp → Prop
  | nil : exp_rel cs [] []
  | var (v : Nat) : exp_rel cs [.Var v] [.Var v]
  | cons {x x1 y y1 : bvl.exp} {xs ys : List bvl.exp} : exp_rel cs [x] [y] → exp_rel cs (x1::xs) (y1::ys) → exp_rel cs (x::x1::xs) (y::y1::ys)
  | if_ {a b c a' b' c' : bvl.exp} : exp_rel cs [a] [a'] → exp_rel cs [b] [b'] → exp_rel cs [c] [c'] → exp_rel cs [.If a b c] [.If a' b' c']
  | let_ {xs ys : List bvl.exp} {x y : bvl.exp} : exp_rel cs xs ys → exp_rel cs [x] [y] → exp_rel cs [.Let xs x] [.Let ys y]
  | handle {a b a' b' : bvl.exp} : exp_rel cs [a] [a'] → exp_rel cs [b] [b'] → exp_rel cs [.Handle a b] [.Handle a' b']
  | raise_ {x y : bvl.exp} : exp_rel cs [x] [y] → exp_rel cs [.Raise x] [.Raise y]
  | tick {x y : bvl.exp} : exp_rel cs [x] [y] → exp_rel cs [.Tick x] [.Tick y]
  | op_ {op : closLang.op} {xs ys : List bvl.exp} : exp_rel cs xs ys → exp_rel cs [.Op op xs] [.Op op ys]
  | force {loc v : Nat} : exp_rel cs [.Force loc v] [.Force loc v]
  | call_ {ticks : Nat} {dest : Option Nat} {xs ys : List bvl.exp} : exp_rel cs xs ys → exp_rel cs [.Call ticks dest xs] [.Call ticks dest ys]
  | inline_call {ticks n arity : Nat} {xs ys : List bvl.exp} {x y : bvl.exp} {md : metadata} :
      exp_rel cs xs ys → sptree.lookup n cs = some (arity, x, md) → exp_rel cs [x] [y] →
      exp_rel cs [.Call ticks (some n) xs] [.Let ys (bvl.mk_tick (ticks+1) y)]
/- HOL4: in_cc limit cc =
    λ(cs,cfg) prog. let (cs1,prog1) = tick_compile_prog limit cs prog in
      case cc cfg prog1 of NONE => NONE
      | SOME (code,data,cfg1) => SOME (code,data,cs1,cfg1) -/
def in_cc {α β γ δ ε : Type} (limit : Nat)
    (cc : α → List (Nat × Nat × bvl.exp × δ) → Option (β × γ × ε)) :=
  fun (csa : HOL.num_map (Nat × bvl.exp) × α) prog => let (cs,cfg) := csa; match cc cfg (bvl_inline.tick_compile_prog limit cs prog).2 with | none => none | some (code,data,cfg1) => some (code,data,(bvl_inline.tick_compile_prog limit cs prog).1,cfg1)
/- HOL4: in_state_rel limit s t preserves globals, refs, clock, ffi and ptr_eq_oracle, relates compile_oracle through tick_compile_prog, requires subspt (FST (FST (s.compile_oracle 0))) (md_off t.code), s.compile = in_cc limit t.compile, equal code domains, and exp_rel between every matching source and target code entry. -/
/- HOL4: in_state_rel limit s t ⇔
    t.globals = s.globals ∧ t.refs = s.refs ∧ t.clock = s.clock ∧ t.ffi = s.ffi ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle ∧
    t.compile_oracle = λn. let ((cs,cfg),progs) = s.compile_oracle n in
      let (cs1,progs) = tick_compile_prog limit cs progs in (cfg,progs) ∧
    subspt (FST (FST (s.compile_oracle 0n))) (md_off t.code) ∧ s.compile = in_cc limit t.compile ∧
    domain t.code = domain s.code ∧
    ∀k arity exp md. lookup k s.code = SOME (arity,exp,md) ⇒
      ∃exp2. lookup k t.code = SOME (arity,exp2,md) ∧ exp_rel s.code [exp] [exp2] -/
def in_state_rel {α φ : Type} (limit : Nat) (s : bvlSem.state (HOL.num_map (Nat × bvl.exp) × α) φ)
    (t : bvlSem.state α φ) : Prop :=
  t.globals = s.globals ∧ t.refs = s.refs ∧ t.clock = s.clock ∧ t.ffi = s.ffi ∧
  t.ptr_eq_oracle = s.ptr_eq_oracle ∧
  t.compile_oracle = (fun n => let ((cs,cfg), ps) := s.compile_oracle n
    let (_, ps1) := bvl_inline.tick_compile_prog limit cs ps
    (cfg, ps1)) ∧
  sptree.subspt ((s.compile_oracle 0).1.1) (md_off t.code) ∧
  s.compile = in_cc limit t.compile ∧
  sptree.domain t.code = sptree.domain s.code ∧
  (∀ k arity e md, sptree.lookup k s.code = some (arity,e,md) →
    ∃ e2, sptree.lookup k t.code = some (arity,e2,md) ∧ exp_rel s.code [e] [e2])
/- HOL4: in_co limit co = λn.
      let ((cs,cfg),progs) = co n; (cs1,progs) = tick_compile_prog limit cs progs
      in (cfg,progs) -/
def in_co {α β γ : Type} (limit : Nat)
    (co : α → (HOL.num_map (Nat × bvl.exp) × β) × List (Nat × Nat × bvl.exp × γ)) :
    α → β × List (Nat × Nat × bvl.exp × γ) :=
  fun n => let ((cs,cfg),ps) := co n
    let (_,ps1) := bvl_inline.tick_compile_prog limit cs ps
    (cfg,ps1)
/- HOL4: let_opt split_seq cut_size (arity, prog, md) =
    (arity, compile_any split_seq cut_size arity (let_op_sing prog), md) -/
def let_opt {α : Type} (split_seq : Prop) (cut_size : Nat) (p : Nat × bvl.exp × α) :=
  let (arity,prog,md) := p; (arity,bvl_handle.compile_any split_seq cut_size arity (bvl_inline.let_op_sing prog),md)
/- HOL4: let_state_rel split_seq cut_size s t ⇔ t = s with <| code := map (let_opt split_seq cut_size) s.code; compile := t.compile; compile_oracle := (I ## MAP (I ## let_opt split_seq cut_size)) o s.compile_oracle |> ∧ s.compile = (λcfg prog. t.compile cfg (MAP (I ## let_opt split_seq cut_size) prog)) -/
/- HOL4: let_state_rel split_seq cut_size s t ⇔
    t = s with <| code := map (let_opt split_seq cut_size) s.code; compile := t.compile
      ; compile_oracle := (I ## MAP (I ## let_opt split_seq cut_size)) o s.compile_oracle |>
    ∧ s.compile = λcfg prog. t.compile cfg (MAP (I ## let_opt split_seq cut_size) prog) -/
def let_state_rel {κ φ : Type} (split_seq : Prop) (cut_size : Nat) (s t : bvlSem.state κ φ) : Prop :=
  t = { s with
    code := sptree.map (fun (ar, e, md) => let (ar2,e2,md2) := let_opt split_seq cut_size (ar,e,md); (ar2,e2,md2)) s.code
    compile := t.compile
    compile_oracle := fun n => let (cfg, ps) := s.compile_oracle n
      (cfg, ps.map (fun (name,ar,e,md) => let (ar2,e2,md2) := let_opt split_seq cut_size (ar,e,md); (name,ar2,e2,md2))) } ∧
  s.compile = (fun cfg prog => t.compile cfg
    (prog.map (fun (p : Nat × Nat × bvl.exp × metadata) =>
      let (name, ar, e, md) := p
      let (ar2, e2, md2) := let_opt split_seq cut_size (ar, e, md)
      (name, ar2, e2, md2))))
/- HOL4: let_opt_remove b l (arity,prog,md) =
    let_opt b l (arity,HD (remove_ticks [prog]),md) -/
def let_opt_remove {α : Type} (b : Prop) (l : Nat) (p : Nat × bvl.exp × α) :=
  let (arity,prog,md) := p; let_opt b l (arity,(bvl_inline.remove_ticks [prog]).headD (.Var 0),md)
/- HOL4: let_op_cc q4 l4 cc = (λcfg prog. cc cfg (MAP (I ## let_opt q4 l4) prog)) -/
def let_op_cc {α β γ δ : Type} (q : Prop) (l : Nat) (cc : α → List (β × Nat × bvl.exp × γ) → δ) :=
  fun (cfg : α) (prog : List (β × Nat × bvl.exp × γ)) => cc cfg (prog.map (fun (n,a,e,m) => let (a2,e2,m2):=let_opt q l (a,e,m); (n,a2,e2,m2)))
/- HOL4: bvl_inline_cc limit q4 l4 cc = in_cc limit (remove_ticks_cc (let_op_cc q4 l4 cc)) -/
def bvl_inline_cc {α β γ δ ε : Type} (limit : Nat) (q : Prop) (l : Nat)
    (cc : α → List (Nat × Nat × bvl.exp × δ) → Option (β × γ × ε)) :=
  in_cc limit (remove_ticks_cc (let_op_cc (β := Nat) q l cc))
/- HOL4: bvl_inline_co limit q4 l4 co = λx. (I ## MAP (I ## let_opt q4 l4)) (remove_ticks_co (in_co limit co x)) -/
/- HOL4: bvl_inline_co limit q4 l4 co =
   λx. (I ## MAP (I ## let_opt q4 l4)) (remove_ticks_co (in_co limit co x)) -/
def bvl_inline_co {α β γ : Type} (limit : Nat) (q : Prop) (l : Nat)
    (co : α → (HOL.num_map (Nat × bvl.exp) × β) × List (Nat × Nat × bvl.exp × γ)) :
    α → β × List (Nat × Nat × bvl.exp × γ) :=
  fun x => let (cfg, ps) := remove_ticks_co ((in_co limit co) x)
    (cfg, ps.map (fun (n, ar, e, md) => let (ar2,e2,md2) := let_opt q l (ar,e,md); (n,ar2,e2,md2)))

end bvl_inlineProof
namespace Aux.M11PartG
open HOL bvl bvlSem bvl_inline backend_common misc bvl_inlineProof bvlProps

/-! ### state relations as `MapRel` -/

theorem mapRel_eta {κ φ : Type} {g} {s t : bvlSem.state κ φ} (h : MapRel g s t) :
    t = { s with
      code := sptree.map g s.code
      compile := t.compile
      compile_oracle := fun n => ((s.compile_oracle n).1,
        (s.compile_oracle n).2.map (HOL.PAIR_MAP id g)) } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := h
  cases t
  simp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h6 h7
  rfl

theorem state_rel_iff {κ φ : Type} (s t : bvlSem.state κ φ) :
    state_rel s t ↔ MapRel gTicks s t := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h2⟩
    · have := congrArg state.globals h1; exact this
    · have := congrArg state.refs h1; exact this
    · have := congrArg state.clock h1; exact this
    · have := congrArg state.ffi h1; exact this
    · have := congrArg state.ptr_eq_oracle h1; exact this
    · have := congrArg state.code h1; exact this
    · have := congrArg state.compile_oracle h1; exact this
  · intro h
    exact ⟨mapRel_eta h, h.2.2.2.2.2.2.2⟩

theorem let_state_rel_iff {κ φ : Type} (q : Prop) (l : Nat) (s t : bvlSem.state κ φ) :
    let_state_rel q l s t ↔ MapRel (gLet q l) s t := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h2⟩
    · have := congrArg state.globals h1; exact this
    · have := congrArg state.refs h1; exact this
    · have := congrArg state.clock h1; exact this
    · have := congrArg state.ffi h1; exact this
    · have := congrArg state.ptr_eq_oracle h1; exact this
    · have := congrArg state.code h1; exact this
    · have := congrArg state.compile_oracle h1; exact this
  · intro h
    exact ⟨mapRel_eta h, h.2.2.2.2.2.2.2⟩

/-! ### exp_rel -/

mutual
  theorem exp_rel_one (cs : bvlSem.Code) (e : bvl.exp) : exp_rel cs [e] [e] :=
    match e with
    | .Var v => .var v
    | .If a b c => .if_ (exp_rel_one cs a) (exp_rel_one cs b) (exp_rel_one cs c)
    | .Let xs e => .let_ (exp_rel_all cs xs) (exp_rel_one cs e)
    | .Handle a b => .handle (exp_rel_one cs a) (exp_rel_one cs b)
    | .Raise e => .raise_ (exp_rel_one cs e)
    | .Tick e => .tick (exp_rel_one cs e)
    | .Op op xs => .op_ (exp_rel_all cs xs)
    | .Force loc v => .force
    | .Call ticks dest xs => .call_ (exp_rel_all cs xs)
  theorem exp_rel_all (cs : bvlSem.Code) (xs : List bvl.exp) : exp_rel cs xs xs :=
    match xs with
    | [] => .nil
    | [x] => exp_rel_one cs x
    | x :: y :: ys => .cons (exp_rel_one cs x) (exp_rel_all cs (y :: ys))
end

theorem exp_rel_mono {s1 s2 : bvlSem.Code} {xs ys : List bvl.exp} (h : exp_rel s1 xs ys)
    (hs : ∀ k v, sptree.lookup k s1 = some v → sptree.lookup k s2 = some v) :
    exp_rel s2 xs ys := by
  induction h with
  | nil => exact .nil
  | var v => exact .var v
  | cons _ _ h1 h2 => exact .cons h1 h2
  | if_ _ _ _ h1 h2 h3 => exact .if_ h1 h2 h3
  | let_ _ _ h1 h2 => exact .let_ h1 h2
  | handle _ _ h1 h2 => exact .handle h1 h2
  | raise_ _ h1 => exact .raise_ h1
  | tick _ h1 => exact .tick h1
  | op_ _ h1 => exact .op_ h1
  | force => exact .force
  | call_ _ h1 => exact .call_ h1
  | inline_call _ hl _ h1 h2 => exact .inline_call h1 (hs _ _ hl) h2

/-- The inlining environment only has bodies related to those of the source code. -/
def Inv (src : bvlSem.Code) (cs : HOL.num_map (Nat × bvl.exp)) : Prop :=
  ∀ k arity v, sptree.lookup k cs = some (arity,v) →
    ∃ exp md, sptree.lookup k src = some (arity,exp,md) ∧ exp_rel src [exp] [v]

mutual
theorem rel_sing (src : bvlSem.Code) (cs : HOL.num_map (Nat × bvl.exp)) (hi : Inv src cs)
    (e : bvl.exp) : exp_rel src [e] [tick_inline_sing cs e] := by
  match e with
  | .Var v => rw [tick_inline_sing]; exact .var v
  | .If a b c =>
    rw [tick_inline_sing]
    exact .if_ (rel_sing src cs hi a) (rel_sing src cs hi b) (rel_sing src cs hi c)
  | .Let xs e => rw [tick_inline_sing]; exact .let_ (rel_list src cs hi xs) (rel_sing src cs hi e)
  | .Handle a b => rw [tick_inline_sing]; exact .handle (rel_sing src cs hi a) (rel_sing src cs hi b)
  | .Raise e => rw [tick_inline_sing]; exact .raise_ (rel_sing src cs hi e)
  | .Tick e => rw [tick_inline_sing]; exact .tick (rel_sing src cs hi e)
  | .Op op xs => rw [tick_inline_sing]; exact .op_ (rel_list src cs hi xs)
  | .Force loc v => rw [tick_inline_sing]; exact .force
  | .Call ticks d xs =>
    have h := rel_list src cs hi xs
    unfold tick_inline_sing
    split
    · exact .call_ h
    · split
      · exact .call_ h
      · rename_i n _ ar code hl
        obtain ⟨e, md, h1, h2⟩ := hi _ _ _ hl
        exact .inline_call h h1 h2
theorem rel_list (src : bvlSem.Code) (cs : HOL.num_map (Nat × bvl.exp)) (hi : Inv src cs)
    (xs : List bvl.exp) : exp_rel src xs (tick_inline_list cs xs) := by
  match xs with
  | [] => rw [tick_inline_list]; exact .nil
  | [x] => rw [tick_inline_list, tick_inline_list]; exact rel_sing src cs hi x
  | x :: y :: ys =>
    have h := rel_list src cs hi (y :: ys)
    rw [tick_inline_list] at h
    rw [tick_inline_list, tick_inline_list]
    exact .cons (rel_sing src cs hi x) h
end

theorem tick_core (limit : Nat) (src : bvlSem.Code)
    (t : List (Nat × Nat × bvl.exp × backend_common.metadata)) :
    ∀ cs, (t.map Prod.fst).Nodup → Inv src cs →
      (∀ k v, HOL.ALOOKUP t k = some v → sptree.lookup k src = some v) →
      ∀ k a e md, HOL.ALOOKUP t k = some (a,e,md) →
        ∃ e2, HOL.ALOOKUP (tick_inline_all limit cs t []).2 k = some (a,e2,md) ∧
          exp_rel src [e] [e2] := by
  induction t with
  | nil => intro cs _ _ _ k a e md h; simp [HOL.ALOOKUP] at h
  | cons p t ih =>
    obtain ⟨n, ar, b, m⟩ := p
    intro cs hn hi hs k a e md h
    simp only [List.map_cons, List.nodup_cons] at hn
    have hb := rel_sing src cs hi b
    rw [tick_all_cons]
    rw [_root_.Aux.ALOOKUP_cons] at h ⊢
    by_cases hk : n = k
    · rw [if_pos hk] at h ⊢
      cases h
      exact ⟨_, rfl, hb⟩
    · rw [if_neg hk] at h ⊢
      refine ih _ hn.2 ?_ ?_ k a e md h
      · intro j ar' v hj
        rcases lookup_nextCs _ _ _ _ _ _ _ hj with hq | ⟨rfl, hq⟩
        · exact hi _ _ _ hq
        · cases hq
          exact ⟨b, m, hs _ _ (by rw [_root_.Aux.ALOOKUP_cons, if_pos rfl]), hb⟩
      · intro j v hj
        refine hs _ _ ?_
        rw [_root_.Aux.ALOOKUP_cons, if_neg]
        · exact hj
        · rintro rfl
          exact hn.1 (List.mem_map.mpr ⟨_, _root_.Aux.ALOOKUP_some_mem _ _ _ hj, rfl⟩)

theorem lookup_md_off (code : bvlSem.Code) (k : Nat) :
    sptree.lookup k (md_off code) = (sptree.lookup k code).map (fun p => (p.1, p.2.1)) :=
  _root_.Aux.lookup_map _ _ _

theorem domain_union_alist {α : Type} (c : spt α) (l : List (Nat × α)) (k : Nat) :
    sptree.domain (sptree.union c (sptree.fromAList l)) k ↔
      sptree.domain c k ∨ k ∈ l.map Prod.fst := by
  rw [_root_.Aux.domain_iff, _root_.Aux.domain_iff, _root_.Aux.lookup_union,
    _root_.Aux.lookup_fromAList]
  have h := _root_.Aux.ALOOKUP_none_iff l k
  cases h1 : sptree.lookup k c with
  | some v => simp
  | none =>
    simp only [reduceCtorEq, exists_false, false_or]
    cases h2 : HOL.ALOOKUP l k with
    | none => simp [h.mp h2]
    | some v => rw [h2] at h; simp only [reduceCtorEq, false_iff, Classical.not_not] at h; simp [h]

theorem domain_alist {α : Type} (l : List (Nat × α)) (k : Nat) :
    sptree.domain (sptree.fromAList l) k ↔ k ∈ l.map Prod.fst := by
  have := domain_union_alist (LN : spt α) l k
  rw [show sptree.union (LN : spt α) (sptree.fromAList l) = sptree.fromAList l by
    simp [sptree.union]] at this
  rw [this]; simp [sptree.domain, EMPTY]

theorem res_range (limit : Nat) (in1 in2 : List (Nat × Nat × bvl.exp × backend_common.metadata))
    (c cs0 cs1) (h : tick_compile_prog limit cs0 in1 = (cs1,in2))
    (hd : HOL.ALL_DISTINCT (in1.map Prod.fst)) (hs : sptree.subspt cs0 c)
    (hi : ∀ k, sptree.domain c k → k ∈ in1.map Prod.fst → False) :
    sptree.subspt cs1 (sptree.union c (md_off (sptree.fromAList in2))) := by
  apply subspt_of_lookup
  intro k v hk
  unfold tick_compile_prog at h
  have hn := tick_all_names limit in1 cs0
  have h2 := tick_all_res limit in1 cs0 ((_root_.Aux.ALL_DISTINCT_iff _).mp hd) k v
  rw [h] at hn h2
  rw [_root_.Aux.lookup_union]
  rcases h2 hk with h | ⟨md, h⟩
  · rw [subspt_lookup _ _ _ _ hs h]
  · have hm : k ∈ in1.map Prod.fst := by
      rw [← hn]; exact List.mem_map.mpr ⟨_, _root_.Aux.ALOOKUP_some_mem _ _ _ h, rfl⟩
    have : sptree.lookup k c = none := by
      cases hc : sptree.lookup k c with
      | none => rfl
      | some w => exact (hi k ((_root_.Aux.domain_iff _ _).mpr ⟨w, hc⟩) hm).elim
    rw [this]
    simp only
    rw [lookup_md_off, _root_.Aux.lookup_fromAList, h]; rfl

theorem lookup_none_of {α : Type} {t : spt α} {k : Nat} (h : ¬ sptree.domain t k) :
    sptree.lookup k t = none := by
  cases hc : sptree.lookup k t with
  | none => rfl
  | some w => exact (h ((_root_.Aux.domain_iff _ _).mpr ⟨w, hc⟩)).elim

theorem prog_rel (limit : Nat) (cs0 : HOL.num_map (Nat × bvl.exp))
    (in1 : List (Nat × Nat × bvl.exp × backend_common.metadata)) (src : bvlSem.Code)
    (hd : HOL.ALL_DISTINCT (in1.map Prod.fst)) (hi : Inv src cs0)
    (hs : ∀ k, sptree.domain src k → k ∈ in1.map Prod.fst → False)
    (k arity exp md) (h : HOL.ALOOKUP in1 k = some (arity,exp,md)) :
    ∃ exp2, HOL.ALOOKUP (tick_compile_prog limit cs0 in1).2 k = some (arity,exp2,md) ∧
      exp_rel (sptree.union src (sptree.fromAList in1)) [exp] [exp2] := by
  have up : ∀ k v, sptree.lookup k src = some v →
      sptree.lookup k (sptree.union src (sptree.fromAList in1)) = some v := by
    intro k v h; rw [_root_.Aux.lookup_union, h]
  refine tick_core limit _ in1 cs0 ((_root_.Aux.ALL_DISTINCT_iff _).mp hd) ?_ ?_ k arity exp md h
  · intro j a v hj
    obtain ⟨e, m, h1, h2⟩ := hi _ _ _ hj
    exact ⟨e, m, up _ _ h1, exp_rel_mono h2 up⟩
  · intro j v hj
    have : sptree.lookup j src = none := lookup_none_of fun hx =>
      hs j hx (List.mem_map.mpr ⟨_, _root_.Aux.ALOOKUP_some_mem _ _ _ hj, rfl⟩)
    rw [_root_.Aux.lookup_union, this]; simp only
    rw [_root_.Aux.lookup_fromAList]; exact hj

/-! ### the inlining simulation -/

section
variable {κ φ : Type}

theorem inRel_clock {limit : Nat} {s : bvlSem.state (HOL.num_map (Nat × bvl.exp) × κ) φ}
    {t : bvlSem.state κ φ} (h : in_state_rel limit s t) (n : Nat) :
    in_state_rel limit { s with clock := n } { t with clock := n } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, rfl, h4⟩

theorem inRel_dec {limit : Nat} {s : bvlSem.state (HOL.num_map (Nat × bvl.exp) × κ) φ}
    {t : bvlSem.state κ φ} (h : in_state_rel limit s t) (n : Nat) :
    in_state_rel limit (dec_clock n s) (dec_clock n t) := by
  have := inRel_clock h (s.clock - n)
  have hc : t.clock = s.clock := h.2.2.1
  simp only [dec_clock, hc]; exact this

theorem inRel_inv {limit : Nat} {s : bvlSem.state (HOL.num_map (Nat × bvl.exp) × κ) φ}
    {t : bvlSem.state κ φ} (h : in_state_rel limit s t) : Inv s.code (s.compile_oracle 0).1.1 := by
  obtain ⟨_, _, _, _, _, _, h7, _, h9, h10⟩ := h
  intro k ar v hk
  have h1 := subspt_lookup _ _ _ _ h7 hk
  rw [lookup_md_off] at h1
  cases ht : sptree.lookup k t.code with
  | none => rw [ht] at h1; cases h1
  | some p =>
    obtain ⟨a, e, md⟩ := p
    rw [ht] at h1
    cases h1
    have hd : sptree.domain s.code k := by
      rw [← h9]; exact (_root_.Aux.domain_iff _ _).mpr ⟨_, ht⟩
    obtain ⟨⟨a', e', md'⟩, hs⟩ := (_root_.Aux.domain_iff _ _).mp hd
    obtain ⟨e2, h11, h12⟩ := h10 _ _ _ _ hs
    rw [ht] at h11
    cases h11
    exact ⟨e', _, hs, h12⟩

theorem in_app (limit : Nat)
    (s1 : bvlSem.state (HOL.num_map (Nat × bvl.exp) × κ) φ) (t1 : bvlSem.state κ φ) (op) (a)
    (h : in_state_rel limit s1 t1) (r : v) (s2)
    (he : bvlSem.do_app op a s1 = .Rval (r,s2)) :
    ∃ t2, in_state_rel limit s2 t2 ∧ bvlSem.do_app op a t1 = .Rval (r,t2) := by
  have hinv := inRel_inv h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  by_cases ho : op = .Install
  · subst ho
    obtain ⟨x, y, bytes, data, k, ar, p, rfl, e1, e2, e4, d1, d2, e3, rfl, rfl⟩ :=
      (install_iff _ _ _ _).mp he
    have d1 := (_root_.Aux.DISJOINT_iff _ _).mp d1
    have d1 : ∀ k, sptree.domain s1.code k → k ∈ (s1.compile_oracle 0).2.map Prod.fst → False :=
      fun k a b => d1 k ⟨a, b⟩
    have ho (n) : t1.compile_oracle n = ((s1.compile_oracle n).1.2,
        (tick_compile_prog limit (s1.compile_oracle n).1.1 (s1.compile_oracle n).2).2) := by
      rw [h6]
    have names : (tick_compile_prog limit (s1.compile_oracle 0).1.1 (s1.compile_oracle 0).2).2.map
        Prod.fst = (s1.compile_oracle 0).2.map Prod.fst := tick_all_names _ _ _
    have hc : t1.compile (s1.compile_oracle 0).1.2
          (tick_compile_prog limit (s1.compile_oracle 0).1.1 (s1.compile_oracle 0).2).2 =
          some (bytes, data, (s1.compile_oracle 1).1.2) ∧
        (tick_compile_prog limit (s1.compile_oracle 0).1.1 (s1.compile_oracle 0).2).1 =
          (s1.compile_oracle 1).1.1 := by
      rw [h8] at e3
      simp only [in_cc] at e3
      split at e3
      · cases e3
      · rename_i hq
        rw [hq]
        simp only [Option.some.injEq, Prod.mk.injEq] at e3
        obtain ⟨rfl, rfl, heq⟩ := e3
        rw [← heq]
        exact ⟨rfl, rfl⟩
    have hdom : ∀ k, sptree.domain t1.code k → k ∈ (s1.compile_oracle 0).2.map Prod.fst → False := by
      rw [h9]; exact d1
    obtain ⟨q, hq⟩ : ∃ q, (tick_compile_prog limit (s1.compile_oracle 0).1.1
        (s1.compile_oracle 0).2).2 = q := ⟨_, rfl⟩
    cases q with
    | nil => rw [hq, e4] at names; simp at names
    | cons q qs =>
    have hk : q.1 = k := by
      rw [hq, e4] at names; simp only [List.map_cons, List.cons.injEq] at names; exact names.1
    refine ⟨_, ?_, (install_iff _ _ _ _).mpr
      ⟨x, y, bytes, data, q.1, q.2, qs, rfl, by rw [h2]; exact e1, e2, by rw [ho]; exact hq, ?_, ?_,
        ?_, by rw [hk], rfl⟩⟩
    · refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, h8, ?_, ?_⟩
      · simp only [h5]
      · funext n; simp only [misc.shift_seq]; rw [ho]
      · show sptree.subspt (s1.compile_oracle 1).1.1 (md_off (sptree.union t1.code _))
        rw [← hc.2, ho]
        have e : ∀ a b, md_off (sptree.union a b) = sptree.union (md_off a) (md_off b) :=
          fun a b => map_union _ _ _
        rw [e]
        refine res_range limit _ _ _ _ _ rfl d2 h7 ?_
        intro j hj
        rw [md_off, domain_map] at hj
        exact hdom j hj
      · funext j
        apply propext
        simp only
        rw [domain_union_alist, domain_union_alist, ho, names, h9]
      · intro j a e md hj
        simp only at hj ⊢
        rw [_root_.Aux.lookup_union] at hj ⊢
        rw [ho]
        cases hs : sptree.lookup j s1.code with
        | some w =>
          rw [hs] at hj
          cases hj
          obtain ⟨e2, g1, g2⟩ := h10 _ _ _ _ hs
          rw [g1]
          refine ⟨e2, rfl, exp_rel_mono g2 ?_⟩
          intro k v h; rw [_root_.Aux.lookup_union, h]
        | none =>
          rw [hs] at hj
          simp only at hj
          rw [_root_.Aux.lookup_fromAList] at hj
          have hn : sptree.lookup j t1.code = none := by
            apply lookup_none_of
            rw [h9, _root_.Aux.domain_iff, hs]; simp
          rw [hn]
          simp only
          rw [_root_.Aux.lookup_fromAList]
          exact prog_rel limit _ _ s1.code d2 hinv d1 j a e md hj
    · rw [ho, h9]; simp only [names]
      exact (_root_.Aux.DISJOINT_iff _ _).mpr fun z hz => d1 z hz.1 hz.2
    · rw [ho]; simp only [names]; exact d2
    · rw [ho, ho]; exact hc.1
  · have sw := do_app_Rval_swap op a s1 r s2 t1 ⟨he, ho, by
      rw [h9]; exact fun _ hx => hx⟩
    rw [← h1, ← h2, ← h3, ← h4, ← h5] at sw
    obtain ⟨c2, c3, c4⟩ := (do_app_const op a s1 r s2 he).2 ho
    refine ⟨_, ?_, sw⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [c4]; exact h6
    · simp only [c4]; exact h7
    · simp only [c3]; exact h8
    · simp only [c2]; exact h9
    · simp only [c2]; exact h10

theorem in_app_err (limit : Nat)
    (s1 : bvlSem.state (HOL.num_map (Nat × bvl.exp) × κ) φ) (t1 : bvlSem.state κ φ) (op) (a)
    (h : in_state_rel limit s1 t1) (e)
    (he : bvlSem.do_app op a s1 = .Rerr e) (hne : e ≠ .Rabort .Rtype_error) :
    bvlSem.do_app op a t1 = .Rerr e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  by_cases ho : op = .Install
  · subst ho; exact (hne (install_err _ _ _ he)).elim
  · have sw := do_app_Rerr_swap op a s1 e t1 ⟨he, ho, by
      rw [h9]; exact fun _ hx => hx⟩
    rw [← h1, ← h2, ← h3, ← h4] at sw
    exact sw

theorem in_find_code {limit : Nat}
    {s : bvlSem.state (HOL.num_map (Nat × bvl.exp) × κ) φ} {t : bvlSem.state κ φ}
    (h : in_state_rel limit s t) (d : Option Nat) (vs args : List v) (e : bvl.exp)
    (hf : find_code d vs s.code = some (args,e)) :
    ∃ e2, find_code d vs t.code = some (args,e2) ∧ exp_rel s.code [e] [e2] := by
  have h10 := h.2.2.2.2.2.2.2.2.2
  cases d with
  | some l =>
    simp only [find_code] at hf ⊢
    split at hf
    · rename_i n x md hl
      obtain ⟨e2, g1, g2⟩ := h10 _ _ _ _ hl
      split at hf
      · rename_i hn
        cases hf
        exact ⟨e2, by rw [g1]; simp only [if_pos hn], g2⟩
      · cases hf
    · cases hf
  | none =>
    simp only [find_code] at hf ⊢
    split at hf
    · cases hf
    · rename_i h0
      rw [if_neg h0]
      split at hf
      · split at hf
        · rename_i n x md hl
          obtain ⟨e2, g1, g2⟩ := h10 _ _ _ _ hl
          split at hf
          · rename_i hn
            cases hf
            exact ⟨e2, by rw [g1]; simp only [if_pos hn], g2⟩
          · cases hf
        · cases hf
      · cases hf

theorem inline_sim (limit : Nat) (k : Nat) :
    ∀ (n : Nat) (es es2 : List bvl.exp) (env : List v)
    (s : bvlSem.state (HOL.num_map (Nat × bvl.exp) × κ) φ) (t : bvlSem.state κ φ) (res) (s'),
    s.clock ≤ k → sizeOf es ≤ n → in_state_rel limit s t → exp_rel s.code es es2 →
    evaluate (es,env,s) = (res,s') → res ≠ .Rerr (.Rabort .Rtype_error) →
    ∃ t', evaluate (es2,env,t) = (res,t') ∧ in_state_rel limit s' t' := by
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro n
  induction n with
  | zero =>
    intro es es2 env s t res s' _ hn
    cases es <;> simp at hn
  | succ n ihn =>
  intro es es2 env s t res s' hk hn hr hx he hres
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩ :=
    @evaluate_def (HOL.num_map (Nat × bvl.exp) × κ) φ
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11⟩ := @evaluate_def κ φ
  have call (args : List v) (e e2 : bvl.exp) (s1 t1) (m : Nat)
      (h1 : s1.clock ≤ k) (h2 : ¬ s1.clock < m + 1) (h3 : in_state_rel limit s1 t1)
      (h5 : exp_rel s1.code [e] [e2])
      (h4 : evaluate ([e],args,dec_clock (m+1) s1) = (res,s')) :
      ∃ t', evaluate ([e2],args,dec_clock (m+1) t1) = (res,t') ∧ in_state_rel limit s' t' :=
    ihk (k-1) (by omega) _ [e] [e2] args (dec_clock (m+1) s1) (dec_clock (m+1) t1)
      res s' (by simp only [dec_clock]; omega) (Nat.le_refl _) (inRel_dec h3 _) h5 h4 hres
  have keep {xs : List bvl.exp} {env : List v} {r1 s1} {a b : List bvl.exp}
      (h : evaluate (xs,env,s) = (r1,s1)) (h' : exp_rel s.code a b) : exp_rel s1.code a b :=
    exp_rel_mono h' fun k v => subspt_lookup _ _ _ _ (evaluate_mono _ _ _ _ _ h)
  cases hx with
  | nil =>
    rw [e1] at he
    cases he
    exact ⟨t, by rw [f1], hr⟩
  | @cons x x1 y y1 xs ys hx1 hx2 =>
    simp only [List.cons.sizeOf_spec] at hn
    have pos := bvlSem.Aux.positive xs
    rw [e2] at he
    cases h1 : evaluate ([x],env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hk1 := evaluate_clock _ _ _ _ _ h1
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn [x] _ env s t r1 s1 hk
      (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) hr hx1 h1 hr1
    cases r1 with
    | Rerr e => cases he; exact ⟨t1, by rw [f2, g1], m1⟩
    | Rval v1 =>
      simp only at he
      cases h2 : evaluate (x1::xs,env,s1) with
      | mk r2 s2 =>
      rw [h2] at he
      have hr2 : r2 ≠ .Rerr (.Rabort .Rtype_error) := by
        rintro rfl; cases he; exact hres rfl
      obtain ⟨t2, g2, m2⟩ := ihn (x1::xs) _ env s1 t1 r2 s2 (by omega)
        (by simp only [List.cons.sizeOf_spec]; omega) m1 (keep h1 hx2) h2 hr2
      refine ⟨t2, ?_, ?_⟩
      · rw [f2, g1]
        simp only [g2]
        cases r2 <;> (cases he; rfl)
      · cases r2 <;> (cases he; exact m2)
  | var v =>
    rw [e3] at he
    rw [f3]
    split at he
    · rename_i h; cases he; exact ⟨t, by rw [if_pos h], hr⟩
    · cases he; exact absurd rfl hres
  | @if_ a b c a' b' c' ha hb hc =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.If.sizeOf_spec] at hn
    rw [e4] at he
    cases h1 : evaluate ([a],env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hk1 := evaluate_clock _ _ _ _ _ h1
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn [a] _ env s t r1 s1 hk
      (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) hr ha h1 hr1
    cases r1 with
    | Rerr e => cases he; exact ⟨t1, by rw [f4, g1], m1⟩
    | Rval v1 =>
      simp only at he
      split at he
      · rename_i hb1
        obtain ⟨t2, g2, m2⟩ := ihn [b] _ env s1 t1 res s' (by omega)
          (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) m1 (keep h1 hb) he hres
        exact ⟨t2, by rw [f4, g1]; simp only [if_pos hb1]; exact g2, m2⟩
      · rename_i hb1
        split at he
        · rename_i hb2
          obtain ⟨t2, g2, m2⟩ := ihn [c] _ env s1 t1 res s' (by omega)
            (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) m1 (keep h1 hc)
            he hres
          exact ⟨t2, by rw [f4, g1]; simp only [if_neg hb1, if_pos hb2]; exact g2, m2⟩
        · cases he; exact absurd rfl hres
  | @let_ xs ys x y hxs hx =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Let.sizeOf_spec] at hn
    rw [e5] at he
    cases h1 : evaluate (xs,env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hk1 := evaluate_clock _ _ _ _ _ h1
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn xs _ env s t r1 s1 hk (by omega) hr hxs h1 hr1
    cases r1 with
    | Rerr e => cases he; exact ⟨t1, by rw [f5, g1], m1⟩
    | Rval v1 =>
      simp only at he
      obtain ⟨t2, g2, m2⟩ := ihn [x] _ (v1++env) s1 t1 res s' (by omega)
        (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) m1 (keep h1 hx) he hres
      exact ⟨t2, by rw [f5, g1]; exact g2, m2⟩
  | @handle a b a' b' ha hb =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Handle.sizeOf_spec] at hn
    rw [e7] at he
    cases h1 : evaluate ([a],env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hk1 := evaluate_clock _ _ _ _ _ h1
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn [a] _ env s t r1 s1 hk
      (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) hr ha h1 hr1
    cases r1 with
    | Rval v1 => cases he; exact ⟨t1, by rw [f7, g1], m1⟩
    | Rerr e =>
      cases e with
      | Rabort x => cases he; exact ⟨t1, by rw [f7, g1], m1⟩
      | Rraise v1 =>
        simp only at he
        obtain ⟨t2, g2, m2⟩ := ihn [b] _ (v1::env) s1 t1 res s' (by omega)
          (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) m1 (keep h1 hb) he hres
        exact ⟨t2, by rw [f7, g1]; exact g2, m2⟩
  | @raise_ x y hx =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Raise.sizeOf_spec] at hn
    rw [e6] at he
    cases h1 : evaluate ([x],env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn [x] _ env s t r1 s1 hk
      (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) hr hx h1 hr1
    refine ⟨t1, ?_, ?_⟩
    · rw [f6, g1]; cases r1 <;> (cases he; rfl)
    · cases r1 <;> (cases he; exact m1)
  | @tick x y hx =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Tick.sizeOf_spec] at hn
    have hclock : t.clock = s.clock := hr.2.2.1
    rw [e9] at he
    rw [f9, hclock]
    split at he
    · rename_i h; cases he; exact ⟨t, by rw [if_pos h], hr⟩
    · rename_i h
      rw [if_neg h]
      exact ihn [x] _ env (dec_clock 1 s) (dec_clock 1 t) res s'
        (by simp only [dec_clock]; omega)
        (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) (inRel_dec hr 1) hx he hres
  | @op_ op xs ys hxs =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Op.sizeOf_spec] at hn
    rw [e8] at he
    cases h1 : evaluate (xs,env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn xs _ env s t r1 s1 hk (by omega) hr hxs h1 hr1
    cases r1 with
    | Rerr e => cases he; exact ⟨t1, by rw [f8, g1], m1⟩
    | Rval v1 =>
      simp only at he
      cases h2 : bvlSem.do_app op (REVERSE v1) s1 with
      | Rerr e =>
        rw [h2] at he
        cases he
        have h3 := in_app_err limit _ _ op _ m1 e h2 (by rintro rfl; exact hres rfl)
        exact ⟨t1, by rw [f8, g1]; simp only [h3], m1⟩
      | Rval p =>
        obtain ⟨t2, m2, h3⟩ := in_app limit _ _ op _ m1 p.1 p.2 h2
        rw [h2] at he
        cases he
        exact ⟨t2, by rw [f8, g1]; simp only [h3], m2⟩
  | @force loc v =>
    rw [e10] at he
    rw [f10]
    have hrefs : t.refs = s.refs := hr.2.1
    have hclock : t.clock = s.clock := hr.2.2.1
    split at he
    · cases he; exact absurd rfl hres
    rename_i hlen
    rw [if_neg hlen]
    simp only at he ⊢
    rw [hrefs, hclock]
    split at he
    · rename_i x hd
      cases he
      exact ⟨t, rfl, hr⟩
    · rename_i f hd
      cases h2 : find_code (some loc) [EL v env, f] s.code with
      | none => rw [h2] at he; cases he; exact absurd rfl hres
      | some p =>
        obtain ⟨args, e⟩ := p
        rw [h2] at he
        obtain ⟨e', g1, g2⟩ := in_find_code hr _ _ _ _ h2
        simp only [g1] at he ⊢
        split at he
        · rename_i h0
          cases he
          exact ⟨{t with clock := 0}, by rw [if_pos h0]; simp only [hrefs], inRel_clock hr 0⟩
        · rename_i h0
          rw [if_neg h0]
          exact call args e e' s t 0 hk (by omega) hr g2 he
    · cases he; exact absurd rfl hres
  | @call_ ticks d xs ys hxs =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Call.sizeOf_spec] at hn
    rw [e11] at he
    cases h1 : evaluate (xs,env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn xs _ env s t r1 s1 hk (by omega) hr hxs h1 hr1
    have hk1 := evaluate_clock _ _ _ _ _ h1
    have hclock : t1.clock = s1.clock := m1.2.2.1
    cases r1 with
    | Rerr e => cases he; exact ⟨t1, by rw [f11, g1], m1⟩
    | Rval vs =>
      simp only at he
      rw [f11, g1]
      cases h2 : find_code d vs s1.code with
      | none => rw [h2] at he; cases he; exact absurd rfl hres
      | some p =>
        obtain ⟨args, e⟩ := p
        rw [h2] at he
        obtain ⟨e', g2, g3⟩ := in_find_code m1 _ _ _ _ h2
        simp only [g2, hclock] at he ⊢
        split at he
        · rename_i h0
          cases he
          exact ⟨{t1 with clock := 0}, by rw [if_pos h0], inRel_clock m1 0⟩
        · rename_i h0
          rw [if_neg h0]
          exact call args e e' s1 t1 ticks (by omega) h0 m1 g3 he
  | @inline_call ticks m arity xs ys x y md hxs hl hxy =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Call.sizeOf_spec] at hn
    rw [e11] at he
    cases h1 : evaluate (xs,env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn xs _ env s t r1 s1 hk (by omega) hr hxs h1 hr1
    have hk1 := evaluate_clock _ _ _ _ _ h1
    have hclock : t1.clock = s1.clock := m1.2.2.1
    cases r1 with
    | Rerr e => cases he; exact ⟨t1, by rw [f5, g1], m1⟩
    | Rval vs =>
      simp only at he
      rw [f5, g1]
      simp only [find_code] at he ⊢
      rw [subspt_lookup _ _ _ _ (evaluate_mono _ _ _ _ _ h1) hl] at he
      simp only at he
      by_cases ha : vs.length = arity
      · rw [if_pos ha] at he
        simp only at he
        rw [evaluate_mk_tick, hclock]
        split at he
        · rename_i h0
          cases he
          exact ⟨{t1 with clock := 0}, by rw [if_pos h0], inRel_clock m1 0⟩
        · rename_i h0
          rw [if_neg h0]
          obtain ⟨t', g2, m2⟩ := call vs x y s1 t1 ticks (by omega) h0 m1 (keep h1 hxy) he
          exact ⟨t', by rw [evaluate_expand_env _ _ _ _ (by rw [g2]; exact hres)]; exact g2, m2⟩
      · rw [if_neg ha] at he; cases he; exact absurd rfl hres

end

end Aux.M11PartG
namespace bvl_inlineProof
open HOL bvl bvlSem bvl_inline backend_common misc

/- HOL4: state_rel t' r ==>
    case do_app op (REVERSE a) r of
    | Rerr err => do_app op (REVERSE a) t' = Rerr err
    | Rval (v,r2) => ?t2. state_rel t2 r2 /\
                          do_app op (REVERSE a) t' = Rval (v,t2) -/
theorem do_app_lemma {κ φ : Type} (t' r : bvlSem.state κ φ) (op : closLang.op) (a : List bvlSem.v) :
    state_rel t' r →
    match bvlSem.do_app op a.reverse r with
    | .Rerr err => bvlSem.do_app op a.reverse t' = .Rerr err
    | .Rval (v,r2) => ∃ t2, state_rel t2 r2 ∧ bvlSem.do_app op a.reverse t' = .Rval (v,t2) := by
  intro h
  rw [_root_.Aux.M11PartG.state_rel_iff] at h
  cases h1 : bvlSem.do_app op a.reverse t' with
  | Rerr e => rw [_root_.Aux.M11PartG.mapRel_app_err h op _ e h1]
  | Rval p =>
    obtain ⟨r2, h2, h3⟩ := _root_.Aux.M11PartG.mapRel_app h op _ p.1 p.2 h1
    rw [h3]
    exact ⟨p.2, (_root_.Aux.M11PartG.state_rel_iff _ _).mpr h2, rfl⟩

/- HOL4: !k xs env s (t:('c,'ffi) bvlSem$state) res s'.
      state_rel t s /\ s.clock = k /\
      evaluate (remove_ticks xs,env,s) = (res,s') ==>
      ?ck t'. evaluate (xs,env,t with clock := t.clock + ck) = (res,t') /\
              state_rel t' s' -/
theorem evaluate_remove_ticks {κ φ : Type} :
    ∀ k xs env s (t : bvlSem.state κ φ) res s',
      state_rel t s ∧ s.clock = k ∧ bvlSem.evaluate (remove_ticks xs,env,s) = (res,s') →
      ∃ ck t', bvlSem.evaluate (xs,env,{t with clock := t.clock + ck}) = (res,t') ∧ state_rel t' s' := by
  rintro k xs env s t res s' ⟨h1, _, h2⟩
  rw [_root_.Aux.M11PartG.state_rel_iff] at h1
  obtain ⟨ck, t', h3, h4⟩ := _root_.Aux.M11PartG.ticks_sim s.clock _ xs env s t res s'
    (Nat.le_refl _) (Nat.le_refl _) h1 h2
  exact ⟨ck, t', h3, (_root_.Aux.M11PartG.state_rel_iff _ _).mpr h4⟩

/- HOL4: evaluate ([Call 0 (SOME start) []], [],
             initial_state ffi0 (map
                (I ## (λx. HD (remove_ticks [x])) ## I) prog)
                (remove_ticks_co ∘ co) cc pe k) = (r, s) ⇒
   ∃ck (s2:('c,'ffi) bvlSem$state).
     evaluate
      ([Call 0 (SOME start) []], [],
        initial_state ffi0 prog co (remove_ticks_cc cc) pe (k + ck)) = (r, s2) ∧
     s2.ffi = s.ffi -/
theorem evaluate_compile_prog {κ φ : Type} (ffi0 : ffi.ffi_state φ) (prog : bvlSem.Code)
    (co : bvlSem.CO κ) (cc : bvlSem.CC κ) pe k start r s :
    bvlSem.evaluate ([.Call 0 (some start) []], [],
      bvlSem.initial_state ffi0 (sptree.map (fun (a,e,m) => (a,HOL.HD (remove_ticks [e]),m)) prog)
        (remove_ticks_co ∘ co) cc pe k) = (r,s) →
    ∃ (ck : Nat) (s2 : bvlSem.state κ φ),
      bvlSem.evaluate ([.Call 0 (some start) []], [],
        bvlSem.initial_state ffi0 prog co (remove_ticks_cc cc) pe (k+ck)) = (r,s2) ∧ s2.ffi = s.ffi := by
  intro h
  have hm : _root_.Aux.M11PartG.MapRel _root_.Aux.M11PartG.gTicks
      (bvlSem.initial_state ffi0 prog co (remove_ticks_cc cc) pe k)
      (bvlSem.initial_state ffi0 (sptree.map (fun (a,e,m) => (a,HOL.HD (remove_ticks [e]),m)) prog)
        (remove_ticks_co ∘ co) cc pe k) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have he : remove_ticks [.Call 0 (some start) []] = [.Call 0 (some start) []] := by
    simp [remove_ticks, remove_ticks_sing, remove_ticks_list]
  rw [← he] at h
  obtain ⟨ck, t', h3, h4⟩ := _root_.Aux.M11PartG.ticks_sim _ _ _ _ _ _ _ _
    (Nat.le_refl _) (Nat.le_refl _) hm h
  exact ⟨ck, t', h3, h4.2.2.2.1.symm⟩

/- HOL4: semantics ffi (map (I ## (λx. HD (remove_ticks [x])) ## I) prog)
                 (remove_ticks_co ∘ co)
                 cc pe start =
   semantics (ffi:'b ffi_state) prog co (remove_ticks_cc cc) pe start -/
theorem semantics_remove_ticks {κ φ : Type} (io : ffi.ffi_state φ) (prog : bvlSem.Code)
    (co : bvlSem.CO κ) (cc : bvlSem.CC κ) pe start :
    bvlSem.semantics io (sptree.map (fun (a,e,m) => (a,HOL.HD (remove_ticks [e]),m)) prog)
      (remove_ticks_co ∘ co) cc pe start =
    bvlSem.semantics io prog co (remove_ticks_cc cc) pe start := by
  rw [_root_.Aux.M11PartG.semantics_sem, _root_.Aux.M11PartG.semantics_sem]
  symm
  apply _root_.Aux.M11PartG.sem_eq
  · intro k
    obtain ⟨ck, s2, h1, h2⟩ := evaluate_compile_prog io prog co cc pe k start _ _ rfl
    refine ⟨ck, ?_⟩
    simp only
    rw [h1, h2]
  · intro k h ck
    have := bvlProps.evaluate_add_clock_initial_state _ _ _ _ _ _ _ _ _ _ ⟨rfl, h⟩ ck
    rw [this]
  · intro k ck
    exact bvlProps.evaluate_add_to_clock_io_events_mono _ _ _ ck

/- HOL4: !s1 s2 xs ys. subspt s1 s2 /\ exp_rel s1 xs ys ==> exp_rel s2 xs ys -/
theorem subspt_exp_rel : ∀ s1 s2 xs ys,
    sptree.subspt s1 s2 ∧ exp_rel s1 xs ys → exp_rel s2 xs ys := by
  rintro s1 s2 xs ys ⟨h1, h2⟩
  exact _root_.Aux.M11PartG.exp_rel_mono h2 fun k v => _root_.Aux.subspt_lookup _ _ _ _ h1

/- HOL4: !limit cs t aux cs1 xs aux.
     tick_inline_all limit cs t aux = (cs1,xs) ==>
     MAP FST (REVERSE aux) ++ MAP FST t = MAP FST xs -/
theorem tick_inline_all_names {α β : Type} :
    ∀ limit cs t (aux₀ : β) cs1 xs (aux : List (Nat × Nat × bvl.exp × α)),
    tick_inline_all limit cs t aux = (cs1,xs) →
    aux.reverse.map Prod.fst ++ t.map Prod.fst = xs.map Prod.fst := by
  intro limit cs t _ cs1 xs aux h
  rw [_root_.Aux.M11PartG.tick_all_acc] at h
  cases h
  rw [List.map_append, _root_.Aux.M11PartG.tick_all_names]

/- HOL4: !in1 limit in2 c cs0 cs1.
      tick_compile_prog limit cs0 in1 = (cs1,in2) /\
      ALL_DISTINCT (MAP FST in1) /\
      subspt cs0 c /\ domain c INTER set (MAP FST in1) = EMPTY ==>
      subspt cs1 (union c (md_off (fromAList in2))) -/
theorem tick_compile_prog_res_range :
    ∀ in1 limit in2 c cs0 cs1,
    tick_compile_prog limit cs0 in1 = (cs1,in2) ∧
    HOL.ALL_DISTINCT (in1.map Prod.fst) ∧ sptree.subspt cs0 c ∧
    HOL.INTER (sptree.domain c) (HOL.LIST_TO_SET (in1.map Prod.fst)) = HOL.EMPTY →
    sptree.subspt cs1 (sptree.union c (md_off (sptree.fromAList in2))) := by
  rintro in1 limit in2 c cs0 cs1 ⟨h1, h2, h3, h4⟩
  refine _root_.Aux.M11PartG.res_range limit in1 in2 c cs0 cs1 h1 h2 h3 fun k a b => ?_
  have := congrFun h4 k
  exact cast this ⟨a, b⟩

/- HOL4: !x1 x2 x3 y1.
      (!k. lookup k x1 = lookup k y1) ==> exp_rel x1 x2 x3 = exp_rel y1 x2 x3 -/
theorem exp_rel_swap : ∀ x1 x2 x3 y1,
    (∀ k, sptree.lookup k x1 = sptree.lookup k y1) →
    exp_rel x1 x2 x3 = exp_rel y1 x2 x3 := by
  intro x1 x2 x3 y1 h
  exact propext ⟨fun a => _root_.Aux.M11PartG.exp_rel_mono a fun k v hk => (h k) ▸ hk,
    fun a => _root_.Aux.M11PartG.exp_rel_mono a fun k v hk => (h k).symm ▸ hk⟩

/- HOL4: !cs0 xs.
      (∀k arity v.
        lookup k cs0 = SOME (arity,v) ⇒
        ∃exp md.
          lookup k src_code = SOME (arity,exp,md) ∧
          exp_rel src_code [exp] [v]) ==>
      exp_rel src_code xs (tick_inline cs0 xs) -/
theorem exp_rel_tick_inline (src_code : bvlSem.Code) : ∀ cs0 xs,
    (∀ k arity v, sptree.lookup k cs0 = some (arity,v) →
      ∃ exp md, sptree.lookup k src_code = some (arity,exp,md) ∧ exp_rel src_code [exp] [v]) →
    exp_rel src_code xs (tick_inline cs0 xs) := by
  intro cs0 xs h
  have := _root_.Aux.M11PartG.rel_list src_code cs0 h xs
  rwa [_root_.Aux.M11PartG.tick_inline_list_eq] at this

/- HOL4: !limit cs0 in1 cs1 in2 k arity exp md src_code.
      tick_compile_prog limit cs0 in1 = (cs1,in2) /\
      ALOOKUP in1 k = SOME (arity,exp,md) /\
      ALL_DISTINCT (MAP FST in1) /\
      (!k arity v.
         lookup k cs0 = SOME (arity,v) ==>
         ?exp md. lookup k src_code = SOME (arity,exp,md) /\
               exp_rel src_code [exp] [v]) /\
      DISJOINT (domain src_code) (set (MAP FST in1)) /\
      DISJOINT (domain cs0) (set (MAP FST in1)) ==>
      ∃exp2.
        ALOOKUP in2 k = SOME (arity,exp2,md) /\
        exp_rel (union src_code (fromAList in1)) [exp] [exp2] -/
theorem tick_compile_prog_IMP_exp_rel :
    ∀ limit cs0 in1 cs1 in2 k arity exp md src_code,
    tick_compile_prog limit cs0 in1 = (cs1,in2) ∧
    HOL.ALOOKUP in1 k = some (arity,exp,md) ∧ HOL.ALL_DISTINCT (in1.map Prod.fst) ∧
    (∀ k arity v, sptree.lookup k cs0 = some (arity,v) →
      ∃ exp md, sptree.lookup k src_code = some (arity,exp,md) ∧ exp_rel src_code [exp] [v]) ∧
    HOL.DISJOINT (sptree.domain src_code) (HOL.LIST_TO_SET (in1.map Prod.fst)) ∧
    HOL.DISJOINT (sptree.domain cs0) (HOL.LIST_TO_SET (in1.map Prod.fst)) →
    ∃ exp2, HOL.ALOOKUP in2 k = some (arity,exp2,md) ∧
      exp_rel (sptree.union src_code (sptree.fromAList in1)) [exp] [exp2] := by
  rintro limit cs0 in1 cs1 in2 k arity exp md src_code ⟨h1, h2, h3, h4, h5, _⟩
  have := _root_.Aux.M11PartG.prog_rel limit cs0 in1 src_code h3 h4
    (fun j a b => (_root_.Aux.DISJOINT_iff _ _).mp h5 j ⟨a, b⟩) k arity exp md h2
  rwa [h1] at this

/- HOL4: in_state_rel limit s1 t1 ==>
    case do_app op a s1 of
    | Rerr err => (err <> Rabort Rtype_error ==> do_app op a t1 = Rerr err)
    | Rval (v,s2) => ?t2. in_state_rel limit s2 t2 /\
                          do_app op a t1 = Rval (v,t2) -/
theorem in_do_app_lemma {κ φ : Type} (limit : Nat)
    (s1 : bvlSem.state (HOL.num_map (Nat × bvl.exp) × κ) φ) (t1 : bvlSem.state κ φ) op a :
    in_state_rel limit s1 t1 →
    match bvlSem.do_app op a s1 with
    | .Rerr err => err ≠ .Rabort .Rtype_error → bvlSem.do_app op a t1 = .Rerr err
    | .Rval (v,s2) => ∃ t2, in_state_rel limit s2 t2 ∧ bvlSem.do_app op a t1 = .Rval (v,t2) := by
  intro h
  cases h1 : bvlSem.do_app op a s1 with
  | Rerr e => exact _root_.Aux.M11PartG.in_app_err limit s1 t1 op a h e h1
  | Rval p => exact _root_.Aux.M11PartG.in_app limit s1 t1 op a h p.1 p.2 h1

/- HOL4: ∀xs ys. LIST_REL (λx y. exp_rel cs [x] [y]) xs ys ⇒ exp_rel cs xs ys -/
theorem exp_rel_LIST_REL (cs : bvlSem.Code) : ∀ xs ys,
    HOL.LIST_REL (fun x y => exp_rel cs [x] [y]) xs ys → exp_rel cs xs ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys <;> simp [HOL.LIST_REL] at h ⊢
    exact .nil
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [HOL.LIST_REL] at h
    | cons y ys =>
      simp [HOL.LIST_REL] at h
      cases xs with
      | nil =>
        cases ys <;> simp [HOL.LIST_REL] at h ⊢
        exact h
      | cons x' xs' =>
        cases ys with
        | nil => simp [HOL.LIST_REL] at h
        | cons y' ys' =>
          exact .cons h.1 (ih (y' :: ys') h.2)

/- HOL4: !cs xs. exp_rel cs xs xs -/
theorem exp_rel_refl : ∀ cs xs, exp_rel cs xs xs := by
  intro cs xs
  exact _root_.Aux.M11PartG.exp_rel_all cs xs

/- HOL4: !es env s1 res t1 s2 es2.
      in_state_rel limit s1 t1 /\ exp_rel s1.code es es2 /\
      evaluate (es,env,s1) = (res,s2) /\ res ≠ Rerr (Rabort Rtype_error) ==>
      ?t2. evaluate (es2,env,t1) = (res,t2) /\
           in_state_rel limit s2 t2 -/
theorem evaluate_inline {κ φ : Type} (limit : Nat) :
    ∀ es env (s1 : bvlSem.state (HOL.num_map (Nat × bvl.exp) × κ) φ) res (t1 : bvlSem.state κ φ) s2 es2,
    in_state_rel limit s1 t1 ∧ exp_rel s1.code es es2 ∧
    bvlSem.evaluate (es,env,s1) = (res,s2) ∧ res ≠ .Rerr (.Rabort .Rtype_error) →
    ∃ t2, bvlSem.evaluate (es2,env,t1) = (res,t2) ∧ in_state_rel limit s2 t2 := by
  rintro es env s1 res t1 s2 es2 ⟨h1, h2, h3, h4⟩
  exact _root_.Aux.M11PartG.inline_sim limit s1.clock _ es es2 env s1 t1 res s2
    (Nat.le_refl _) (Nat.le_refl _) h1 h2 h3 h4

/- HOL4: !limit cs prog.
      MAP FST (SND (tick_inline_all limit cs prog [])) = MAP FST prog -/
theorem MAP_FST_tick_inline_all {α : Type} : ∀ limit cs (prog : List (Nat × Nat × bvl.exp × α)),
    (tick_inline_all limit cs prog []).2.map Prod.fst = prog.map Prod.fst := by
  intro limit cs prog
  have aux : ∀ (cs : HOL.num_map (Nat × bvl.exp)) (prog : List (Nat × Nat × bvl.exp × α))
      (acc : List (Nat × Nat × bvl.exp × α)),
      (tick_inline_all limit cs prog acc).2.map Prod.fst =
        acc.reverse.map Prod.fst ++ prog.map Prod.fst := by
    intro cs prog
    induction prog generalizing cs with
    | nil => intro acc; simp [tick_inline_all]
    | cons p prog ih =>
      intro acc
      simp [tick_inline_all, ih, List.map_append, List.reverse_cons, List.append_assoc]
  simpa using (aux cs prog [])

/- HOL4: ~MEM x (MAP FST prog) ==>
    exp_rel (union (insert x y (fromAList prog)) acc) [exp] [exp2] =
    exp_rel (union (fromAList prog) (insert x y acc)) [exp] [exp2] -/
theorem exp_rel_insert_swap (x : Nat) (y : Nat × bvl.exp × backend_common.metadata)
    (prog : List (Nat × Nat × bvl.exp × backend_common.metadata)) (acc : bvlSem.Code) exp exp2 :
    ¬ x ∈ prog.map Prod.fst →
    exp_rel (sptree.union (sptree.insert x y (sptree.fromAList prog)) acc) [exp] [exp2] =
    exp_rel (sptree.union (sptree.fromAList prog) (sptree.insert x y acc)) [exp] [exp2] := by
  intro h
  apply exp_rel_swap
  intro k
  have hn := (_root_.Aux.ALOOKUP_none_iff prog x).mpr h
  rw [_root_.Aux.lookup_union, _root_.Aux.lookup_union, _root_.Aux.lookup_insert,
    _root_.Aux.lookup_insert, _root_.Aux.lookup_fromAList]
  by_cases hk : k = x
  · subst hk; simp [hn]
  · simp [hk]

/- HOL4: !cs0 prog acc.
      (∀k arity v.
          lookup k cs0 = SOME (arity,v) ⇒
          ∃exp md.
            lookup k (union (fromAList prog) acc) = SOME (arity,exp,md) ∧
            exp_rel (union (fromAList prog) acc) [exp] [v]) /\
      DISJOINT (set (MAP FST prog)) (domain cs0) /\
      DISJOINT (set (MAP FST prog)) (domain acc) /\
      ALL_DISTINCT (MAP FST prog) ==>
      ∀k arity exp md.
        lookup k (fromAList prog) = SOME (arity,exp,md) ⇒
        ∃exp2.
          lookup k (fromAList (SND (tick_inline_all limit cs0 prog []))) =
          SOME (arity,exp2,md) ∧ exp_rel (union (fromAList prog) acc) [exp] [exp2] -/
theorem lookup_tick_inline_all (limit : Nat) : ∀ cs0 prog acc,
    (∀ k arity v, sptree.lookup k cs0 = some (arity,v) →
      ∃ exp md, sptree.lookup k (sptree.union (sptree.fromAList prog) acc) = some (arity,exp,md) ∧
        exp_rel (sptree.union (sptree.fromAList prog) acc) [exp] [v]) ∧
    HOL.DISJOINT (HOL.LIST_TO_SET (prog.map Prod.fst)) (sptree.domain cs0) ∧
    HOL.DISJOINT (HOL.LIST_TO_SET (prog.map Prod.fst)) (sptree.domain acc) ∧
    HOL.ALL_DISTINCT (prog.map Prod.fst) →
    ∀ k arity exp md, sptree.lookup k (sptree.fromAList prog) = some (arity,exp,md) →
      ∃ exp2, sptree.lookup k (sptree.fromAList (tick_inline_all limit cs0 prog []).2) = some (arity,exp2,md) ∧
        exp_rel (sptree.union (sptree.fromAList prog) acc) [exp] [exp2] := by
  rintro cs0 prog acc ⟨h1, _, _, h4⟩ k arity exp md h
  rw [_root_.Aux.lookup_fromAList] at h ⊢
  refine _root_.Aux.M11PartG.tick_core limit _ prog cs0
    ((_root_.Aux.ALL_DISTINCT_iff _).mp h4) h1 ?_ k arity exp md h
  intro j v hj
  rw [_root_.Aux.lookup_union, _root_.Aux.lookup_fromAList, hj]

/- HOL4: !prog cs aux.
      subspt cs (md_off (fromAList (REVERSE aux))) /\
      EVERY (\x. ~(FST x IN domain cs)) prog /\
      ALL_DISTINCT (MAP FST prog ++ MAP FST aux) ==>
      subspt (FST (tick_inline_all limit cs prog aux))
             (md_off (fromAList (SND (tick_inline_all limit cs prog aux)))) -/
theorem subspt_tick_inline (limit : Nat) : ∀ prog cs aux,
    sptree.subspt cs (md_off (sptree.fromAList aux.reverse)) ∧
    HOL.EVERY (fun x => ¬ sptree.domain cs x.1) prog ∧
    HOL.ALL_DISTINCT (prog.map Prod.fst ++ aux.map Prod.fst) →
    sptree.subspt (tick_inline_all limit cs prog aux).1
      (md_off (sptree.fromAList (tick_inline_all limit cs prog aux).2)) := by
  rintro prog cs aux ⟨h1, _, h3⟩
  have h3 := (_root_.Aux.ALL_DISTINCT_iff _).mp h3
  rw [List.nodup_append] at h3
  obtain ⟨h4, _, h5⟩ := h3
  rw [_root_.Aux.M11PartG.tick_all_acc]
  apply _root_.Aux.M11PartG.subspt_of_lookup
  intro k v hk
  rw [_root_.Aux.M11PartG.lookup_md_off, _root_.Aux.lookup_fromAList, _root_.Aux.ALOOKUP_append]
  rcases _root_.Aux.M11PartG.tick_all_res limit prog cs h4 k v hk with h | ⟨md, h⟩
  · have := _root_.Aux.subspt_lookup _ _ _ _ h1 h
    rw [_root_.Aux.M11PartG.lookup_md_off, _root_.Aux.lookup_fromAList] at this
    cases hc : HOL.ALOOKUP aux.reverse k with
    | none => rw [hc] at this; cases this
    | some w => rw [hc] at this; simpa using this
  · have hm : k ∈ prog.map Prod.fst := by
      rw [← _root_.Aux.M11PartG.tick_all_names limit prog cs]
      exact List.mem_map.mpr ⟨_, _root_.Aux.ALOOKUP_some_mem _ _ _ h, rfl⟩
    have hn : HOL.ALOOKUP aux.reverse k = none := by
      rw [_root_.Aux.ALOOKUP_none_iff]
      intro hx
      rw [List.map_reverse, List.mem_reverse] at hx
      exact h5 k hm k hx rfl
    rw [hn, h]; rfl

/- HOL4: [HD (let_op [x :bvl$exp])] = let_op [x] -/
theorem HD_let_op (x : bvl.exp) : [HOL.HD (let_op [x])] = let_op [x] := by
  simp [let_op, let_op_one, HOL.HD]

/- HOL4: !(xs :bvl$exp list). LENGTH (let_op xs) = LENGTH xs -/
theorem LENGTH_let_op : ∀ xs : List bvl.exp, (let_op xs).length = xs.length := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [let_op, ih]

/- HOL4: let_state_rel q4 l4 s1 t1 ==>
    case do_app op a s1 of
    | Rerr err => do_app op a t1 = Rerr err
    | Rval (v,s2) => ?t2. let_state_rel q4 l4 s2 t2 /\
                          do_app op a t1 = Rval (v,t2) -/
theorem do_app_lemma_2 {κ φ : Type} (q4 : Prop) (l4 : Nat) (s1 t1 : bvlSem.state κ φ) op a :
    let_state_rel q4 l4 s1 t1 →
    match bvlSem.do_app op a s1 with
    | .Rerr err => bvlSem.do_app op a t1 = .Rerr err
    | .Rval (v,s2) => ∃ t2, let_state_rel q4 l4 s2 t2 ∧ bvlSem.do_app op a t1 = .Rval (v,t2) := by
  intro h
  rw [_root_.Aux.M11PartG.let_state_rel_iff] at h
  cases h1 : bvlSem.do_app op a s1 with
  | Rerr e => exact _root_.Aux.M11PartG.mapRel_app_err h op _ e h1
  | Rval p =>
    obtain ⟨t2, h2, h3⟩ := _root_.Aux.M11PartG.mapRel_app h op _ p.1 p.2 h1
    exact ⟨t2, (_root_.Aux.M11PartG.let_state_rel_iff _ _ _ _).mpr h2, h3⟩

/- HOL4: !es env s1 res t1 s2.
      let_state_rel q4 l4 s1 t1 /\
      evaluate (es,env,s1) = (res,s2) /\ res ≠ Rerr (Rabort Rtype_error) ==>
      ?t2. evaluate (let_op es,env,t1) = (res,t2) /\ let_state_rel q4 l4 s2 t2 -/
theorem evaluate_let_op {κ φ : Type} (q4 : Prop) (l4 : Nat) :
    ∀ es env (s1 : bvlSem.state κ φ) res t1 s2,
    let_state_rel q4 l4 s1 t1 ∧ bvlSem.evaluate (es,env,s1) = (res,s2) ∧ res ≠ .Rerr (.Rabort .Rtype_error) →
    ∃ t2, bvlSem.evaluate (let_op es,env,t1) = (res,t2) ∧ let_state_rel q4 l4 s2 t2 := by
  rintro es env s1 res t1 s2 ⟨h1, h2, h3⟩
  rw [_root_.Aux.M11PartG.let_state_rel_iff] at h1
  obtain ⟨t2, h4, h5⟩ := _root_.Aux.M11PartG.let_sim q4 l4 s1.clock _ es env s1 t1 res s2
    (Nat.le_refl _) (Nat.le_refl _) h1 h2 h3
  rw [_root_.Aux.M11PartG.let_op_eq]
  exact ⟨t2, h4, (_root_.Aux.M11PartG.let_state_rel_iff _ _ _ _).mpr h5⟩

/- HOL4: evaluate ([Call 0 (SOME start) []], [],
             initial_state ffi0 prog co (let_op_cc q4 l4 cc) pe k) = (r, s) /\
   r <> Rerr (Rabort Rtype_error) ⇒
   ∃(s2:('c,'ffi) bvlSem$state).
     evaluate
      ([Call 0 (SOME start) []], [],
        initial_state ffi0 (map (let_opt q4 l4) prog)
          ((I ## MAP (I ## let_opt q4 l4)) o co)
          cc pe k) = (r, s2) ∧
     s2.ffi = s.ffi /\ s.clock = s2.clock -/
theorem let_evaluate_Call {κ φ : Type} (ffi0 : ffi.ffi_state φ) (prog : bvlSem.Code)
    (co : bvlSem.CO κ) (cc : bvlSem.CC κ) q4 l4 pe k start r s :
    bvlSem.evaluate ([.Call 0 (some start) []], [],
      bvlSem.initial_state ffi0 prog co (let_op_cc q4 l4 cc) pe k) = (r,s) ∧
    r ≠ .Rerr (.Rabort .Rtype_error) →
    ∃ s2 : bvlSem.state κ φ,
      bvlSem.evaluate ([.Call 0 (some start) []], [],
        bvlSem.initial_state ffi0 (sptree.map (let_opt q4 l4) prog)
          ((HOL.PAIR_MAP id (List.map (HOL.PAIR_MAP id (let_opt q4 l4)))) ∘ co) cc pe k) = (r,s2) ∧
      s2.ffi = s.ffi ∧ s.clock = s2.clock := by
  rintro ⟨h, hr⟩
  have hm : _root_.Aux.M11PartG.MapRel (_root_.Aux.M11PartG.gLet q4 l4)
      (bvlSem.initial_state ffi0 prog co (let_op_cc q4 l4 cc) pe k)
      (bvlSem.initial_state ffi0 (sptree.map (let_opt q4 l4) prog)
        ((HOL.PAIR_MAP id (List.map (HOL.PAIR_MAP id (let_opt q4 l4)))) ∘ co) cc pe k) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨t2, h4, h5⟩ := _root_.Aux.M11PartG.let_sim q4 l4 _ _ _ _ _ _ _ _
    (Nat.le_refl _) (Nat.le_refl _) hm h hr
  have he : [bvl.exp.Call 0 (some start) []].map let_op_one = [.Call 0 (some start) []] := by
    simp [let_op_one, let_op_list]
  rw [he] at h4
  exact ⟨t2, h4, h5.2.2.2.1, h5.2.2.1.symm⟩

/- HOL4: semantics ffi prog co (let_op_cc q4 l4 cc) pe start <> Fail ==>
    semantics ffi (map (let_opt q4 l4) prog)
                  ((I ## MAP (I ## let_opt q4 l4)) o co) cc pe start =
    semantics (ffi:'b ffi_state) prog co (let_op_cc q4 l4 cc) pe start -/
theorem semantics_let_op {κ φ : Type} (io : ffi.ffi_state φ) (prog : bvlSem.Code)
    (co : bvlSem.CO κ) (cc : bvlSem.CC κ) q4 l4 pe start :
    bvlSem.semantics io prog co (let_op_cc q4 l4 cc) pe start ≠ .Fail →
    bvlSem.semantics io (sptree.map (let_opt q4 l4) prog)
      ((HOL.PAIR_MAP id (List.map (HOL.PAIR_MAP id (let_opt q4 l4)))) ∘ co) cc pe start =
    bvlSem.semantics io prog co (let_op_cc q4 l4 cc) pe start := by
  intro h
  refine _root_.Aux.M11PartG.semantics_congr _ _ _ _ _ _ _ _ _ ?_ h
  intro k r s h1 h2
  obtain ⟨s2, h3, h4, _⟩ := let_evaluate_Call io prog co cc q4 l4 pe k start r s ⟨h1, h2⟩
  exact ⟨s2, h3, h4⟩

/- HOL4: !xs f. map f (fromAList xs) = fromAList (MAP (I ## f) xs) -/
theorem map_fromAList {α β : Type} : ∀ (xs : List (Nat × α)) (f : α → β),
    sptree.map f (sptree.fromAList xs) = sptree.fromAList (xs.map (HOL.PAIR_MAP id f)) :=
  _root_.Aux.M11PartG.map_fromAList

/- HOL4: (state_cc (compile_inc limit o1 o2) cc) =
      (in_cc limit (remove_ticks_cc (let_op_cc o1 o2 cc))) -/
theorem state_cc_compile_inc_eq {α β γ δ ε : Type} (limit : Nat) (o1 : Prop) (o2 : Nat)
    (cc : α → List (Nat × Nat × bvl.exp × δ) → Option (β × γ × ε)) :
    backendProps.state_cc (bvl_inline.compile_inc limit o1 o2) cc =
    in_cc limit (remove_ticks_cc (let_op_cc o1 o2 cc)) := by
  funext csa prog
  obtain ⟨cs, cfg⟩ := csa
  simp only [backendProps.state_cc, bvl_inline.compile_inc, in_cc, remove_ticks_cc, let_op_cc,
    List.map_map]
  generalize hA : cc cfg (List.map (optimise o1 o2) _) = A
  generalize hB : cc cfg (List.map (_ ∘ _) _) = B
  have hAB : A = B := by rw [← hA, ← hB]; rfl
  subst hAB
  cases A <;> rfl

/- HOL4: (state_co (compile_inc limit o1 o2) co) =
      ((I ## MAP (I ## let_opt o1 o2)) o remove_ticks_co ∘ in_co limit co) -/
theorem state_co_compile_inc_eq {α β γ : Type} (limit : Nat) (o1 : Prop) (o2 : Nat)
    (co : α → (HOL.num_map (Nat × bvl.exp) × β) × List (Nat × Nat × bvl.exp × γ)) :
    backendProps.state_co (bvl_inline.compile_inc limit o1 o2) co =
    (HOL.PAIR_MAP id (List.map (HOL.PAIR_MAP id (let_opt o1 o2)))) ∘ remove_ticks_co ∘ in_co limit co := by
  funext n
  simp only [backendProps.state_co, bvl_inline.compile_inc, in_co, remove_ticks_co,
    Function.comp_apply, HOL.PAIR_MAP, List.map_map]
  rfl

/- HOL4: compile_prog limit o1 o2 prog = (s1,prog1) /\
    FST (FST (co 0)) = s1 /\
    ALL_DISTINCT (MAP FST prog) ⇒
    semantics ffi (fromAList prog) co (state_cc (compile_inc limit o1 o2) cc)
      pe start ≠ Fail ⇒
    semantics ffi (fromAList prog1) (state_co (compile_inc limit o1 o2) co) cc
      pe start =
    semantics ffi (fromAList prog) co (state_cc (compile_inc limit o1 o2) cc)
      pe start -/
theorem compile_prog_semantics {κ φ : Type} (limit : Nat) (o1 : Prop) (o2 : Nat)
    (prog : bvlSem.Prog) s1 prog1 (co : bvlSem.CO (HOL.num_map (Nat × bvl.exp) × κ))
    (cc : bvlSem.CC κ) (io : ffi.ffi_state φ) pe start :
    bvl_inline.compile_prog limit o1 o2 prog = (s1,prog1) ∧ (co 0).1.1 = s1 ∧
    HOL.ALL_DISTINCT (prog.map Prod.fst) →
    bvlSem.semantics io (sptree.fromAList prog) co (backendProps.state_cc (bvl_inline.compile_inc limit o1 o2) cc) pe start ≠ .Fail →
    bvlSem.semantics io (sptree.fromAList prog1) (backendProps.state_co (bvl_inline.compile_inc limit o1 o2) co) cc pe start =
    bvlSem.semantics io (sptree.fromAList prog) co (backendProps.state_cc (bvl_inline.compile_inc limit o1 o2) cc) pe start := by
  rintro ⟨h1, h2, h3⟩ hf
  rw [state_cc_compile_inc_eq] at hf ⊢
  rw [state_co_compile_inc_eq]
  have hd := (_root_.Aux.ALL_DISTINCT_iff _).mp h3
  obtain ⟨out, hout⟩ : ∃ out, tick_inline_all limit LN prog [] = out := ⟨_, rfl⟩
  have hnames : out.2.map Prod.fst = prog.map Prod.fst := by
    rw [← hout]; exact _root_.Aux.M11PartG.tick_all_names _ _ _
  have hs1 : out.1 = s1 := by
    have := congrArg Prod.fst h1
    rw [← hout]; exact this
  have hprog1 : prog1 = out.2.map (optimise o1 o2) := by
    have := congrArg Prod.snd h1
    rw [← hout]; exact this.symm
  have hrel (k : Nat) : in_state_rel limit
      (bvlSem.initial_state io (sptree.fromAList prog) co
        (in_cc limit (remove_ticks_cc (let_op_cc o1 o2 cc))) pe k)
      (bvlSem.initial_state io (sptree.fromAList out.2) (in_co limit co)
        (remove_ticks_cc (let_op_cc o1 o2 cc)) pe k) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩
    · show sptree.subspt (co 0).1.1 (md_off (sptree.fromAList out.2))
      rw [h2, ← hs1, ← hout]
      apply subspt_tick_inline limit prog LN []
      refine ⟨by simp [sptree.subspt], ?_, by simpa using h3⟩
      rw [_root_.Aux.EVERY_iff]
      intro x _
      simp [sptree.domain, HOL.EMPTY]
    · funext j
      apply propext
      show sptree.domain (sptree.fromAList out.2) j ↔ sptree.domain (sptree.fromAList prog) j
      rw [_root_.Aux.M11PartG.domain_alist, _root_.Aux.M11PartG.domain_alist, hnames]
    · intro j ar e md hj
      have hj : sptree.lookup j (sptree.fromAList prog) = some (ar,e,md) := hj
      show ∃ e2, sptree.lookup j (sptree.fromAList out.2) = _ ∧ exp_rel (sptree.fromAList prog) _ _
      rw [_root_.Aux.lookup_fromAList] at hj ⊢
      rw [← hout]
      refine _root_.Aux.M11PartG.tick_core limit _ prog LN hd ?_ ?_ j ar e md hj
      · intro k arity v hk
        rw [_root_.Aux.lookup_LN] at hk; cases hk
      · intro k v hk
        rw [_root_.Aux.lookup_fromAList]; exact hk
  have stepA : bvlSem.semantics io (sptree.fromAList out.2) (in_co limit co)
        (remove_ticks_cc (let_op_cc o1 o2 cc)) pe start =
      bvlSem.semantics io (sptree.fromAList prog) co
        (in_cc limit (remove_ticks_cc (let_op_cc o1 o2 cc))) pe start := by
    refine _root_.Aux.M11PartG.semantics_congr _ _ _ _ _ _ _ _ _ ?_ hf
    intro k r s he hr
    obtain ⟨t, g1, g2⟩ := evaluate_inline limit _ _ _ _ _ _ _ ⟨hrel k, exp_rel_refl _ _, he, hr⟩
    exact ⟨t, g1, g2.2.2.2.1⟩
  have stepB := semantics_remove_ticks io (sptree.fromAList out.2) (in_co limit co)
    (let_op_cc o1 o2 cc) pe start
  rw [stepA] at stepB
  have stepC := semantics_let_op io
    (sptree.map (fun (a,e,m) => (a,HOL.HD (remove_ticks [e]),m)) (sptree.fromAList out.2))
    (remove_ticks_co ∘ in_co limit co) cc o1 o2 pe start (by rw [stepB]; exact hf)
  rw [stepB, map_fromAList, map_fromAList] at stepC
  rw [← stepC, hprog1, List.map_map]
  rfl

/- HOL4: !prog. bvl_handleProof$handle_ok (MAP (FST ∘ SND ∘ SND ∘ optimise b i) prog) -/
theorem handle_ok_optimise {α β : Type} (b : Prop) (i : Nat) :
    ∀ prog : List (α × Nat × bvl.exp × β),
    bvl_handleProof.handle_ok (prog.map (fun p => (optimise b i p).2.2.1)) := by
  intro prog
  rw [bvl_handleProof.handle_ok_EVERY, _root_.Aux.EVERY_iff]
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact bvl_handleProof.compile_any_handle_ok

/- HOL4: compile_prog l b i prog = (inlines,prog3) ==>
    bvl_handleProof$handle_ok (MAP (FST o SND o SND) prog3) -/
theorem compile_prog_handle_ok {α : Type} l b i (prog : List (Nat × Nat × bvl.exp × α)) inlines prog3 :
    bvl_inline.compile_prog l b i prog = (inlines,prog3) →
    bvl_handleProof.handle_ok (prog3.map (fun p => p.2.2.1)) := by
  intro h
  have h1 := congrArg Prod.snd h
  have h1 : (tick_compile_prog l LN prog).2.map (optimise b i) = prog3 := h1
  rw [← h1, List.map_map]
  exact handle_ok_optimise b i _

/- HOL4: MAP FST (MAP (optimise x y) z) = MAP FST z -/
theorem MAP_FST_MAP_optimise {α β : Type} x y (z : List (α × Nat × bvl.exp × β)) :
    (z.map (optimise x y)).map Prod.fst = z.map Prod.fst := by
  induction z with
  | nil => rfl
  | cons p z ih => simp [optimise, ih]

/- HOL4: compile_prog l b i prog = (inlines,prog3) ==>
    MAP FST prog3 = MAP FST prog -/
theorem compile_prog_names {α : Type} l b i (prog : List (Nat × Nat × bvl.exp × α)) inlines prog3 :
    bvl_inline.compile_prog l b i prog = (inlines,prog3) → prog3.map Prod.fst = prog.map Prod.fst := by
  intro h
  have hm := MAP_FST_tick_inline_all (α := α) l LN prog
  simp [bvl_inline.compile_prog, bvl_inline.compile_inc] at h
  rw [← h.2]
  simpa [List.map_map, bvl_inline.tick_compile_prog] using hm

/- HOL4: ∀n x y. var_list n x y ⇒ BIGUNION (set (MAP get_code_labels x)) = {} -/
theorem var_list_code_labels_imp {α : Type} : ∀ n x (y : List α), var_list n x y →
    HOL.BIGUNION (HOL.LIST_TO_SET (x.map bvlProps.get_code_labels)) = HOL.EMPTY := by
  intro n x
  induction x generalizing n with
  | nil =>
    intro y h
    funext k
    simp [HOL.BIGUNION, HOL.LIST_TO_SET, HOL.EMPTY]
  | cons e xs ih =>
    intro y h
    cases e with
    | Var m =>
      cases y with
      | nil => simp [var_list] at h
      | cons a ys =>
        have h' := h.2
        have hi := ih (n := n+1) ys h'
        funext k
        have hi' := congrFun hi k
        simp [bvlProps.get_code_labels, bvlProps.Aux.labels, HOL.BIGUNION,
          HOL.LIST_TO_SET, HOL.UNION, HOL.EMPTY] at hi' ⊢
        exact hi'
    | If a b c | Let _ _ | Raise _ | Handle _ _ | Op _ _ | Tick _ | Force _ _ | Call _ _ _ =>
      simp [var_list] at h

/- HOL4: ∀x. BIGUNION (set (MAP get_code_labels (let_op x))) = BIGUNION (set (MAP get_code_labels x)) -/
theorem let_op_code_labels : ∀ x,
    HOL.BIGUNION (HOL.LIST_TO_SET ((let_op x).map bvlProps.get_code_labels)) =
    HOL.BIGUNION (HOL.LIST_TO_SET (x.map bvlProps.get_code_labels)) := by
  intro x
  rw [_root_.Aux.M11PartG.labels_big, _root_.Aux.M11PartG.labels_big,
    _root_.Aux.M11PartG.let_op_eq, ← _root_.Aux.M11PartG.let_op_list_eq]
  funext k
  exact propext (_root_.Aux.M11PartG.let_op_list_labels x k)

/- HOL4: get_code_labels (let_op_sing x) = get_code_labels x -/
theorem let_op_sing_code_labels (x : bvl.exp) :
    bvlProps.get_code_labels (let_op_sing x) = bvlProps.get_code_labels x := by
  funext k
  exact propext (_root_.Aux.M11PartG.let_op_one_labels x k)

/- HOL4: ∀x.
     BIGUNION (set (MAP get_code_labels (remove_ticks x))) =
     BIGUNION (set (MAP get_code_labels x)) -/
theorem remove_ticks_code_labels : ∀ x,
    HOL.BIGUNION (HOL.LIST_TO_SET ((remove_ticks x).map bvlProps.get_code_labels)) =
    HOL.BIGUNION (HOL.LIST_TO_SET (x.map bvlProps.get_code_labels)) := by
  intro x
  rw [_root_.Aux.M11PartG.labels_big, _root_.Aux.M11PartG.labels_big, remove_ticks,
    ← _root_.Aux.M11PartG.remove_ticks_list_eq]
  funext k
  exact propext (_root_.Aux.M11PartG.remove_ticks_list_labels x k)

/- HOL4: ∀x y z.
     get_code_labels (FST (SND (SND (optimise x y z)))) ⊆
     get_code_labels (FST (SND (SND z))) -/
theorem optimise_get_code_labels {α β : Type} : ∀ x y (z : α × Nat × bvl.exp × β),
    HOL.SUBSET (bvlProps.get_code_labels (optimise x y z).2.2.1) (bvlProps.get_code_labels z.2.2.1) := by
  rintro x y ⟨n, a, e, md⟩ k h
  have h : bvlProps.get_code_labels
      (bvl_handle.compile_any x y a (let_op_sing (remove_ticks_sing e))) k := h
  have h1 : bvlProps.get_code_labels (let_op_sing (remove_ticks_sing e)) k := by
    unfold bvl_handle.compile_any at h
    split at h
    · rcases bvl_handleProof.compile_seqs_code_labels _ _ _ k h with h | h
      · exact h
      · cases h
    · exact bvl_handleProof.compile_exp_code_labels _ _ _ k h
  exact (_root_.Aux.M11PartG.remove_ticks_sing_labels e k).mp
    ((_root_.Aux.M11PartG.let_op_one_labels _ k).mp h1)

/- HOL4: !cs xs.
     BIGUNION (set (MAP get_code_labels (tick_inline cs xs))) SUBSET
     BIGUNION (set (MAP get_code_labels xs)) UNION
     BIGUNION (set (MAP (get_code_labels o SND) (toList cs))) -/
theorem tick_inline_code_labels {α : Type} : ∀ (cs : HOL.num_map (α × bvl.exp)) xs,
    HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET ((tick_inline cs xs).map bvlProps.get_code_labels)))
      (HOL.UNION (HOL.BIGUNION (HOL.LIST_TO_SET (xs.map bvlProps.get_code_labels)))
        (HOL.BIGUNION (HOL.LIST_TO_SET ((sptree.toList cs).map (fun p => bvlProps.get_code_labels p.2))))) := by
  intro cs xs k h
  rw [_root_.Aux.M11PartG.labels_big, tick_inline, ← _root_.Aux.M11PartG.tick_inline_list_eq] at h
  rcases _root_.Aux.M11PartG.tick_inline_list_labels cs xs k h with h | h
  · left; rw [_root_.Aux.M11PartG.labels_big]; exact h
  · right; exact (_root_.Aux.M11PartG.csLabels_iff cs k).mpr h

/- HOL4: !limit cs xs aux cs1 xs1.
     tick_inline_all limit cs xs aux = (cs1, xs1)
     ==>
     BIGUNION (set (MAP (get_code_labels o FST o SND o SND) xs1)) SUBSET
     BIGUNION (set (MAP (get_code_labels o FST o SND o SND) xs)) UNION
     BIGUNION (set (MAP (get_code_labels o FST o SND o SND) aux)) UNION
     BIGUNION (set (MAP (get_code_labels o SND) (toList cs))) -/
theorem tick_inline_all_code_labels {α : Type} : ∀ limit cs xs aux cs1 (xs1 : List (Nat × Nat × bvl.exp × α)),
    tick_inline_all limit cs xs aux = (cs1,xs1) →
    HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (xs1.map (fun p => bvlProps.get_code_labels p.2.2.1))))
      (HOL.UNION
        (HOL.UNION (HOL.BIGUNION (HOL.LIST_TO_SET (xs.map (fun p => bvlProps.get_code_labels p.2.2.1))))
          (HOL.BIGUNION (HOL.LIST_TO_SET (aux.map (fun p => bvlProps.get_code_labels p.2.2.1)))))
        (HOL.BIGUNION (HOL.LIST_TO_SET ((sptree.toList cs).map (fun p => bvlProps.get_code_labels p.2))))) := by
  intro limit cs xs aux cs1 xs1 h k hk
  rw [_root_.Aux.M11PartG.tick_all_acc] at h
  cases h
  obtain ⟨p, hp, hk⟩ := (_root_.Aux.M11PartG.progLabels_iff _ _).mp hk
  rcases List.mem_append.mp hp with hp | hp
  · exact Or.inl (Or.inr ((_root_.Aux.M11PartG.progLabels_iff _ _).mpr
      ⟨p, List.mem_reverse.mp hp, hk⟩))
  · rcases _root_.Aux.M11PartG.tick_all_labels limit xs k cs ⟨p, hp, hk⟩ with h | h
    · exact Or.inl (Or.inl ((_root_.Aux.M11PartG.progLabels_iff _ _).mpr h))
    · exact Or.inr ((_root_.Aux.M11PartG.csLabels_iff cs k).mpr h)

/- HOL4: bvl_inline$compile_prog x y z p = (inlines,q) ⇒
   BIGUNION (set (MAP (get_code_labels o FST o SND o SND) q)) ⊆
   BIGUNION (set (MAP (get_code_labels o FST o SND o SND) p)) -/
theorem compile_prog_get_code_labels {α : Type} x y z (p : List (Nat × Nat × bvl.exp × α)) inlines q :
    bvl_inline.compile_prog x y z p = (inlines,q) →
    HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (q.map (fun p => bvlProps.get_code_labels p.2.2.1))))
      (HOL.BIGUNION (HOL.LIST_TO_SET (p.map (fun p => bvlProps.get_code_labels p.2.2.1)))) := by
  intro h k hk
  have h1 := congrArg Prod.snd h
  have h1 : (tick_inline_all x LN p []).2.map (optimise y z) = q := h1
  rw [← h1] at hk
  obtain ⟨r, hr, hk⟩ := (_root_.Aux.M11PartG.progLabels_iff _ _).mp hk
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  have hk := optimise_get_code_labels y z r' k hk
  rcases _root_.Aux.M11PartG.tick_all_labels x p k LN ⟨r', hr', hk⟩ with h | ⟨n, w, h, _⟩
  · exact (_root_.Aux.M11PartG.progLabels_iff _ _).mpr h
  · rw [_root_.Aux.lookup_LN] at h; cases h

end bvl_inlineProof
