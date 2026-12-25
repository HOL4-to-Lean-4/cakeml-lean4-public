import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Compiler.Backend.ClosTicks
import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Compiler.Backend.Semantics.BackendProps

open Classical
noncomputable section
namespace clos_ticksProof
open HOL closLang closSem closProps backend_common backendProps
set_option maxHeartbeats 4000000

/- HOL4: Overload remove_ticks = clos_ticks$remove_ticks -/
abbrev remove_ticks := clos_ticks.remove_ticks
/- HOL4: Definition code_rel_def:
  code_rel e1 e2 <=>
    e2 = remove_ticks e1 -/
def code_rel (x y : List exp) := y = clos_ticks.remove_ticks x
/- HOL4: Definition f_rel_def:
  f_rel (a1, e1) (a2, e2) <=>
     a1 = a2 /\ code_rel [e1] [e2] -/
def f_rel {α : Type} (x y : α × exp) :=
  x.1 = y.1 ∧ code_rel [x.2] [y.2]
mutual
/- HOL4: Inductive v_rel:
  (!i. v_rel (Number i) (Number i)) /\
  (!w. v_rel (Word64 w) (Word64 w)) /\
  (!w. v_rel (ByteVector w) (ByteVector w)) /\
  (!n b. v_rel (RefPtr b n) (RefPtr b n)) /\
  (!tag xs ys.
     LIST_REL v_rel xs ys ==>
       v_rel (Block tag xs) (Block tag ys)) /\
  (!loc args1 args2 env1 env2 num_args e1 e2.
     LIST_REL v_rel env1 env2 /\
     LIST_REL v_rel args1 args2 /\
     code_rel [e1] [e2] ==>
       v_rel (Closure loc args1 env1 num_args e1) (Closure loc args2 env2 num_args e2)) /\
  (!loc args1 args2 env1 env2 k.
     LIST_REL v_rel env1 env2 /\
     LIST_REL v_rel args1 args2 /\
     LIST_REL f_rel funs1 funs2 ==>
       v_rel (Recclosure loc args1 env1 funs1 k) (Recclosure loc args2 env2 funs2 k)) -/
inductive v_rel  : v → v → Prop where
  | num (i) : v_rel (.Number i) (.Number i)
  | word (w) : v_rel (.Word64 w) (.Word64 w)
  | block {xs ys} (t) : Aux.vs xs ys → v_rel (.Block t xs) (.Block t ys)
  | bytes (ws) : v_rel (.ByteVector ws) (.ByteVector ws)
  | ptr (b n) : v_rel (.RefPtr b n) (.RefPtr b n)
  | closure {xs ys es fs x y} (p n) :
      Aux.vs es fs → Aux.vs xs ys → code_rel [x] [y] →
      v_rel (.Closure p xs es n x) (.Closure p ys fs n y)
  | recclosure {xs ys es fs} {u w : List (Nat × exp)} (p i) :
      Aux.vs es fs → Aux.vs xs ys → LIST_REL f_rel u w →
      v_rel (.Recclosure p xs es u i) (.Recclosure p ys fs w i)
/- HOL4: LIST_REL (v_rel) -/
inductive Aux.vs  : List v → List v → Prop where
  | nil : Aux.vs [] []
  | cons {x y xs ys} : v_rel x y → Aux.vs xs ys → Aux.vs (x::xs) (y::ys)
end
/- HOL4: Inductive ref_rel:
  (!bs. ref_rel (ByteArray bs) (ByteArray bs)) /\
  (!xs ys.
    LIST_REL v_rel xs ys ==>
    ref_rel (ValueArray xs) (ValueArray ys)) /\
  (!m v w.
    v_rel v w ==>
    ref_rel (Thunk m v) (Thunk m w)) -/
inductive ref_rel  : ref v → ref v → Prop where
  | bytes (bs) : ref_rel (.ByteArray bs) (.ByteArray bs)
  | array {xs ys} : LIST_REL (v_rel) xs ys → ref_rel (.ValueArray xs) (.ValueArray ys)
  | thunk {x y} (m) : v_rel x y → ref_rel (.Thunk m x) (.Thunk m y)
/- HOL4: Definition FMAP_REL_def:
  FMAP_REL r f1 f2 <=>
    FDOM f1 = FDOM f2 /\
    !k v. FLOOKUP f1 k = SOME v ==>
          ?v2. FLOOKUP f2 k = SOME v2 /\ r v v2 -/
def FMAP_REL {α β γ : Type} (R : β → γ → Prop) (f : fmap α β) (g : fmap α γ) :=
  FDOM f = FDOM g ∧ ∀ k x, FLOOKUP f k = some x → ∃ y, FLOOKUP g k = some y ∧ R x y
/- HOL4: Definition state_rel_def:
  state_rel (s:('c, 'ffi) closSem$state) (t:('c, 'ffi) closSem$state) <=>
    (!n. SND (SND (s.compile_oracle n)) = []) /\
    s.code = FEMPTY /\ t.code = FEMPTY /\
    t.max_app = s.max_app /\ 1 <= s.max_app /\
    t.clock = s.clock /\
    t.ffi = s.ffi /\
    LIST_REL (OPTREL v_rel) s.globals t.globals /\
    FMAP_REL ref_rel s.refs t.refs /\
    s.compile = pure_cc compile_inc t.compile /\
    t.compile_oracle = pure_co compile_inc o s.compile_oracle ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle -/
def state_rel {κ φ : Type} (s t : state κ φ) :=
  (∀ n, (s.compile_oracle n).2.2 = []) ∧ s.code = FEMPTY ∧ t.code = FEMPTY ∧
  t.max_app = s.max_app ∧ 1 ≤ s.max_app ∧ t.clock = s.clock ∧ t.ffi = s.ffi ∧
  LIST_REL (OPTREL v_rel) s.globals t.globals ∧ FMAP_REL ref_rel s.refs t.refs ∧
  s.compile = pure_cc clos_ticks.compile_inc t.compile ∧
  t.compile_oracle = pure_co clos_ticks.compile_inc ∘ s.compile_oracle ∧ t.ptr_eq_oracle = s.ptr_eq_oracle
/- HOL4: Definition mk_Ticks_def:
  (mk_Ticks [] (e : closLang$exp) = e) /\
  (mk_Ticks (t::tr) e = Tick t (mk_Ticks tr e)) -/
def mk_Ticks (ts : List tra) (e : exp) := ts.foldr Tick e

end clos_ticksProof
namespace Aux.M10PartC
open HOL closLang closSem clos_ticks clos_ticksProof backend_common

theorem ticksMap (l : List exp) : clos_ticks.remove_ticks l = l.map clos_ticks.remove_ticks_sing := by
  induction l with
  | nil => rfl
  | cons a l ih => cases l <;> simp_all [clos_ticks.remove_ticks]

theorem ticksFns (l : List (Nat × exp)) :
    clos_ticks.remove_ticks_let l = l.map (fun p => (p.1,clos_ticks.remove_ticks_sing p.2)) :=
  clos_ticks.remove_ticks_sing_eq.2.2 l

theorem ticksAtt (l : List (Nat × exp)) :
    l.attach.map (fun x => x.val.2) = l.map Prod.snd ∧
    l.attach.map (fun x => clos_ticks.remove_ticks_sing x.val.2) =
      l.map (fun x => clos_ticks.remove_ticks_sing x.2) := by
  have map (f : Nat × exp → exp) : (l.attach.map fun z => f z.val) = l.map f := by
    simp
  exact ⟨map Prod.snd,map (fun x => clos_ticks.remove_ticks_sing x.2)⟩

theorem tickBase (x : exp) : ∃ ts e, x = mk_Ticks ts e ∧
    remove_ticks_sing x = remove_ticks_sing e ∧ ∀ t y, e ≠ Tick t y := by
  induction x using (_root_.measure (fun z : exp => sizeOf z)).wf.induction with
  | h x ih =>
    cases x <;> try (refine ⟨[],_,rfl,rfl,?_⟩; simp; done)
    rename_i t y
    obtain ⟨ts,e,he,hm,hn⟩ := ih y (by change sizeOf y < sizeOf (Tick t y); simp; omega)
    exact ⟨t::ts,e,congrArg (Tick t) he,by rw [remove_ticks_sing,hm],hn⟩

theorem tickVs (xs ys : List v) : clos_ticksProof.Aux.vs xs ys ↔ LIST_REL v_rel xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => trivial,fun _ => .nil⟩
    | cons => constructor <;> intro h <;> cases h
  | cons x xs ih =>
    cases ys with
    | nil => constructor <;> intro h <;> cases h
    | cons y ys =>
      constructor
      · intro h; cases h with | cons r s => exact ⟨r,(ih _).mp s⟩
      · intro h; exact .cons h.1 ((ih _).mpr h.2)

theorem tickSimple : closProps.simple_val_rel v_rel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x n; constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .num n
  · intro x p n; constructor
    · intro h; cases h; exact ⟨_,rfl,(tickVs _ _).mp (by assumption)⟩
    · rintro ⟨xs,rfl,h⟩; exact .block n ((tickVs _ _).mpr h)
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

theorem tickRefs {κ φ} {s t : state κ φ} (h : state_rel s t) (k : Nat) :
    OPTREL ref_rel (FLOOKUP s.refs k) (FLOOKUP t.refs k) := by
  have hr := h.2.2.2.2.2.2.2.2.1
  cases e : FLOOKUP s.refs k with
  | none =>
    have hd := congrFun hr.1 k
    unfold FLOOKUP at *
    cases f : t.refs.look k <;> simp_all [FDOM,OPTREL]
  | some x =>
    obtain ⟨y,hy,r⟩ := hr.2 k x e
    rw [hy]; exact r

end Aux.M10PartC
namespace clos_ticksProof
open HOL closLang closSem closProps backend_common backendProps Aux.M10PartC
set_option maxHeartbeats 4000000

open semanticPrimitives (Rval Rerr Rabort Rtimeout_error)
open semanticPrimitivesProps (exc_rel result_rel)
open ffi (Fail)

/- HOL4: !(es:closLang$exp list) xs. xs = remove_ticks es ==> LENGTH es = LENGTH xs -/
theorem remove_ticks_IMP_LENGTH :
    ∀ es xs, xs = remove_ticks es → List.length es = List.length xs := by
  rintro es _ rfl
  exact (clos_ticks.LENGTH_remove_ticks es).symm

/- HOL4: !e. ?e'. remove_ticks [e] = [e'] -/
theorem remove_ticks_SING :
    ∀ e, ∃ e', remove_ticks [e] = [e'] := by
  intro e; exact ⟨_,rfl⟩

/- HOL4: !x. [HD (remove_ticks [x])] = remove_ticks [x] ∧
       LENGTH (remove_ticks [x]) = 1 -/
theorem HD_remove_ticks_SING :
    ∀ x, [HD (remove_ticks [x])] = remove_ticks [x] ∧ List.length (remove_ticks [x]) = 1 := by
  intro x; exact ⟨rfl,rfl⟩

/- HOL4: !xs ys. code_rel xs ys ==> LENGTH xs = LENGTH ys -/
theorem code_rel_IMP_LENGTH :
    ∀ xs ys, code_rel xs ys → List.length xs = List.length ys := by
  exact remove_ticks_IMP_LENGTH

/- HOL4: !es e. remove_ticks (e::es) = HD (remove_ticks [e])::remove_ticks es -/
theorem remove_ticks_CONS :
    ∀ es e, remove_ticks (e::es) = HD (remove_ticks [e])::remove_ticks es := by
  intro es e; cases es <;> rfl

/- HOL4: !x1 x2 xs y1 y2 ys. code_rel (x1::x2::xs) (y1::y2::ys) <=>
                        code_rel [x1] [y1] /\ code_rel (x2::xs) (y2::ys) -/
theorem code_rel_CONS_CONS :
    ∀ x1 x2 xs y1 y2 ys, code_rel (x1::x2::xs) (y1::y2::ys) ↔ code_rel [x1] [y1] ∧ code_rel (x2::xs) (y2::ys) := by
  intros; simp [code_rel, clos_ticks.remove_ticks]

/- HOL4: (v_rel x (Number n) ⇔ x = Number n) ∧ (v_rel x (Block n p) ⇔ ∃xs. x = Block n xs ∧ LIST_REL v_rel xs p) ∧
  (v_rel x (Word64 p) ⇔ x = Word64 p) ∧ (v_rel x (ByteVector p) ⇔ x = ByteVector p) ∧
  (v_rel x (RefPtr b p) ⇔ x = RefPtr b p) ∧
  (v_rel x (Closure x1 x2 x3 x4 x5) ⇔
   ∃args1 env1 e1.
     x = Closure x1 args1 env1 x4 e1 ∧ LIST_REL v_rel env1 x3 ∧ LIST_REL v_rel args1 x2 ∧ code_rel [e1] [x5]) ∧
  (v_rel x (Recclosure y1 y2 y3 y4 y5) ⇔
   ∃funs1 args1 env1.
     x = Recclosure y1 args1 env1 funs1 y5 ∧ LIST_REL v_rel env1 y3 ∧ LIST_REL v_rel args1 y2 ∧ LIST_REL f_rel funs1 y4) ∧
  (v_rel x (Boolv b) ⇔ x = Boolv b) ∧ (v_rel x Unit ⇔ x = Unit) -/
theorem v_rel_simps :
    ∀ x n tag vs w bs b ptr x1 x2 x3 x4 x5 y1 y2 y3 y4 y5,
      (v_rel x (Number n) ↔ x = Number n) ∧ (v_rel x (Block tag vs) ↔ ∃ xs, x = Block tag xs ∧ LIST_REL v_rel xs vs) ∧
      (v_rel x (Word64 w) ↔ x = Word64 w) ∧ (v_rel x (ByteVector bs) ↔ x = ByteVector bs) ∧
      (v_rel x (RefPtr b ptr) ↔ x = RefPtr b ptr) ∧
      (v_rel x (Closure x1 x2 x3 x4 x5) ↔
      ∃ args1 env1 e1,
      x = Closure x1 args1 env1 x4 e1 ∧ LIST_REL v_rel env1 x3 ∧ LIST_REL v_rel args1 x2 ∧ code_rel [e1] [x5]) ∧
      (v_rel x (Recclosure y1 y2 y3 y4 y5) ↔
      ∃ funs1 args1 env1,
      x = Recclosure y1 args1 env1 funs1 y5 ∧ LIST_REL v_rel env1 y3 ∧ LIST_REL v_rel args1 y2 ∧ LIST_REL f_rel funs1 y4) ∧
      (v_rel x (Boolv b) ↔ x = Boolv b) ∧ (v_rel x closSem.Unit ↔ x = closSem.Unit) := by
  intro x n tag vs w bs b ptr x1 x2 x3 x4 x5 y1 y2 y3 y4 y5
  obtain ⟨hn,hb,hw,hs,hp,_⟩ := tickSimple
  refine ⟨hn _ _,hb _ _ _,hw _ _,hs _ _,hp _ _ _,?_,?_,?_,?_⟩
  · constructor
    · intro h; cases h; exact ⟨_,_,_,rfl,(tickVs _ _).mp (by assumption),(tickVs _ _).mp (by assumption),by assumption⟩
    · rintro ⟨args,env,e,rfl,h,k,r⟩
      exact .closure _ _ ((tickVs _ _).mpr h) ((tickVs _ _).mpr k) r
  · constructor
    · intro h; cases h; exact ⟨_,_,_,rfl,(tickVs _ _).mp (by assumption),(tickVs _ _).mp (by assumption),by assumption⟩
    · rintro ⟨fs,args,env,rfl,h,k,r⟩
      exact .recclosure _ _ ((tickVs _ _).mpr h) ((tickVs _ _).mpr k) r
  · simp [Boolv,hb]; cases x <;> simp [LIST_REL] <;> grind [LIST_REL]
  · simp [closSem.Unit,hb]; cases x <;> simp [LIST_REL] <;> grind [LIST_REL]

/- HOL4: !x t e. ~([Tick t e] = remove_ticks [x]) -/
theorem remove_ticks_Tick :
    ∀ x t e, [Tick t e] ≠ remove_ticks [x] := by
  intro x _ _ h
  obtain ⟨ts,y,e,k,hn⟩ := tickBase x
  change [_] = [clos_ticks.remove_ticks_sing x] at h
  rw [k] at h
  cases y <;> simp [clos_ticks.remove_ticks_sing] at h hn

/- HOL4: (!x tr n. [Var tr n] = remove_ticks [x] ==> ?ts. x = mk_Ticks ts (Var tr n)) -/
theorem remove_ticks_Var_IMP_mk_Ticks :
    ∀ x tr n, [Var tr n] = remove_ticks [x] → ∃ ts, x = mk_Ticks ts (Var tr n) := by
  intro x _ _ h
  obtain ⟨ts,y,e,k,hn⟩ := tickBase x
  change [_] = [clos_ticks.remove_ticks_sing x] at h
  rw [k] at h
  cases y <;> simp [clos_ticks.remove_ticks_sing] at h hn
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨ts,e⟩

/- HOL4: !x tr e1' e2' e3'.
      [If tr e1' e2' e3'] = remove_ticks [x] ==>
        ?ts e1 e2 e3. x = mk_Ticks ts (If tr e1 e2 e3) /\
                      e1' = HD (remove_ticks [e1]) /\
                      e2' = HD (remove_ticks [e2]) /\
                      e3' = HD (remove_ticks [e3]) -/
theorem remove_ticks_If_IMP_mk_Ticks :
    ∀ x tr e1' e2' e3',
      [If tr e1' e2' e3'] = remove_ticks [x] →
      ∃ ts e1 e2 e3,
      x = mk_Ticks ts (If tr e1 e2 e3) ∧ e1' = HD (remove_ticks [e1]) ∧ e2' = HD (remove_ticks [e2]) ∧
      e3' = HD (remove_ticks [e3]) := by
  intro x _ _ _ _ h
  obtain ⟨ts,y,e,k,hn⟩ := tickBase x
  change [_] = [clos_ticks.remove_ticks_sing x] at h
  rw [k] at h
  cases y <;> simp [clos_ticks.remove_ticks_sing] at h hn
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  refine ⟨ts,_,_,_,e,?_⟩
  simp [remove_ticks, clos_ticks.remove_ticks_sing_eq.2.1, clos_ticks.remove_ticks_sing_eq.2.2, clos_ticks.remove_ticks_list, HD]

/- HOL4: !x t l e. [Let t l e] = remove_ticks [x] ==>
              (?ts l' e'. x = mk_Ticks ts (Let t l' e') /\
               l = remove_ticks l' /\
               [e] = remove_ticks [e']) -/
theorem remove_ticks_Let_IMP_mk_Ticks :
    ∀ x t l e,
      [Let t l e] = remove_ticks [x] →
      ∃ ts l' e', x = mk_Ticks ts (Let t l' e') ∧ l = remove_ticks l' ∧ [e] = remove_ticks [e'] := by
  intro x _ _ _ h
  obtain ⟨ts,y,e,k,hn⟩ := tickBase x
  change [_] = [clos_ticks.remove_ticks_sing x] at h
  rw [k] at h
  cases y <;> simp [clos_ticks.remove_ticks_sing] at h hn
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨ts,_,_,e,?_⟩
  simp [remove_ticks, clos_ticks.remove_ticks_sing_eq.2.1, clos_ticks.remove_ticks_sing_eq.2.2, clos_ticks.remove_ticks_list, HD]

/- HOL4: !x t e. [Raise t e] = remove_ticks [x] ==>
            (?ts e'. x = mk_Ticks ts (Raise t e') /\ [e] = remove_ticks [e']) -/
theorem remove_ticks_Raise_IMP_mk_Ticks :
    ∀ x t e, [Raise t e] = remove_ticks [x] → ∃ ts e', x = mk_Ticks ts (Raise t e') ∧ [e] = remove_ticks [e'] := by
  intro x _ _ h
  obtain ⟨ts,y,e,k,hn⟩ := tickBase x
  change [_] = [clos_ticks.remove_ticks_sing x] at h
  rw [k] at h
  cases y <;> simp [clos_ticks.remove_ticks_sing] at h hn
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨ts,_,e,?_⟩
  simp [remove_ticks, clos_ticks.remove_ticks_sing_eq.2.1, clos_ticks.remove_ticks_sing_eq.2.2, clos_ticks.remove_ticks_list, HD]

/- HOL4: !x t e1' e2'. [Handle t e1' e2'] = remove_ticks [x] ==>
                  (?ts e1 e2. x = mk_Ticks ts (Handle t e1 e2) /\
                   [e1'] = remove_ticks [e1] /\ [e2'] = remove_ticks [e2]) -/
theorem remove_ticks_Handle_IMP_mk_Ticks :
    ∀ x t e1' e2',
      [Handle t e1' e2'] = remove_ticks [x] →
      ∃ ts e1 e2, x = mk_Ticks ts (Handle t e1 e2) ∧ [e1'] = remove_ticks [e1] ∧ [e2'] = remove_ticks [e2] := by
  intro x _ _ _ h
  obtain ⟨ts,y,e,k,hn⟩ := tickBase x
  change [_] = [clos_ticks.remove_ticks_sing x] at h
  rw [k] at h
  cases y <;> simp [clos_ticks.remove_ticks_sing] at h hn
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨ts,_,_,e,?_⟩
  simp [remove_ticks, clos_ticks.remove_ticks_sing_eq.2.1, clos_ticks.remove_ticks_sing_eq.2.2, clos_ticks.remove_ticks_list, HD]

/- HOL4: !x tr op es'. [Op tr op es'] = remove_ticks [x] ==>
      ?ts es. x = mk_Ticks ts (Op tr op es) /\ es' = remove_ticks es -/
theorem remove_ticks_Op_IMP_mk_Ticks :
    ∀ x tr op es', [Op tr op es'] = remove_ticks [x] → ∃ ts es, x = mk_Ticks ts (Op tr op es) ∧ es' = remove_ticks es := by
  intro x _ _ _ h
  obtain ⟨ts,y,e,k,hn⟩ := tickBase x
  change [_] = [clos_ticks.remove_ticks_sing x] at h
  rw [k] at h
  cases y <;> simp [clos_ticks.remove_ticks_sing] at h hn
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨ts,_,e,?_⟩
  simp [remove_ticks, clos_ticks.remove_ticks_sing_eq.2.1, clos_ticks.remove_ticks_sing_eq.2.2, clos_ticks.remove_ticks_list, HD]

/- HOL4: !x tr loc vsopt num_args e'.
      [Fn tr loc vsopt num_args e'] = remove_ticks [x] ==>
        ?ts e. x = mk_Ticks ts (Fn tr loc vsopt num_args e) /\ [e'] = remove_ticks [e] -/
theorem remove_ticks_Fn_IMP_mk_Ticks :
    ∀ x tr loc vsopt num_args e',
      [Fn tr loc vsopt num_args e'] = remove_ticks [x] →
      ∃ ts e, x = mk_Ticks ts (Fn tr loc vsopt num_args e) ∧ [e'] = remove_ticks [e] := by
  intro x _ _ _ _ _ h
  obtain ⟨ts,y,e,k,hn⟩ := tickBase x
  change [_] = [clos_ticks.remove_ticks_sing x] at h
  rw [k] at h
  cases y <;> simp [clos_ticks.remove_ticks_sing] at h hn
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  refine ⟨ts,_,e,?_⟩
  simp [remove_ticks, clos_ticks.remove_ticks_sing_eq.2.1, clos_ticks.remove_ticks_sing_eq.2.2, clos_ticks.remove_ticks_list, HD]

/- HOL4: !x tr loc vsopt fns' e'.
      [Letrec tr loc vsopt fns' e'] = remove_ticks [x] ==>
        ?ts fns e. x = mk_Ticks ts (Letrec tr loc vsopt fns e) /\
                   e' = HD (remove_ticks [e]) /\
                   fns' = MAP (\(num_args, x). (num_args, HD (remove_ticks [x]))) fns -/
theorem remove_ticks_Letrec_IMP_mk_Ticks :
    ∀ x tr loc vsopt fns' e',
      [Letrec tr loc vsopt fns' e'] = remove_ticks [x] →
      ∃ ts fns e,
      x = mk_Ticks ts (Letrec tr loc vsopt fns e) ∧ e' = HD (remove_ticks [e]) ∧
      fns' = List.map (fun (num_args,x) => (num_args,HD (remove_ticks [x]))) fns := by
  intro x _ _ _ _ _ h
  obtain ⟨ts,y,e,k,hn⟩ := tickBase x
  change [_] = [clos_ticks.remove_ticks_sing x] at h
  rw [k] at h
  cases y <;> simp [clos_ticks.remove_ticks_sing] at h hn
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  refine ⟨ts,_,_,e,?_⟩
  simp [remove_ticks, clos_ticks.remove_ticks_sing_eq.2.1, clos_ticks.remove_ticks_sing_eq.2.2, clos_ticks.remove_ticks_list, HD]

/- HOL4: !x tr loc_opt e1' es'.
      [App tr loc_opt e1' es'] = remove_ticks [x] ==>
        ?ts e1 es. x = mk_Ticks ts (App tr loc_opt e1 es) /\
                   e1' = HD (remove_ticks [e1]) /\
                   es' = remove_ticks es -/
theorem remove_ticks_App_IMP_mk_Ticks :
    ∀ x tr loc_opt e1' es',
      [App tr loc_opt e1' es'] = remove_ticks [x] →
      ∃ ts e1 es, x = mk_Ticks ts (App tr loc_opt e1 es) ∧ e1' = HD (remove_ticks [e1]) ∧ es' = remove_ticks es := by
  intro x _ _ _ _ h
  obtain ⟨ts,y,e,k,hn⟩ := tickBase x
  change [_] = [clos_ticks.remove_ticks_sing x] at h
  rw [k] at h
  cases y <;> simp [clos_ticks.remove_ticks_sing] at h hn
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  refine ⟨ts,_,_,e,?_⟩
  simp [remove_ticks, clos_ticks.remove_ticks_sing_eq.2.1, clos_ticks.remove_ticks_sing_eq.2.2, clos_ticks.remove_ticks_list, HD]

/- HOL4: !x tr ticks' dest es'. [Call tr ticks' dest es'] = remove_ticks [x] ==>
      ticks' = 0 /\
      ?ts ticks es. x = mk_Ticks ts (Call tr ticks dest es) /\
                    es' = remove_ticks es -/
theorem remove_ticks_Call_IMP_mk_Ticks :
    ∀ x tr ticks' dest es',
      [Call tr ticks' dest es'] = remove_ticks [x] →
      ticks' = 0 ∧ ∃ ts ticks es, x = mk_Ticks ts (Call tr ticks dest es) ∧ es' = remove_ticks es := by
  intro x _ _ _ _ h
  obtain ⟨ts,y,e,k,hn⟩ := tickBase x
  change [_] = [clos_ticks.remove_ticks_sing x] at h
  rw [k] at h
  cases y <;> simp [clos_ticks.remove_ticks_sing] at h hn
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  refine ⟨rfl,?_⟩
  refine ⟨ts,_,_,e,?_⟩
  simp [remove_ticks, clos_ticks.remove_ticks_sing_eq.2.1, clos_ticks.remove_ticks_sing_eq.2.2, clos_ticks.remove_ticks_list, HD]

/- HOL4: !tr e. remove_ticks [mk_Ticks tr e] = remove_ticks [e] -/
theorem remove_ticks_mk_Ticks :
    ∀ tr e, remove_ticks [mk_Ticks tr e] = remove_ticks [e] := by
  intro tr e
  induction tr with
  | nil => rfl
  | cons t ts ih => simpa [mk_Ticks,remove_ticks,clos_ticks.remove_ticks,clos_ticks.remove_ticks_sing] using ih

/- HOL4: !tr e env s1.
      evaluate ([mk_Ticks tr e], env, s1) =
        if s1.clock < LENGTH tr then (Rerr (Rabort Rtimeout_error), s1 with clock := 0)
                                else evaluate ([e], env, dec_clock (LENGTH tr) s1) -/
theorem evaluate_mk_Ticks {κ φ : Type} :
    ∀ tr e env (s1 : state κ φ),
      evaluate ([mk_Ticks tr e],env,s1) =
      if s1.clock < List.length tr then (Rerr (Rabort Rtimeout_error),{ s1 with clock := 0 })
      else evaluate ([e],env,dec_clock (List.length tr) s1) := by
  intro tr e env s
  induction tr generalizing s with
  | nil => simp [mk_Ticks,dec_clock]
  | cons t ts ih =>
    change evaluate ([Tick t (mk_Ticks ts e)],env,s) = _
    rw [evaluate,List.length_cons]
    split
    · rename_i h
      rw [if_pos (by omega)]
      simp [← h]
    · rw [ih]
      simp only [dec_clock,Nat.sub_sub,Nat.add_comm 1 ts.length]
      split <;> split <;> first | rfl | omega | (congr 2 <;> omega)

/- HOL4: simple_val_rel v_rel -/
theorem simple_val_rel :
    simple_val_rel v_rel := by
  exact tickSimple

/- HOL4: simple_state_rel v_rel state_rel -/
theorem simple_state_rel {κ φ : Type} :
    simple_state_rel v_rel (@state_rel κ φ) := by
  have back (s t : state κ φ) (k : Nat) (y : ref v)
      (e : FLOOKUP t.refs k = some y) (h : state_rel s t) :
      ∃ x, FLOOKUP s.refs k = some x ∧ ref_rel x y := by
    have r := tickRefs h k
    rw [e] at r
    cases hs : FLOOKUP s.refs k <;> rw [hs] at r
    · contradiction
    · exact ⟨_,rfl,r⟩
  have upd (s t : state κ φ) (p : Nat) (x y : ref v)
      (h : state_rel s t) (r : ref_rel x y) :
      state_rel {s with refs := FUPDATE s.refs (p,x)} {t with refs := FUPDATE t.refs (p,y)} := by
    rcases h with ⟨a,b,c,d,e,f,g,i,⟨hd,hk⟩,j⟩
    refine ⟨a,b,c,d,e,f,g,i,⟨?_,?_⟩,j⟩
    · funext k
      have := congrFun hd k
      simp only [FDOM,FUPDATE] at *
      split <;> simp_all
    · intro k z hz
      simp only [FLOOKUP,FUPDATE] at hz ⊢
      split at hz <;> simp_all [FLOOKUP]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro s t p ⟨e,h⟩
    have r := tickRefs h p
    rw [e] at r
    cases k : FLOOKUP s.refs p <;> rw [k] at r <;> first | rfl | contradiction
  · rintro w t s p ⟨e,h⟩
    obtain ⟨x,hx,r⟩ := back s t p _ e h
    cases r; exact hx
  · rintro w t s p ⟨e,h⟩
    obtain ⟨x,hx,r⟩ := back s t p _ e h
    cases r; exact ⟨_,hx,by assumption⟩
  · rintro m w t s p ⟨e,h⟩
    obtain ⟨x,hx,r⟩ := back s t p _ e h
    cases r; exact ⟨_,hx,by assumption⟩
  · rintro s t ⟨_,_,_,_,_,_,hf,hg,hr,_⟩
    exact ⟨hf.symm,hr.1,hg⟩
  · rintro _ s t ⟨a,b,c,d,e,f,_,r⟩
    exact ⟨a,b,c,d,e,f,rfl,r⟩
  · exact fun bs s t p h => upd s t p _ _ h (.bytes bs)
  · exact fun s t p xs ys h => upd s t p _ _ h.1 (.array h.2)
  · exact fun s t p m x y h => upd s t p _ _ h.1 (.thunk m h.2)
  · rintro s t xs ys ⟨⟨a,b,c,d,e,f,g,_,r⟩,h⟩
    exact ⟨a,b,c,d,e,f,g,h,r⟩
  · rintro s t ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩
    exact h.symm
  · rintro s t pe ⟨a,b,c,d,e,f,g,h,i,j,k,_⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,rfl⟩

/- HOL4: state_rel s t /\ LIST_REL v_rel xs ys ==>
    case do_app opp ys t of
      | Rerr err2 => ?err1. do_app opp xs s = Rerr err1 /\
                            exc_rel v_rel err1 err2
      | Rval (y, t1) => ?x s1. v_rel x y /\ state_rel s1 t1 /\
                               do_app opp xs s = Rval (x, s1) -/
theorem do_app_lemma {κ φ : Type} :
    ∀ (s : state κ φ) t xs ys opp,
      state_rel s t ∧ LIST_REL v_rel xs ys →
      match do_app opp ys t with
      | Rerr err2 => ∃ err1, do_app opp xs s = Rerr err1 ∧
      exc_rel v_rel err1 err2
      | Rval (y, t1) => ∃ x s1, v_rel x y ∧ state_rel s1 t1 ∧
      do_app opp xs s = Rval (x, s1) := by
  intro s t xs ys opp
  exact simple_val_rel_do_app_rev (opp := opp) ⟨tickSimple,simple_state_rel⟩

/- HOL4: state_rel s t /\ LIST_REL v_rel xs ys ==>
    case do_install xs s of
      | (Rerr err1, s1) => ?err2 t1. do_install ys t = (Rerr err2, t1) /\
                            exc_rel v_rel err1 err2 /\ state_rel s1 t1
      | (Rval exps1, s1) => ?exps2 t1. state_rel s1 t1 /\ (~ (exps1 = [])) /\
                               code_rel exps1 exps2 /\
                               do_install ys t = (Rval exps2, t1) -/
theorem do_install_lemma {κ φ : Type} :
    ∀ (s : state κ φ) t xs ys,
      state_rel s t ∧ LIST_REL v_rel xs ys →
      match do_install xs s with
      | (Rerr err1, s1) => ∃ err2 t1, do_install ys t = (Rerr err2, t1) ∧
      exc_rel v_rel err1 err2 ∧ state_rel s1 t1
      | (Rval exps1, s1) => ∃ exps2 t1, state_rel s1 t1 ∧ (¬ (exps1 = [])) ∧
      code_rel exps1 exps2 ∧
      do_install ys t = (Rval exps2, t1) := by
  intro s t xs ys h
  apply simple_val_rel_do_install (vr := v_rel) (sr := state_rel) (cr := code_rel)
    clos_ticks.compile_inc _ h
  refine ⟨tickSimple,simple_state_rel,?_⟩
  rintro x y ⟨a,b,c,d,e,f,g,i,j,k,l,p⟩
  refine ⟨f,k,l,?_,a,?_⟩
  · intro n es res q aux _ hq
    unfold clos_ticks.compile_inc at hq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
    exact ⟨rfl,clos_ticks.LENGTH_remove_ticks _,rfl⟩
  · intro n
    refine ⟨fun m => a (m+1),b,c,d,e,rfl,g,i,j,k,?_,p⟩
    rw [l]; rfl

/- HOL4: !vs env1 env2. LIST_REL v_rel env1 env2 ==>
    case lookup_vars vs env2 of
      | NONE => lookup_vars vs env1 = NONE
      | SOME l2 => ?l1. LIST_REL v_rel l1 l2 /\ lookup_vars vs env1 = SOME l1 -/
theorem lookup_vars_lemma :
    ∀ vs env1 env2,
      LIST_REL v_rel env1 env2 →
      match misc.lookup_vars vs env2 with
      | none => misc.lookup_vars vs env1 = none
      | some l2 => ∃ l1, LIST_REL v_rel l1 l2 ∧ misc.lookup_vars vs env1 = some l1 := by
  intro vs xs ys h
  have len : xs.length = ys.length := by
    induction xs generalizing ys with
    | nil => cases ys <;> first | rfl | contradiction
    | cons x xs ih => cases ys <;> first | contradiction | exact congrArg Nat.succ (ih _ h.2)
  have el (n : Nat) (hn : n < ys.length) : v_rel (EL n xs) (EL n ys) := by
    clear len
    induction n generalizing xs ys with
    | zero => cases xs <;> cases ys <;> first | exact h.1 | contradiction | simp at hn
    | succ n ih =>
      cases xs <;> cases ys <;> first | contradiction | simp at hn | skip
      exact ih _ _ h.2 hn
  induction vs with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons n ns ih =>
    rw [misc.lookup_vars]
    simp only [misc.lookup_vars,LENGTH,len]
    by_cases hn : n < ys.length <;> simp only [hn,if_true,if_false]
    · skip
      cases e : misc.lookup_vars ns ys <;> rw [e] at ih
      · simp [ih]
      · obtain ⟨l,hr,hl⟩ := ih
        simp [hl,LIST_REL,el n hn,hr]

/- HOL4: !s t. state_rel s t ==> s.max_app = t.max_app -/
theorem state_rel_IMP_max_app_EQ {κ φ : Type} :
    ∀ (s : state κ φ) t, state_rel s t → s.max_app = t.max_app := by
  exact fun _ _ h => h.2.2.2.1.symm

/- HOL4: !s t. state_rel s t ==> s.code = FEMPTY /\ t.code = FEMPTY -/
theorem state_rel_IMP_code_FEMPTY {κ φ : Type} :
    ∀ (s : state κ φ) t, state_rel s t → s.code = FEMPTY ∧ t.code = FEMPTY := by
  exact fun _ _ h => ⟨h.2.1,h.2.2.1⟩

/- HOL4: !s t k. state_rel (s with clock := k) (t with clock := k) <=> state_rel s (t with clock := s.clock) -/
theorem state_rel_clock {κ φ : Type} :
    ∀ (s t : state κ φ) k, state_rel ({ s with clock := k }) ({ t with clock := k }) ↔ state_rel s ({ t with clock := s.clock }) := by
  simp [state_rel]

/- HOL4: dest_closure max_app loc_opt f2 xs = SOME x ==>
    (?loc arg_env clo_env num_args e. f2 = Closure loc arg_env clo_env num_args e) \/
    (?loc arg_env clo_env fns i. f2 = Recclosure loc arg_env clo_env fns i) -/
theorem dest_closure_SOME_IMP :
    ∀ max_app loc_opt f2 xs x,
      dest_closure max_app loc_opt f2 xs = some x →
      (∃ loc arg_env clo_env num_args e, f2 = Closure loc arg_env clo_env num_args e) ∨
      ∃ loc arg_env clo_env fns i, f2 = Recclosure loc arg_env clo_env fns i := by
  intro m l f xs r h
  cases f <;> simp [dest_closure] at h ⊢

/- HOL4: v_rel x y ==> v_to_mlstring y = v_to_mlstring x -/
theorem v_rel_IMP_v_to_mlstring :
    ∀ x y,
      v_rel x y → v_to_mlstring y = v_to_mlstring x := by
  intro x y h; cases h <;> rfl

/- HOL4: v_rel x y ==> v_to_words y = v_to_words x -/
theorem v_rel_IMP_v_to_words :
    ∀ x y,
      v_rel x y → v_to_words y = v_to_words x := by
  intro x y h
  exact (simple_val_rel_v_to_words x y ⟨tickSimple,h⟩).symm

/- HOL4: (state_rel s1 s2 ∧ FLOOKUP s1.refs n = r1 ⇒
     ∃r2. FLOOKUP s2.refs n = r2 ∧ OPTREL ref_rel r1 r2) ∧
  (state_rel s1 s2 ∧ FLOOKUP s2.refs n = r2 ⇒
     ∃r1. FLOOKUP s1.refs n = r1 ∧ OPTREL ref_rel r1 r2) -/
theorem state_rel_opt_rel_refs {κ φ : Type} :
    ∀ (s1 : state κ φ) s2 n r1 r2,
      (state_rel s1 s2 ∧ FLOOKUP s1.refs n = r1 →
      ∃ r2, FLOOKUP s2.refs n = r2 ∧ OPTREL ref_rel r1 r2) ∧
      (state_rel s1 s2 ∧ FLOOKUP s2.refs n = r2 →
      ∃ r1, FLOOKUP s1.refs n = r1 ∧ OPTREL ref_rel r1 r2) := by
  intro s t n a b
  constructor <;> rintro ⟨h,rfl⟩ <;> exact ⟨_,rfl,tickRefs h n⟩

/- HOL4: state_rel s t ⇒ s.clock = t.clock -/
theorem state_rel_clock_eqs {κ φ : Type} :
    ∀ (s : state κ φ) t,
      state_rel s t → s.clock = t.clock := by
  exact fun _ _ h => h.2.2.2.2.2.1.symm

/- HOL4: state_rel s1 s2 ⇒ state_rel (dec_clock 1 s1) (dec_clock 1 s2) -/
theorem state_rel_dec_clock {κ φ : Type} :
    ∀ (s1 : state κ φ) s2,
      state_rel s1 s2 → state_rel (dec_clock 1 s1) (dec_clock 1 s2) := by
  intro s t h
  have hc := state_rel_clock_eqs _ _ h
  simp only [state_rel,dec_clock,← hc] at h ⊢
  exact h

/- HOL4: state_rel s1 s2 ∧
  LIST_REL v_rel vs ys ⇒
    (update_thunk [RefPtr v ptr] s2.refs ys = NONE ⇒
       update_thunk [RefPtr v ptr] s1.refs vs = NONE) ∧
    (update_thunk [RefPtr v ptr] s2.refs ys = SOME refs2 ⇒
       ∃refs1. update_thunk [RefPtr v ptr] s1.refs vs = SOME refs1 ∧
               state_rel (s1 with refs := refs1) (s2 with refs := refs2)) -/
theorem rel_update_thunk {κ φ : Type} :
    ∀ (s1 : state κ φ) s2 vs ys v ptr refs2,
      state_rel s1 s2 ∧
      LIST_REL v_rel vs ys →
      (update_thunk [RefPtr v ptr] s2.refs ys = none →
      update_thunk [RefPtr v ptr] s1.refs vs = none) ∧
      (update_thunk [RefPtr v ptr] s2.refs ys = some refs2 →
      ∃ refs1, update_thunk [RefPtr v ptr] s1.refs vs = some refs1 ∧
      state_rel ({ s1 with refs := refs1 }) ({ s2 with refs := refs2 })) := by
  rintro s t xs ys b p rs ⟨h,r⟩
  rcases xs with _|⟨x,_|⟨x',xs⟩⟩ <;> rcases ys with _|⟨y,_|⟨y',ys⟩⟩ <;>
    simp only [LIST_REL, false_and, and_false] at r <;> try contradiction
  all_goals try (simp [update_thunk]; done)
  have ht := Aux.M9PartB.thunkIff tickSimple simple_state_rel h r.1
  by_cases hb : b
  · simp [update_thunk,hb]
  simp only [update_thunk,hb,if_false]
  by_cases hy : dest_thunk [y] t.refs = NotThunk
  · rw [hy,ht.mpr hy]
    have hr := tickRefs h p
    simp only [store_thunk]
    cases hs : FLOOKUP s.refs p <;> cases hu : FLOOKUP t.refs p <;>
      simp only [hs,hu,OPTREL] at hr <;> try contradiction
    · simp
    · cases hr <;> try (simp; done)
      cases ‹ast.thunk_mode› <;> simp
      rintro rfl
      exact simple_state_rel_update_thunks ⟨simple_state_rel,h,r.1⟩
  · have hx := mt ht.mp hy
    cases ex : dest_thunk [x] s.refs <;> cases ey : dest_thunk [y] t.refs <;> simp_all

end clos_ticksProof

namespace Aux.M10PartC
open HOL closLang closSem closProps clos_ticksProof Aux.M9PartB
open semanticPrimitives (result Rval Rerr Rraise Rabort Rtimeout_error Rtype_error)
open semanticPrimitivesProps (exc_rel result_rel)
open clos_ticks (remove_ticks_sing remove_ticks_list remove_ticks_let)
set_option maxHeartbeats 4000000
variable {κ φ : Type}

def tInc (s : state κ φ) (k : Nat) := {s with clock := s.clock + k}

def tSim (p : Nat → result (List v) v × state κ φ) (q : result (List v) v × state κ φ) :=
  ∃ k r u, p k = (r,u) ∧ result_rel (LIST_REL v_rel) v_rel r q.1 ∧ state_rel u q.2

def tEval (xs : List exp) (t : state κ φ) :=
  ∀ {a b s}, LIST_REL v_rel a b → state_rel s t →
    tSim (fun k => evaluate (xs,a,tInc s k)) (evaluate (remove_ticks_list xs,b,t))

def tApp (xs : List v) (t : state κ φ) :=
  ∀ {l x y ys s}, v_rel x y → LIST_REL v_rel xs ys → state_rel s t →
    tSim (fun k => evaluate_app l x xs (tInc s k)) (evaluate_app l y ys t)

theorem tMore {xs a s u r k} (e : evaluate (xs,a,tInc (κ := κ) (φ := φ) s k) = (r,u))
    (h : r ≠ Rerr (Rabort Rtimeout_error)) (n : Nat) :
    evaluate (xs,a,tInc s (k+n)) = (r,tInc u n) := by
  simpa only [tInc,Nat.add_assoc] using evaluate_add_clock _ _ _ _ _ ⟨e,h⟩ n

theorem tCases {xs a s ys b t} (h : tSim (κ := κ) (φ := φ)
    (fun k => evaluate (xs,a,tInc s k)) (evaluate (ys,b,t))) :
    ∃ k u w, state_rel u w ∧ w.clock ≤ t.clock ∧
    ((∃ x y, LIST_REL v_rel x y ∧ LENGTH xs = LENGTH x ∧
      evaluate (ys,b,t) = (Rval y,w) ∧
      ∀ n, evaluate (xs,a,tInc s (k+n)) = (Rval x,tInc u n)) ∨
     ∃ x y, exc_rel v_rel x y ∧ evaluate (ys,b,t) = (Rerr y,w) ∧
       evaluate (xs,a,tInc s k) = (Rerr x,u)) := by
  obtain ⟨k,r,u,e,hr,hu⟩ := h
  generalize eq : evaluate (ys,b,t) = z at hr hu
  obtain ⟨q,w⟩ := z
  refine ⟨k,u,w,hu,evaluate_clock_help.1 (ys,b,t) _ _ eq,?_⟩
  cases r <;> cases q <;> simp only [result_rel] at hr <;> try contradiction
  · exact .inl ⟨_,_,hr,evaluate_IMP_LENGTH e,rfl,tMore e (by simp)⟩
  · exact .inr ⟨_,_,hr,rfl,e⟩

theorem tRev {xs ys} (h : LIST_REL v_rel xs ys) : LIST_REL v_rel (REVERSE xs) (REVERSE ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | exact trivial | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [REVERSE,List.reverse_cons]
      exact lrCat (ih h.2) (show LIST_REL v_rel [x] [y] from ⟨h.1,trivial⟩)

theorem tBool {x y} (h : v_rel x y) (p : Prop) : (Boolv p = x) = (Boolv p = y) := by
  apply propext
  constructor <;> rintro rfl
  · exact ((simple_val_rel_Boolv tickSimple).1 h).symm
  · exact ((simple_val_rel_Boolv tickSimple).2 h).symm

theorem tLen {xs ys} (h : LIST_REL (f_rel (α := Nat)) xs ys) : LENGTH xs = LENGTH ys := by
  induction xs generalizing ys <;> cases ys <;> simp_all [LIST_REL,LENGTH] <;> grind only

theorem tEL {xs ys} {i : Nat} (h : LIST_REL (f_rel (α := Nat)) xs ys) (hi : i < LENGTH ys) :
    f_rel (EL i xs) (EL i ys) := by
  induction xs generalizing ys i <;> cases ys <;> cases i <;>
    simp_all [LIST_REL,LENGTH,EL,TL,HD]

theorem tGen {xs ys fs gs} {l : Option Nat} (h : LIST_REL v_rel xs ys) (r : LIST_REL f_rel fs gs)
    (n : Nat) : LIST_REL v_rel (GENLIST (Recclosure l [] xs fs) n) (GENLIST (Recclosure l [] ys gs) n) := by
  have sn (x : v) (xs : List v) : SNOC x xs = xs ++ [x] := by induction xs <;> simp_all [SNOC]
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [GENLIST,GENLIST,sn,sn]
    exact lrCat ih (And.intro (.recclosure l n ((tickVs _ _).mpr h) .nil r) trivial)

theorem tDest {x y xs ys} (m : Nat) (l : Option Nat) (h : v_rel x y) (r : LIST_REL v_rel xs ys) :
    (dest_closure m l x xs = none ∧ dest_closure m l y ys = none) ∨
    (∃ a b, v_rel a b ∧ dest_closure m l x xs = some (Partial_app a) ∧
      dest_closure m l y ys = some (Partial_app b)) ∨
    (∃ e a b u w, LIST_REL v_rel a b ∧ LIST_REL v_rel u w ∧
      dest_closure m l x xs = some (Full_app e a u) ∧
      dest_closure m l y ys = some (Full_app (remove_ticks_sing e) b w)) := by
  cases h <;> try exact .inl ⟨rfl,rfl⟩
  case closure a b c d e f p n he ha hc =>
    have har := (tickVs _ _).mp ha
    have her := (tickVs _ _).mp he
    simp only [code_rel,clos_ticks.remove_ticks,List.cons.injEq] at hc
    obtain ⟨rfl,_⟩ := hc
    simp only [dest_closure,lrLen har,lrLen r]
    split
    · split
      · exact .inr (.inr ⟨_,_,_,_,_,lrCat (lrCat (tRev (lrTake _ (tRev r))) har) her,
          tRev (lrDrop _ (tRev r)),rfl,rfl⟩)
      · exact .inr (.inl ⟨_,_,.closure p n he ((tickVs _ _).mpr (lrCat r har)) (by rfl),rfl,rfl⟩)
    · exact .inl ⟨rfl,rfl⟩
  case recclosure a b c d fs gs p i he ha hf =>
    have har := (tickVs _ _).mp ha
    have her := (tickVs _ _).mp he
    simp only [dest_closure,lrLen har,lrLen r,tLen hf]
    by_cases hi : LENGTH gs ≤ i
    · simp [hi]
    have hh := tEL hf (Nat.lt_of_not_le hi)
    have en := hh.1
    have ee : (EL i gs).2 = remove_ticks_sing (EL i fs).2 := List.cons.inj hh.2 |>.1
    rw [en,ee]
    split
    · exact .inl ⟨rfl,rfl⟩
    · split
      · exact .inr (.inr ⟨_,_,_,_,_,lrCat (lrCat (lrCat (tRev (lrTake _ (tRev r))) har)
          (tGen her hf _)) her,tRev (lrDrop _ (tRev r)),rfl,rfl⟩)
      · exact .inr (.inl ⟨_,_,.recclosure p i he ((tickVs _ _).mpr (lrCat r har)) hf,rfl,rfl⟩)

theorem tClock {s t : state κ φ} (h : state_rel s t) (n : Nat) :
    state_rel {s with clock := n} {t with clock := n} := by
  rw [state_rel_clock, state_rel_clock_eqs _ _ h]
  exact h

theorem tAppStep (xs : List v) (t : state κ φ)
    (ie : ∀ es (w : state κ φ), w.clock ≤ t.clock ∧
      (w.clock = t.clock → exp3_alt_size es < LENGTH xs) → tEval es w)
    (ia : ∀ ys (w : state κ φ), w.clock ≤ t.clock ∧
      (w.clock = t.clock → LENGTH ys < LENGTH xs) → tApp ys w) : tApp xs t := by
  intro l x y ys s h r hs
  have hm := state_rel_IMP_max_app_EQ _ _ hs
  have hc := state_rel_clock_eqs _ _ hs
  have hl := lrLen r
  cases xs <;> cases ys <;> try contradiction
  case nil.nil =>
    rw [evaluate_app_NIL]
    exact ⟨0,_,_,evaluate_app_NIL,show LIST_REL v_rel [x] [y] from ⟨h,trivial⟩,hs⟩
  rename_i i is j js
  have ap (k : Nat) := evaluate_app_rw (i::is) l x (tInc s k) (by simp)
  have aq := evaluate_app_rw (j::js) l y t (by simp)
  have mm (k : Nat) : (tInc s k).max_app = t.max_app := hm
  have cc (k : Nat) : (tInc s k).clock = t.clock + k := congrArg (· + k) hc
  rcases tDest t.max_app l h r with ⟨hx,hy⟩|⟨a,b,hr,hx,hy⟩|⟨e,a,b,u,w,hr,hw,hx,hy⟩
  · simp only [tSim,ap,aq,mm,hx,hy]
    exact ⟨0,_,_,rfl,rfl,hs⟩
  · simp only [tSim,ap,aq,mm,cc,hx,hy,hl]
    by_cases hd : t.clock < LENGTH (j::js)
    · refine ⟨0,Rerr (Rabort Rtimeout_error),{s with clock := 0},?_,?_,?_⟩ <;>
        simp only [Nat.add_zero,hd,if_true,result_rel,exc_rel]
      all_goals first | rfl | (rw [← hm]; rfl) | exact tClock hs _
    · refine ⟨0,Rval [a],dec_clock (LENGTH (j::js)) s,?_,?_,?_⟩ <;>
        simp only [Nat.add_zero,hd,if_false,result_rel,LIST_REL,dec_clock,hc]
      all_goals first | rfl | (rw [← hc]; rfl) | exact ⟨hr,trivial⟩ | exact tClock hs _
  · have hg := dest_closure_length _ _ _ _ _ _ _ () hx
    have hw' := lrLen hw
    let d := LENGTH (j::js) - LENGTH w
    have hp : 0 < d := by unfold d; omega
    by_cases hd : t.clock < d
    · refine ⟨0,Rerr (Rabort Rtimeout_error),{s with clock := 0},?_,?_,?_⟩ <;>
        simp only [ap,aq,mm,cc,Nat.add_zero,hx,hy,hl,hw',← show d = LENGTH (j::js) - LENGTH w from rfl,hd,if_true,result_rel,exc_rel]
      all_goals first | rfl | (rw [← hm]; rfl) | exact tClock hs _
    have hd' : (dec_clock d t).clock < t.clock := by simp only [dec_clock]; omega
    have hr' : state_rel (dec_clock d s) (dec_clock d t) := by
      simp only [dec_clock,hc]
      exact tClock hs _
    have inc (k : Nat) : dec_clock d (tInc s k) = tInc (dec_clock d s) k := by
      simp only [tInc,dec_clock]
      congr 1
      omega
    have hi (k : Nat) : ¬(tInc s k).clock < d := by simp only [tInc]; omega
    obtain ⟨k,p,q,hpq,hq,⟨vs,ws,r1,len,eq,ep⟩|⟨v,z,r1,eq,ep⟩⟩ :=
      tCases (ie [e] _ ⟨Nat.le_of_lt hd',by omega⟩ hr hr')
    · obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len.symm
      obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp ((lrLen r1).symm.trans len.symm)
      obtain ⟨n,o,f,eo,ro,ho⟩ := ia u q ⟨by omega,by omega⟩ (l := l) r1.1 hw hpq
      refine ⟨k+n,o,f,?_,?_,?_⟩
      all_goals simp only [ap,aq,show (tInc s (k+n)).max_app = t.max_app from hm,
        hx,hy,hl,hw',← show d = LENGTH (j::js) - LENGTH w from rfl,hi,hd,if_false,inc,ep n,
        show remove_ticks_list [e] = [remove_ticks_sing e] from rfl] at eq ⊢
      all_goals try simp only [eq]
      all_goals first | exact eo | exact ro | exact ho
    · refine ⟨k,Rerr v,p,?_,?_,?_⟩
      all_goals simp only [ap,aq,show (tInc s k).max_app = t.max_app from hm,
        hx,hy,hl,hw',← show d = LENGTH (j::js) - LENGTH w from rfl,hi,hd,if_false,inc,ep,
        show remove_ticks_list [e] = [remove_ticks_sing e] from rfl] at eq ⊢
      all_goals try simp only [eq]
      all_goals first | rfl | exact r1 | exact hpq

open misc
open ast (Evaluated NotEvaluated)

theorem tEqCons x y xs env (s : state κ φ) :
    evaluate (x :: y :: xs, env, s) =
    match evaluate ([x], env, s) with
    | (.Rval v1, s1) =>
      match evaluate (y :: xs, env, s1) with
      | (.Rval vs, s2) => (Rval (HD v1 :: vs), s2)
      | res => res
    | res => res := by
  rw [evaluate]
  grind (splits := 30) only [fix_clock_evaluate]

theorem tEqIf tr x1 x2 x3 env (s : state κ φ) :
    evaluate ([.If tr x1 x2 x3], env, s) =
    match evaluate ([x1], env, s) with
    | (.Rval vs, s1) =>
      if Boolv True = HD vs then evaluate ([x2], env, s1) else
      if Boolv False = HD vs then evaluate ([x3], env, s1) else
        (Rerr (Rabort Rtype_error), s1)
    | res => res := by
  rw [evaluate]
  grind (splits := 30) only [fix_clock_evaluate]

theorem tEqLet tr xs x2 env (s : state κ φ) :
    evaluate ([.Let tr xs x2], env, s) =
    match evaluate (xs, env, s) with
    | (.Rval vs, s1) => evaluate ([x2], vs ++ env, s1)
    | res => res := by
  rw [evaluate]
  grind (splits := 30) only [fix_clock_evaluate]

theorem tEqHandle tr x1 x2 env (s1 : state κ φ) :
    evaluate ([.Handle tr x1 x2], env, s1) =
    match evaluate ([x1], env, s1) with
    | (.Rerr (.Rraise x), s) => evaluate ([x2], x :: env, s)
    | res => res := by
  rw [evaluate]
  grind (splits := 30) only [fix_clock_evaluate]

theorem tEqOp tr op xs env (s : state κ φ) :
    evaluate ([.Op tr op xs], env, s) =
    match evaluate (xs, env, s) with
    | (.Rval vs, s) =>
      if op = Install then
        match do_install (REVERSE vs) s with
        | (.Rval es, s) =>
          match evaluate (es, [], s) with
          | (.Rval vs, s) => (Rval [LAST vs], s)
          | res => res
        | (.Rerr err, s) => (Rerr err, s)
      else if op = ThunkOp ast.ForceThunk then
        match dest_thunk vs s.refs with
        | .BadRef => (Rerr (Rabort Rtype_error), s)
        | .NotThunk => (Rerr (Rabort Rtype_error), s)
        | .IsThunk .Evaluated x => (Rval [x], s)
        | .IsThunk .NotEvaluated f =>
          match evaluate ([AppUnit (closLang.Var .None 0)], [f], s) with
          | (.Rval vs2, s) =>
            match update_thunk vs s.refs vs2 with
            | none => (Rerr (Rabort Rtype_error), s)
            | some refs => (Rval vs2, { s with refs := refs })
          | (.Rerr e, s) => (Rerr e, s)
      else
        match do_app op (REVERSE vs) s with
        | .Rerr err => (Rerr err, s)
        | .Rval (x, s) => (Rval [x], s)
    | res => res := by
  rw [evaluate]
  grind (splits := 30) only [fix_clock_evaluate]

theorem tEqApp tr loc_opt x1 args env (s : state κ φ) :
    evaluate ([.App tr loc_opt x1 args], env, s) =
    if LENGTH args > 0 then
      match evaluate (args, env, s) with
      | (.Rval y2, s1) =>
        match evaluate ([x1], env, s1) with
        | (.Rval y1, s2) => evaluate_app loc_opt (HD y1) y2 s2
        | res => res
      | res => res
    else (Rerr (Rabort Rtype_error), s) := by
  rw [evaluate]
  grind (splits := 30) only [fix_clock_evaluate]

theorem tEqCall tr ticks dest xs env (s1 : state κ φ) :
    evaluate ([.Call tr ticks dest xs], env, s1) =
    match evaluate (xs, env, s1) with
    | (.Rval vs, s) =>
      match find_code dest vs s.code with
      | none => (Rerr (Rabort Rtype_error), s)
      | some (args, e) =>
        if s.clock < ticks + 1 then (Rerr (Rabort Rtimeout_error), { s with clock := 0 }) else
          evaluate ([e], args, dec_clock (ticks + 1) s)
    | res => res := by
  rw [evaluate]
  grind (splits := 30) only [fix_clock_evaluate]

theorem tOne {vs ws : List v} (len : 1 = LENGTH vs) (r : LIST_REL v_rel vs ws) :
    v_rel (HD vs) (HD ws) := by
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len.symm
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp ((lrLen r).symm.trans len.symm)
  exact r.1

theorem tFnRel (fs : List (Nat × exp)) :
    LIST_REL f_rel fs (remove_ticks_let fs) := by
  induction fs with
  | nil => trivial
  | cons p fs ih => cases p; rw [remove_ticks_let]; exact ⟨⟨rfl,rfl⟩,ih⟩

theorem tAll (fs : List (Nat × exp)) (m : Nat) :
    EVERY (fun p : Nat × exp => p.1 ≤ m ∧ p.1 ≠ 0) (remove_ticks_let fs) =
    EVERY (fun p : Nat × exp => p.1 ≤ m ∧ p.1 ≠ 0) fs := by
  induction fs with
  | nil => rfl
  | cons p fs ih => cases p; simp only [remove_ticks_let,EVERY,ih]

def tInd (t : state κ φ) (xs : List exp) :=
  ∀ es (w : state κ φ), w.clock ≤ t.clock ∧
    (w.clock = t.clock → exp3_alt_size es < exp3_alt_size xs) → tEval es w

theorem tZero (s : state κ φ) : tInc s 0 = s := rfl


theorem tThunk {xs ys} {s t : state κ φ} (h : state_rel s t) (r : LIST_REL v_rel xs ys) :
    (dest_thunk xs s.refs = NotThunk ∧ dest_thunk ys t.refs = NotThunk) ∨
    (dest_thunk xs s.refs = BadRef ∧ dest_thunk ys t.refs = BadRef) ∨
    ∃ b p m x y, xs = [RefPtr b p] ∧ ys = [RefPtr b p] ∧
      dest_thunk xs s.refs = IsThunk m x ∧ dest_thunk ys t.refs = IsThunk m y ∧ v_rel x y := by
  rcases xs with _|⟨x,_|⟨x',xs⟩⟩ <;> rcases ys with _|⟨y,_|⟨y',ys⟩⟩ <;>
    simp only [LIST_REL, and_false] at r <;> try contradiction
  · exact .inl ⟨rfl,rfl⟩
  · cases r.1 <;> try exact .inl ⟨rfl,rfl⟩
    rename_i b p
    have hr := tickRefs h p
    cases ex : FLOOKUP s.refs p <;> cases ey : FLOOKUP t.refs p <;>
      simp only [ex,ey,OPTREL] at hr <;> try contradiction
    · simp [dest_thunk,ex,ey]
    · cases hr <;> try (simp [dest_thunk,ex,ey]; done)
      rename_i x y m hv
      cases m <;> by_cases hb : b <;> simp [dest_thunk,ex,ey,hb]
      all_goals exact ⟨⟨b,hb⟩,_,_,⟨rfl,rfl⟩,_,⟨rfl,rfl⟩,hv⟩
  · cases r.1 <;> exact .inl ⟨rfl,rfl⟩


theorem tStep (xs : List exp) (t : state κ φ)
    (ie : tInd t xs)
    (ia : ∀ ys (w : state κ φ), w.clock ≤ t.clock ∧
      (w.clock = t.clock → LENGTH ys < exp3_alt_size xs) → tApp ys w) : tEval xs t := by
  intro a b s h hs
  have hm (k : Nat) : (tInc s k).max_app = t.max_app := state_rel_IMP_max_app_EQ s t hs
  rcases xs with _|⟨e,_|⟨f,fs⟩⟩
  · simp only [remove_ticks_list,evaluate]
    exact ⟨0,_,_,rfl,trivial,hs⟩
  case cons.cons =>
    obtain ⟨k,u,w,hr,hw,⟨x,y,r,len,ey,ex⟩|⟨x,y,r,ey,ex⟩⟩ :=
      tCases (ie [e] t ⟨by omega,by simp only [exp3_alt_size]; omega⟩ h hs)
    · obtain ⟨n,p,q,hp,hq,⟨v,z,rv,lv,ez,ev⟩|⟨v,z,rv,ez,ev⟩⟩ :=
        tCases (ie (f::fs) w ⟨hw,by simp only [exp3_alt_size]; omega⟩ h hr)
      · refine ⟨k+(n+0),Rval (HD x :: v),p,?_,?_,?_⟩ <;>
          simp only [remove_ticks_list] at ey ez ⊢
        all_goals simp only [tEqCons,ex (n+0),ey,ez,ev 0]
        all_goals first | rfl | exact hp | exact (show LIST_REL v_rel (HD x::v) (HD y::z) from ⟨tOne len r,rv⟩)
      · refine ⟨k+n,Rerr v,p,?_,?_,?_⟩ <;>
          simp only [remove_ticks_list] at ey ez ⊢
        all_goals simp only [tEqCons,ex n,ey,ez,ev]
        all_goals first | rfl | exact hp | exact rv
    · refine ⟨k,Rerr x,u,?_,?_,?_⟩ <;> simp only [remove_ticks_list] at ey ⊢
      all_goals simp only [tEqCons,ex,ey]
      all_goals first | rfl | exact hr | exact r
  cases e with
  | Var tr i =>
    simp only [tSim,remove_ticks_list,remove_ticks_sing,evaluate,lrLen h]
    split
    · rename_i hi
      exact ⟨0,_,_,rfl,show LIST_REL v_rel [EL i a] [EL i b] from ⟨lrEl h hi,trivial⟩,hs⟩
    · exact ⟨0,_,_,rfl,rfl,hs⟩
  | Tick tr e =>
    obtain ⟨k,o,p,eo,ro,ho⟩ := ie [e] t ⟨by omega,by simp only [exp3_alt_size,exp_alt_size]; omega⟩ h hs
    refine ⟨k+1,o,p,?_,?_,?_⟩
    · simp only [evaluate]
      have hd : dec_clock 1 (tInc s (k+1)) = tInc s k := by simp [dec_clock,tInc]
      rw [if_neg (by simp [tInc]),hd]
      exact eo
    · exact ro
    · exact ho
  | Fn tr l opt n e =>
    have ok {vs ws} (hr : LIST_REL v_rel vs ws) :
        LIST_REL v_rel [Closure l [] vs n e] [Closure l [] ws n (remove_ticks_sing e)] :=
      ⟨.closure l n ((tickVs _ _).mpr hr) .nil rfl,trivial⟩
    cases opt <;> simp only [tSim,remove_ticks_list,remove_ticks_sing,evaluate,hm] <;> split
    · exact ⟨0,_,_,rfl,ok h,hs⟩
    · exact ⟨0,_,_,rfl,rfl,hs⟩
    · rename_i ns _
      have hr := lookup_vars_lemma ns _ _ h
      cases ey : lookup_vars ns b <;> rw [ey] at hr
      · simp only [hr]
        exact ⟨0,_,_,rfl,rfl,hs⟩
      · obtain ⟨v,r,ex⟩ := hr
        simp only [ex]
        exact ⟨0,_,_,rfl,ok r,hs⟩
    · exact ⟨0,_,_,rfl,rfl,hs⟩
  | Letrec tr l opt fs e =>
    have hf := tFnRel fs
    have ok {vs ws} (hr : LIST_REL v_rel vs ws) :
        tSim (fun k => evaluate ([e], GENLIST (Recclosure l [] vs fs) (LENGTH fs) ++ a,tInc s k))
          (evaluate ([remove_ticks_sing e], GENLIST (Recclosure l [] ws (remove_ticks_let fs))
            (LENGTH (remove_ticks_let fs)) ++ b,t)) := by
      rw [tLen hf]
      exact ie [e] t ⟨by omega,by simp only [exp3_alt_size,exp_alt_size]; omega⟩
        (lrCat (tGen hr hf _) h) hs
    simp only [remove_ticks_list,remove_ticks_sing,evaluate,hm,tAll]
    by_cases hy : EVERY (fun p : Nat × exp => p.1 ≤ t.max_app ∧ p.1 ≠ 0) fs
    · simp only [hy,if_true]
      cases opt with
      | none => exact ok h
      | some ns =>
        have hr := lookup_vars_lemma ns _ _ h
        cases ey : lookup_vars ns b <;> rw [ey] at hr
        · simp only [hr,ey,OPTION_MAP]
          exact ⟨0,_,_,rfl,rfl,hs⟩
        · obtain ⟨v,r,ex⟩ := hr
          simp only [ex,ey,OPTION_MAP]
          exact ok r
    · simp only [hy,if_false]
      exact ⟨0,_,_,rfl,rfl,hs⟩
  | Let tr es e =>
    obtain ⟨k,u,w,hr,hw,⟨x,y,r,len,ey,ex⟩|⟨x,y,r,ey,ex⟩⟩ :=
      tCases (ie es t ⟨by omega,by simp only [exp3_alt_size,exp_alt_size]; omega⟩ h hs)
    all_goals simp only [remove_ticks_list,remove_ticks_sing,tEqLet] at ey ⊢
    all_goals try simp only [ey]
    · obtain ⟨n,o,p,eo,ro,ho⟩ := ie [e] w ⟨hw,by simp only [exp3_alt_size,exp_alt_size]; omega⟩ (lrCat r h) hr
      refine ⟨k+n,o,p,?_,ro,ho⟩
      simp only [ex n]
      exact eo
    · exact ⟨k,Rerr x,u,by simp only [ex],r,hr⟩
  | Raise tr e =>
    obtain ⟨k,u,w,hr,hw,⟨x,y,r,len,ey,ex⟩|⟨x,y,r,ey,ex⟩⟩ :=
      tCases (ie [e] t ⟨by omega,by simp only [exp3_alt_size,exp_alt_size]; omega⟩ h hs)
    all_goals simp only [remove_ticks_list,remove_ticks_sing,evaluate] at ey ⊢
    all_goals try simp only [ey]
    · refine ⟨k+0,Rerr (Rraise (HD x)),u,?_,tOne len r,hr⟩
      simp only [ex 0]; rfl
    · exact ⟨k,Rerr x,u,by simp only [ex],r,hr⟩
  | If tr e f g =>
    obtain ⟨k,u,w,hr,hw,⟨x,y,r,len,ey,ex⟩|⟨x,y,r,ey,ex⟩⟩ :=
      tCases (ie [e] t ⟨by omega,by simp only [exp3_alt_size,exp_alt_size]; omega⟩ h hs)
    all_goals simp only [remove_ticks_list,remove_ticks_sing,tEqIf] at ey ⊢
    all_goals try simp only [ey]
    · have hb := tBool (tOne len r)
      by_cases ht : Boolv True = HD y
      · obtain ⟨n,o,p,eo,ro,ho⟩ := ie [f] w ⟨hw,by simp only [exp3_alt_size,exp_alt_size]; omega⟩ h hr
        simp only [if_pos ht]
        refine ⟨k+n,o,p,?_,ro,ho⟩
        simp only [ex n,hb]
        simp only [if_pos ht]
        exact eo
      by_cases hf : Boolv False = HD y
      · obtain ⟨n,o,p,eo,ro,ho⟩ := ie [g] w ⟨hw,by simp only [exp3_alt_size,exp_alt_size]; omega⟩ h hr
        simp only [if_neg ht,if_pos hf]
        refine ⟨k+n,o,p,?_,ro,ho⟩
        simp only [ex n,hb]
        simp only [if_neg ht,if_pos hf]
        exact eo
      simp only [ht,hf,if_false]
      refine ⟨k+0,Rerr (Rabort Rtype_error),u,?_,rfl,hr⟩
      simp only [ex 0,hb,ht,hf,if_false]; rfl
    · exact ⟨k,Rerr x,u,by simp only [ex],r,hr⟩
  | Call tr ticks dest es =>
    obtain ⟨k,u,w,hr,hw,⟨x,y,r,len,ey,ex⟩|⟨x,y,r,ey,ex⟩⟩ :=
      tCases (ie es t ⟨by omega,by simp only [exp3_alt_size,exp_alt_size]; omega⟩ h hs)
    all_goals simp only [remove_ticks_list,remove_ticks_sing,tEqCall] at ey ⊢
    all_goals try simp only [ey]
    · obtain ⟨h1,h2⟩ := state_rel_IMP_code_FEMPTY _ _ hr
      refine ⟨k+0,Rerr (Rabort Rtype_error),u,?_,?_,?_⟩ <;>
        simp only [ex 0,tZero,find_code,h1,h2,FLOOKUP,FEMPTY]
      all_goals first | rfl | exact hr
    · exact ⟨k,Rerr x,u,by simp only [ex],r,hr⟩
  | Handle tr e f =>
    obtain ⟨k,u,w,hr,hw,⟨x,y,r,len,ey,ex⟩|⟨x,y,r,ey,ex⟩⟩ :=
      tCases (ie [e] t ⟨by omega,by simp only [exp3_alt_size,exp_alt_size]; omega⟩ h hs)
    all_goals simp only [remove_ticks_list,remove_ticks_sing,tEqHandle] at ey ⊢
    all_goals try simp only [ey]
    · refine ⟨k+0,Rval x,u,?_,r,hr⟩
      simp only [ex 0]; rfl
    · cases x <;> cases y <;> simp only [exc_rel] at r <;> try contradiction
      · rename_i v z
        obtain ⟨n,o,p,eo,ro,ho⟩ := ie [f] w ⟨hw,by simp only [exp3_alt_size,exp_alt_size]; omega⟩
          (show LIST_REL v_rel (v::a) (z::b) from ⟨r,h⟩) hr
        refine ⟨k+n,o,p,?_,ro,ho⟩
        simp only [tMore ex (by simp) n]
        exact eo
      · rename_i v z
        exact ⟨k,Rerr (Rabort v),u,by simp only [ex],r,hr⟩
  | App tr l e es =>
    have harg : LENGTH (remove_ticks_list es) = LENGTH es := by
      rw [← clos_ticks.remove_ticks_sing_eq.2.1]
      exact clos_ticks.LENGTH_remove_ticks es
    by_cases hpos : LENGTH es > 0
    case neg =>
      simp only [remove_ticks_list,remove_ticks_sing,tEqApp,harg,hpos,if_false]
      exact ⟨0,_,_,rfl,rfl,hs⟩
    obtain ⟨k,u,w,hr,hw,⟨x,y,r,len,ey,ex⟩|⟨x,y,r,ey,ex⟩⟩ :=
      tCases (ie es t ⟨by omega,by simp only [exp3_alt_size,exp_alt_size]; omega⟩ h hs)
    all_goals simp only [remove_ticks_list,remove_ticks_sing,tEqApp,harg,hpos,if_true] at ey ⊢
    all_goals try simp only [ey]
    · obtain ⟨n,p,q,hp,hq,⟨v,z,rv,lv,ez,ev⟩|⟨v,z,rv,ez,ev⟩⟩ :=
        tCases (ie [e] w ⟨hw,by simp only [exp3_alt_size,exp_alt_size]; omega⟩ h hr)
      · have hsize : LENGTH es ≤ exp3_alt_size es := by
          suffices ∀ es, LENGTH es ≤ exp3_alt_size es from this es
          intro es
          induction es <;> simp only [LENGTH,List.length_cons,List.length_nil,exp3_alt_size] at * <;> omega
        obtain ⟨d,o,f,eo,ro,ho⟩ := ia x q ⟨by omega,by simp only [exp3_alt_size,exp_alt_size]; omega⟩
          (l := l) (tOne lv rv) r hp
        refine ⟨k+(n+d),o,f,?_,?_,?_⟩
        all_goals simp only [remove_ticks_list] at ez
        all_goals simp only [ex (n+d),ev d,ez]
        all_goals first | exact eo | exact ro | exact ho
      · refine ⟨k+n,Rerr v,p,?_,?_,?_⟩
        all_goals simp only [remove_ticks_list] at ez
        all_goals simp only [ex n,ev,ez]
        all_goals first | rfl | exact rv | exact hp
    · exact ⟨k,Rerr x,u,by simp only [ex],r,hr⟩
  | Op tr op es =>
    obtain ⟨k,u,w,hr,hw,⟨x,y,r,len,ey,ex⟩|⟨x,y,r,ey,ex⟩⟩ :=
      tCases (ie es t ⟨by omega,by simp only [exp3_alt_size,exp_alt_size]; omega⟩ h hs)
    all_goals simp only [remove_ticks_list,remove_ticks_sing,tEqOp,ey]
    case inr => exact ⟨k,Rerr x,u,by simp only [ex],r,hr⟩
    by_cases hi : op = Install
    · have hd := do_install_lemma u w _ _ ⟨hr,tRev r⟩
      generalize ed : do_install (REVERSE x) u = z at hd
      rcases z with ⟨fs|err,p⟩
      · obtain ⟨gs,q,hp,hf,hg,eg⟩ := hd
        obtain ⟨hp1,hp2⟩ := do_install_clock eg
        have he : gs = remove_ticks_list fs := hg.trans (clos_ticks.remove_ticks_sing_eq.2.1 _)
        rw [he] at eg
        have ed' (n : Nat) : do_install (REVERSE x) (tInc u n) = (Rval fs,tInc p n) :=
          do_install_add_to_clock ed
        obtain ⟨n,i,j,hj,_,⟨v,z,rv,lv,ez,ev⟩|⟨v,z,rv,ez,ev⟩⟩ :=
          tCases (ie fs q ⟨by omega,by omega⟩ (show LIST_REL v_rel [] [] from trivial) hp)
        · have hn : v ≠ [] := by
            intro he
            subst v
            exact hf (List.length_eq_zero_iff.mp lv)
          refine ⟨k+(n+0),Rval [LAST v],i,?_,?_,?_⟩ <;>
            simp only [ex (n+0),if_pos hi,ed' (n+0),ev 0,eg,ez]
          all_goals first | rfl | exact hj | exact (show LIST_REL v_rel [LAST v] [LAST z] from ⟨LIST_REL_LAST _ ⟨rv,hn⟩,trivial⟩)
        · refine ⟨k+n,Rerr v,i,?_,?_,?_⟩ <;>
            simp only [ex n,if_pos hi,ed' n,ev,eg,ez]
          all_goals first | rfl | exact rv | exact hj
      · obtain ⟨err',q,eg,rv,hp⟩ := hd
        refine ⟨k+0,Rerr err,p,?_,?_,?_⟩ <;> simp only [ex 0,tZero,if_pos hi,ed,eg]
        all_goals first | rfl | exact rv | exact hp
    by_cases ht : op = ThunkOp ast.ForceThunk
    · subst op
      rcases tThunk hr r with ⟨hx,hy⟩|⟨hx,hy⟩|⟨b',ptr,m,v,z,ax,ay,hx,hy,hv⟩
      · refine ⟨k+0,Rerr (Rabort Rtype_error),u,?_,?_,?_⟩ <;> simp only [ex 0,tZero,if_neg hi,if_true,hx,hy]
        all_goals first | rfl | exact hr
      · refine ⟨k+0,Rerr (Rabort Rtype_error),u,?_,?_,?_⟩ <;> simp only [ex 0,tZero,if_neg hi,if_true,hx,hy]
        all_goals first | rfl | exact hr
      cases m
      · refine ⟨k+0,Rval [v],u,?_,?_,?_⟩ <;> simp only [ex 0,tZero,if_neg hi,if_true,hx,hy]
        all_goals first | rfl | exact hr | exact (show LIST_REL v_rel [v] [z] from ⟨hv,trivial⟩)
      have hx' (n : Nat) : dest_thunk x (tInc u n).refs = IsThunk NotEvaluated v := hx
      obtain ⟨n,p,q,hp,hq,⟨vs,ws,rv,lv,ez,ev⟩|⟨vs,ws,rv,ez,ev⟩⟩ :=
        tCases (ie [AppUnit (closLang.Var .None 0)] w ⟨hw,by
          have hsz := closSem.Aux.force_size
          simp only [exp3_alt_size,exp_alt_size,if_true] at hsz ⊢
          omega⟩ (show LIST_REL v_rel [v] [z] from ⟨hv,trivial⟩) hr)
      all_goals change evaluate ([AppUnit (closLang.Var .None 0)],[z],w) = _ at ez
      · cases hu : update_thunk y q.refs ws with
        | none =>
          have hu' : update_thunk x p.refs vs = none := by
            rw [ax]; rw [ay] at hu
            exact (rel_update_thunk p q vs ws b' ptr p.refs ⟨hp,rv⟩).1 hu
          refine ⟨k+(n+0),Rerr (Rabort Rtype_error),p,?_,?_,?_⟩ <;>
            simp only [ex (n+0),if_neg hi,if_true,hx',hy,ez,ev 0,tZero,hu,hu']
          all_goals first | rfl | exact hp
        | some rs =>
          have hu' : ∃ rs', update_thunk x p.refs vs = some rs' ∧
              state_rel {p with refs := rs'} {q with refs := rs} := by
            rw [ax]; rw [ay] at hu
            exact (rel_update_thunk p q vs ws b' ptr rs ⟨hp,rv⟩).2 hu
          obtain ⟨rs',he,hs'⟩ := hu'
          refine ⟨k+(n+0),Rval vs,{p with refs := rs'},?_,?_,?_⟩ <;>
            simp only [ex (n+0),if_neg hi,if_true,hx',hy,ez,ev 0,tZero,hu,he]
          all_goals first | rfl | exact rv | exact hs'
      · refine ⟨k+n,Rerr vs,p,?_,?_,?_⟩ <;> simp only [ex n,if_neg hi,if_true,hx',hy,ez,ev]
        all_goals first | rfl | exact rv | exact hp
    · have hd := do_app_lemma u w _ _ op ⟨hr,tRev r⟩
      generalize ed : do_app op (REVERSE y) w = z at hd
      rcases z with ⟨z,q⟩|err
      · obtain ⟨v,p,rv,hp,ev⟩ := hd
        refine ⟨k+0,Rval [v],p,?_,?_,?_⟩ <;> simp only [ex 0,tZero,if_neg hi,if_neg ht,ev]
        all_goals first | rfl | exact hp | exact (show LIST_REL v_rel [v] [z] from ⟨rv,trivial⟩)
      · obtain ⟨v,ev,rv⟩ := hd
        refine ⟨k+0,Rerr v,u,?_,?_,?_⟩ <;> simp only [ex 0,tZero,if_neg hi,if_neg ht,ev]
        all_goals first | rfl | exact rv | exact hr
end Aux.M10PartC

namespace clos_ticksProof
open HOL closLang closSem closProps backend_common backendProps Aux.M10PartC
open semanticPrimitives (Rval Rerr Rabort Rtimeout_error)
open semanticPrimitivesProps (exc_rel result_rel)
open ffi (Fail)
set_option maxHeartbeats 4000000

/- HOL4: (!ys env2 (t1:('c,'ffi) closSem$state) res2 t2 env1 s1 xs.
     (evaluate (ys,env2,t1) = (res2,t2)) /\
     LIST_REL v_rel env1 env2 /\
     state_rel s1 t1 /\ code_rel xs ys ==>
     ?ck res1 s2.
        (evaluate (xs,env1,s1 with clock := s1.clock + ck) = (res1,s2)) /\
        result_rel (LIST_REL v_rel) v_rel res1 res2 /\
        state_rel s2 t2) /\
   (!loc_opt f2 args2 (t1:('c,'ffi) closSem$state) res2 t2 f1 args1 s1.
     (evaluate_app loc_opt f2 args2 t1 = (res2,t2)) /\
     v_rel f1 f2 /\ LIST_REL v_rel args1 args2 /\
     state_rel s1 t1 ==>
     ?ck res1 s2.
       (evaluate_app loc_opt f1 args1 (s1 with clock := s1.clock + ck) = (res1,s2)) /\
       result_rel (LIST_REL v_rel) v_rel res1 res2 /\
       state_rel s2 t2) -/
theorem evaluate_remove_ticks {κ φ : Type} :
    (∀ ys env2 (t1 : state κ φ) res2 t2 env1 s1 xs,
      evaluate (ys,env2,t1) = (res2,t2) ∧ LIST_REL v_rel env1 env2 ∧ state_rel s1 t1 ∧ code_rel xs ys →
      ∃ ck res1 s2,
      evaluate (xs,env1,{ s1 with clock := s1.clock + ck }) = (res1,s2) ∧ result_rel (LIST_REL v_rel) v_rel res1 res2 ∧
      state_rel s2 t2) ∧
      ∀ loc_opt f2 args2 (t1 : state κ φ) res2 t2 f1 args1 s1,
      evaluate_app loc_opt f2 args2 t1 = (res2,t2) ∧ v_rel f1 f2 ∧ LIST_REL v_rel args1 args2 ∧ state_rel s1 t1 →
      ∃ ck res1 s2,
      evaluate_app loc_opt f1 args1 ({ s1 with clock := s1.clock + ck }) = (res1,s2) ∧
      result_rel (LIST_REL v_rel) v_rel res1 res2 ∧ state_rel s2 t2 := by
  have sim := evaluate_better_ind (κ := κ) (φ := φ) (P1 := tEval) (P2 := tApp) ⟨tStep,tAppStep⟩
  constructor
  · rintro ys b t r u a s xs ⟨e,h,hs,hc⟩
    have he : ys = clos_ticks.remove_ticks_list xs := hc.trans (clos_ticks.remove_ticks_sing_eq.2.1 _)
    rw [he] at e
    have hh := sim.1 xs t h hs
    rw [e] at hh
    exact hh
  · rintro l y ys t r u x xs s ⟨e,h,hr,hs⟩
    have hh := sim.2 xs t (l := l) h hr hs
    rw [e] at hh
    exact hh

/- HOL4: (!xs env2 (t1:('c,'ffi) closSem$state) res2 t2 env1 s1.
     (evaluate (remove_ticks xs,env2,t1) = (res2,t2)) /\
     LIST_REL v_rel env1 env2 /\ state_rel s1 t1 ==>
     ?ck res1 s2.
        (evaluate (xs,env1,s1 with clock := s1.clock + ck) = (res1,s2)) /\
        result_rel (LIST_REL v_rel) v_rel res1 res2 /\
        state_rel s2 t2) -/
theorem remove_ticks_correct {κ φ : Type} :
    ∀ xs env2 (t1 : state κ φ) res2 t2 env1 s1,
      evaluate (remove_ticks xs,env2,t1) = (res2,t2) ∧ LIST_REL v_rel env1 env2 ∧ state_rel s1 t1 →
      ∃ ck res1 s2,
      evaluate (xs,env1,{ s1 with clock := s1.clock + ck }) = (res1,s2) ∧ result_rel (LIST_REL v_rel) v_rel res1 res2 ∧
      state_rel s2 t2 := by
  rintro xs env t r u a s ⟨e,h,k⟩
  exact evaluate_remove_ticks.1 _ _ _ _ _ _ _ _ ⟨e,h,k,rfl⟩

/- HOL4: semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (pure_cc compile_inc cc) pe xs <> Fail ==>
   (∀n. SND (SND (co n)) = []) /\ 1 <= max_app ==>
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (pure_cc compile_inc cc) pe xs =
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     (pure_co compile_inc ∘ co) cc pe
     (remove_ticks xs) -/
theorem semantics_remove_ticks {κ φ : Type} :
    ∀ (ffi : ffi.ffi_state φ) max_app (co : clos_co κ) cc pe xs,
      semantics ffi max_app FEMPTY co (pure_cc clos_ticks.compile_inc cc) pe xs ≠ Fail →
      (∀ n, Prod.snd (Prod.snd (co n)) = []) ∧ 1 ≤ max_app →
      semantics ffi max_app FEMPTY co (pure_cc clos_ticks.compile_inc cc) pe xs =
      semantics ffi max_app FEMPTY (pure_co clos_ticks.compile_inc ∘ co) cc pe (remove_ticks xs) := by
  rintro io m co cc pe xs _ ⟨ho,hm⟩
  refine IMP_semantics_eq_no_fail (rel := fun _ _ _ _ _ _ _ _ => True) ?_ trivial
  rintro k r u ⟨h,_,_⟩
  let a := initial_state io m FEMPTY co (pure_cc clos_ticks.compile_inc cc) pe k
  have hs : state_rel a (initial_state io m FEMPTY (pure_co clos_ticks.compile_inc ∘ co) cc pe k) :=
    ⟨ho,rfl,rfl,rfl,hm,rfl,rfl,trivial,⟨rfl,by intros; contradiction⟩,rfl,rfl,rfl⟩
  obtain ⟨d,q,t,hq,hr,ht⟩ := remove_ticks_correct xs [] _ _ _ [] a ⟨h,trivial,hs⟩
  refine ⟨d,q,t,hq,?_,ht.2.2.2.2.2.2.1⟩
  have flip (x y : semanticPrimitives.error_result v) (he : exc_rel v_rel x y) :
      exc_rel (fun _ _ => True) y x := by
    cases x <;> cases y <;> simp only [exc_rel] at he ⊢ <;> first | trivial | exact he.symm
  cases q <;> cases r <;> simp only [result_rel] at hr ⊢ <;> first | trivial | exact flip _ _ hr

/- HOL4: !xs. code_locs (remove_ticks xs) = code_locs xs -/
theorem code_locs_remove_ticks :
    ∀ xs, code_locs (remove_ticks xs) = code_locs xs := by
  intro xs
  rw [show remove_ticks xs = _ from ticksMap xs]
  induction xs using code_locs.induct <;>
    simp_all [code_locs,clos_ticks.remove_ticks_sing, ticksFns,
      ← clos_ticks.remove_ticks_sing_eq.2.1,ticksMap, MAP, Function.comp_def, (ticksAtt _).1, (ticksAtt _).2, LENGTH]
  all_goals try (rw [code_locs.eq_def,code_locs.eq_def]; simp_all [MAP,LENGTH,Function.comp_def])
  all_goals try (split <;> simp_all)

/- HOL4: ∀ls. every_Fn_SOME (remove_ticks ls) ⇔ every_Fn_SOME ls -/
theorem remove_ticks_every_Fn_SOME :
    ∀ ls, every_Fn_SOME (remove_ticks ls) ↔ every_Fn_SOME ls := by
  intro xs
  rw [show remove_ticks xs = _ from ticksMap xs]
  induction xs using code_locs.induct <;>
    simp_all [every_Fn_SOME,clos_ticks.remove_ticks_sing, ticksFns,
      ← clos_ticks.remove_ticks_sing_eq.2.1,ticksMap, MAP, Function.comp_def, (ticksAtt _).1, (ticksAtt _).2, LENGTH]
  all_goals try (rw [every_Fn_SOME.eq_def,every_Fn_SOME.eq_def]; simp_all [MAP,LENGTH,Function.comp_def])
  all_goals try (split <;> simp_all)

/- HOL4: ∀ls. every_Fn_vs_NONE (remove_ticks ls) ⇔ every_Fn_vs_NONE ls -/
theorem remove_ticks_every_Fn_vs_NONE :
    ∀ ls, every_Fn_vs_NONE (remove_ticks ls) ↔ every_Fn_vs_NONE ls := by
  intro xs
  rw [show remove_ticks xs = _ from ticksMap xs]
  induction xs using code_locs.induct <;>
    simp_all [every_Fn_vs_NONE,clos_ticks.remove_ticks_sing, ticksFns,
      ← clos_ticks.remove_ticks_sing_eq.2.1,ticksMap, MAP, Function.comp_def, (ticksAtt _).1, (ticksAtt _).2, LENGTH]
  all_goals try (rw [every_Fn_vs_NONE.eq_def,every_Fn_vs_NONE.eq_def]; simp_all [MAP,LENGTH,Function.comp_def])
  all_goals try (split <;> simp_all)

/- HOL4: EVERY f (remove_ticks [x]) = f (HD (remove_ticks [x])) -/
theorem EVERY_remove_ticks_sing :
    ∀ f x,
      EVERY f (remove_ticks [x]) ↔ f (HD (remove_ticks [x])) := by
  intro f x; simp [remove_ticks,clos_ticks.remove_ticks,EVERY,HD]

/- HOL4: !xs. EVERY (obeys_max_app m) xs ==> EVERY (obeys_max_app m) (remove_ticks xs) -/
theorem remove_ticks_obeys_max_app :
    ∀ m,
      ∀ xs, EVERY (obeys_max_app m) xs → EVERY (obeys_max_app m) (remove_ticks xs) := by
  intro m xs
  have ev (l : List exp) : EVERY (obeys_max_app m) l ↔ ∀ x ∈ l, obeys_max_app m x := by
    induction l <;> simp [EVERY, *]
  have one (x : exp) : obeys_max_app m x → obeys_max_app m (clos_ticks.remove_ticks_sing x) := by
    fun_induction obeys_max_app m x <;>
      simp_all [obeys_max_app,clos_ticks.remove_ticks_sing,ticksFns,
        ← clos_ticks.remove_ticks_sing_eq.2.1,ticksMap,LENGTH] <;> grind
  rw [ev,show remove_ticks xs = _ from ticksMap xs,ev]
  intro h y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact one x (h x hx)

/- HOL4: !xs. EVERY no_Labels xs ==> EVERY no_Labels (remove_ticks xs) -/
theorem remove_ticks_no_Labels :
    ∀ xs, EVERY no_Labels xs → EVERY no_Labels (remove_ticks xs) := by
  intro xs
  have ev (l : List exp) : EVERY (no_Labels) l ↔ ∀ x ∈ l, no_Labels x := by
    induction l <;> simp [EVERY, *]
  have one (x : exp) : no_Labels x → no_Labels (clos_ticks.remove_ticks_sing x) := by
    fun_induction no_Labels x <;>
      simp_all [no_Labels,clos_ticks.remove_ticks_sing,ticksFns,
        ← clos_ticks.remove_ticks_sing_eq.2.1,ticksMap,LENGTH] <;> grind
  rw [ev,show remove_ticks xs = _ from ticksMap xs,ev]
  intro h y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact one x (h x hx)

/- HOL4: ∀es. app_call_dests x (remove_ticks es) = app_call_dests x es -/
theorem remove_ticks_app_call_dests :
    ∀ x,
      ∀ es, app_call_dests x (remove_ticks es) = app_call_dests x es := by
  intro opt xs
  rw [show remove_ticks xs = _ from ticksMap xs]
  induction xs using code_locs.induct <;>
    simp_all [app_call_dests,clos_ticks.remove_ticks_sing, ticksFns,
      ← clos_ticks.remove_ticks_sing_eq.2.1,ticksMap, MAP, Function.comp_def, (ticksAtt _).1, (ticksAtt _).2, LENGTH]
  all_goals try (split <;> simp_all; done)
  all_goals try (rw [app_call_dests.eq_def,app_call_dests.eq_def]; simp_all [MAP,LENGTH,Function.comp_def])
  all_goals try (split <;> simp_all)

/- HOL4: ∀es. MAP get_code_labels (clos_ticks$remove_ticks es) = MAP get_code_labels es -/
theorem remove_ticks_code_labels :
    ∀ es, List.map get_code_labels (remove_ticks es) = List.map get_code_labels es := by
  intro xs
  rw [show remove_ticks xs = _ from ticksMap xs,List.map_map]
  apply List.map_congr_left
  intro x hx
  clear hx
  simp only [Function.comp_apply]
  fun_induction get_code_labels x <;>
    simp_all [get_code_labels,clos_ticks.remove_ticks_sing,ticksFns,
      ← clos_ticks.remove_ticks_sing_eq.2.1,ticksMap,Function.comp_def]
  all_goals try (rw [get_code_labels.eq_def]; simp_all [Function.comp_def,LENGTH])
  all_goals congr 3 <;> apply List.map_congr_left <;> intros <;> apply_assumption <;> assumption

end clos_ticksProof
