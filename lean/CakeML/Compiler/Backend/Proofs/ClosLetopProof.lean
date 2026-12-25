import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Compiler.Backend.ClosLetop
import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Aux.M10PartD.FiniteMap
import CakeML.Aux.M10PartD.Letop
import CakeML.Aux.M10PartD.Thunk
import CakeML.Aux.M10PartD.Relations
import CakeML.Aux.M10PartF.Sim

open Classical
noncomputable section
namespace clos_letopProof
open HOL closLang closSem closProps backend_common backendProps
set_option maxHeartbeats 4000000

/- HOL4: Overload let_op = clos_letop$let_op -/
abbrev let_op := clos_letop.let_op
/- HOL4: Overload var_list = clos_letop$var_list -/
abbrev var_list {α : Type} := @clos_letop.var_list α
/- HOL4: Definition code_rel_def:
  code_rel e1 e2 <=>
    e2 = let_op e1 -/
def code_rel (x y : List exp) := y = clos_letop.let_op x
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
  s.compile = pure_cc clos_letop.compile_inc t.compile ∧
  t.compile_oracle = pure_co clos_letop.compile_inc ∘ s.compile_oracle ∧ t.ptr_eq_oracle = s.ptr_eq_oracle

/- HOL4: !x. ?y. let_op [x] = [y] -/
theorem let_op_SING :
    ∀x, ∃y, let_op [x] = [y] := by
  intro x
  exact ⟨clos_letop.let_op_sing x,rfl⟩

/- HOL4: !x. [HD (let_op [x])] = let_op [x] ∧
       LENGTH (let_op [x]) = 1 -/
theorem HD_let_op_SING :
    ∀x, [HD (let_op [x])] = let_op [x] ∧ LENGTH (let_op [x]) = 1 := by
  intro x
  exact ⟨rfl,rfl⟩

/- HOL4: !xs ys. code_rel xs ys ==> LENGTH xs = LENGTH ys -/
theorem code_rel_IMP_LENGTH :
    ∀xs ys, code_rel xs ys → LENGTH xs = LENGTH ys := by
  have len : ∀xs, LENGTH (let_op xs) = LENGTH xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys => simpa [let_op, clos_letop.let_op] using congrArg Nat.succ ih
  rintro xs ys rfl
  exact (len xs).symm

/- HOL4: code_rel (x1::x2::xs) (y1::y2::ys) ==>
      code_rel [x1] [y1] /\ code_rel (x2::xs) (y2::ys) -/
theorem code_rel_CONS_CONS (x1 x2 y1 y2 : exp) (xs ys : List exp) :
    code_rel (x1::x2::xs) (y1::y2::ys) → code_rel [x1] [y1] ∧ code_rel (x2::xs) (y2::ys) := by
  intro h
  change y1::y2::ys = clos_letop.let_op_sing x1 :: let_op (x2::xs) at h
  have hh := List.cons.inj h
  exact ⟨congrArg (fun e => [e]) hh.1, hh.2⟩

/- HOL4: (v_rel (Number n) x ⇔ x = Number n) ∧ (v_rel (Block n p) x ⇔ ∃ys. x = Block n ys ∧ LIST_REL v_rel p ys) ∧
  (v_rel (Word64 p) x ⇔ x = Word64 p) ∧ (v_rel (ByteVector p) x ⇔ x = ByteVector p) ∧
  (v_rel (RefPtr b p) x ⇔ x = RefPtr b p) ∧
  (v_rel (Closure x1 x2 x3 x4 x5) x ⇔
   ∃args2 env2 e2.
     x = Closure x1 args2 env2 x4 e2 ∧ LIST_REL v_rel x3 env2 ∧ LIST_REL v_rel x2 args2 ∧ code_rel [x5] [e2]) ∧
  (v_rel (Recclosure y1 y2 y3 y4 y5) x ⇔
   ∃funs2 args2 env2.
     x = Recclosure y1 args2 env2 funs2 y5 ∧ LIST_REL v_rel y3 env2 ∧ LIST_REL v_rel y2 args2 ∧ LIST_REL f_rel y4 funs2) ∧
  (v_rel (Boolv b) x ⇔ x = Boolv b) ∧ (v_rel Unit x ⇔ x = Unit) -/
theorem v_rel_simps (i : Int) (x : v) (n : Nat) (p : List v) (w : word64) (ws : List word8) (b : Prop)
    (ptr : Nat) (x1 : Option Nat) (x2 x3 : List v) (x4 : Nat) (x5 : exp)
    (y1 : Option Nat) (y2 y3 : List v) (y4 : List (Nat × exp)) (y5 : Nat) :
    (v_rel (Number i) x ↔ x = Number i) ∧ (v_rel (Block n p) x ↔ ∃ys, x = Block n ys ∧ LIST_REL v_rel p ys) ∧
      (v_rel (Word64 w) x ↔ x = Word64 w) ∧ (v_rel (ByteVector ws) x ↔ x = ByteVector ws) ∧
      (v_rel (RefPtr b ptr) x ↔ x = RefPtr b ptr) ∧
      (v_rel (Closure x1 x2 x3 x4 x5) x ↔
       ∃args2 env2 e2,
         x = Closure x1 args2 env2 x4 e2 ∧ LIST_REL v_rel x3 env2 ∧ LIST_REL v_rel x2 args2 ∧ code_rel [x5] [e2]) ∧
      (v_rel (Recclosure y1 y2 y3 y4 y5) x ↔
       ∃funs2 args2 env2,
         x = Recclosure y1 args2 env2 funs2 y5 ∧ LIST_REL v_rel y3 env2 ∧ LIST_REL v_rel y2 args2 ∧ LIST_REL f_rel y4 funs2) ∧
      (v_rel (Boolv b) x ↔ x = Boolv b) ∧ (v_rel closSem.Unit x ↔ x = closSem.Unit) := by
  have vsiff (xs ys : List v) : Aux.vs xs ys ↔ LIST_REL v_rel xs ys := by
    constructor
    · induction xs generalizing ys with
      | nil => intro h; cases h; trivial
      | cons x xs ih =>
        intro h
        cases h with
        | cons hx hs => exact ⟨hx, ih _ hs⟩
    · induction xs generalizing ys with
      | nil => cases ys <;> simp [LIST_REL]; exact Aux.vs.nil
      | cons x xs ih =>
        cases ys with
        | nil => simp [LIST_REL]
        | cons y ys =>
          rintro ⟨h, hs⟩
          exact Aux.vs.cons h (ih _ hs)
  have nums (i : Int) : v_rel (Number i) x ↔ x = Number i := by
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.num _
  have blocks (t : Nat) (xs : List v) :
      v_rel (Block t xs) x ↔ ∃ys, x = Block t ys ∧ LIST_REL v_rel xs ys := by
    constructor
    · intro h; cases h with | block _ h => exact ⟨_, rfl, (vsiff _ _).mp h⟩
    · rintro ⟨ys, rfl, h⟩; exact v_rel.block _ ((vsiff _ _).mpr h)
  have hnil (ys : List v) : LIST_REL v_rel [] ys ↔ ys = [] := by cases ys <;> simp [LIST_REL]
  refine ⟨nums i, blocks n p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.word _
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.bytes _
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.ptr _ _
  · constructor
    · intro h
      cases h with
      | closure _ _ he ha hc => exact ⟨_, _, _, rfl, (vsiff _ _).mp he, (vsiff _ _).mp ha, hc⟩
    · rintro ⟨as, es, e, rfl, he, ha, hc⟩
      exact v_rel.closure _ _ ((vsiff _ _).mpr he) ((vsiff _ _).mpr ha) hc
  · constructor
    · intro h
      cases h with
      | recclosure _ _ he ha hf => exact ⟨_, _, _, rfl, (vsiff _ _).mp he, (vsiff _ _).mp ha, hf⟩
    · rintro ⟨fs, as, es, rfl, he, ha, hf⟩
      exact v_rel.recclosure _ _ ((vsiff _ _).mpr he) ((vsiff _ _).mpr ha) hf
  · simpa [Boolv, hnil] using blocks (if b then true_tag else false_tag) []
  · simpa [closSem.Unit, hnil] using blocks tuple_tag []

end clos_letopProof

namespace Aux.M10PartD
open HOL closLang closSem clos_letopProof

theorem letop_simple_val_rel : closProps.simple_val_rel v_rel := by
  have vsiff (xs ys : List v) : clos_letopProof.Aux.vs xs ys ↔ LIST_REL v_rel xs ys := by
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact ⟨fun _ => trivial, fun _ => clos_letopProof.Aux.vs.nil⟩
      | cons y ys => constructor <;> intro h <;> cases h
    | cons x xs ih =>
      cases ys with
      | nil => constructor <;> intro h <;> cases h
      | cons y ys =>
        constructor
        · intro h; cases h with | cons hx hs => exact ⟨hx, (ih _).mp hs⟩
        · rintro ⟨hx, hs⟩; exact clos_letopProof.Aux.vs.cons hx ((ih _).mpr hs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x n
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.num _
  · intro x p n
    constructor
    · intro h; cases h with | block _ h => exact ⟨_, rfl, (vsiff _ _).mp h⟩
    · rintro ⟨xs, rfl, h⟩; exact v_rel.block _ ((vsiff _ _).mpr h)
  · intro x p
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.word _
  · intro x p
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.bytes _
  · intro x p b
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.ptr _ _
  · intro x5 x4 x3 x2 x1 x h
    cases h <;> trivial
  · intro y5 y4 y3 y2 y1 x h
    cases h <;> trivial

end Aux.M10PartD

namespace clos_letopProof
open HOL closLang closSem closProps backend_common backendProps

/- HOL4: v_rel x y ==> v_to_mlstring y = v_to_mlstring x -/
theorem v_rel_IMP_v_to_mlstring (x y : v) :
    v_rel x y → closSem.v_to_mlstring y = closSem.v_to_mlstring x := by
  intro h
  cases h <;> rfl

/- HOL4: !x y.
      v_rel x y ==>
      !ns. (v_to_list x = SOME (MAP Word64 ns)) <=>
           (v_to_list y = SOME (MAP Word64 ns)) -/
theorem v_rel_IMP_v_to_words_lemma :
    ∀x y,
          v_rel x y →
          ∀ns, (closSem.v_to_list x = some (MAP Word64 ns)) ↔
               (closSem.v_to_list y = some (MAP Word64 ns)) := by
  intro x y hr ns
  have hv := _root_.Aux.M10PartD.letop_simple_val_rel
  cases hy : closSem.v_to_list y with
  | none =>
    have hx := closProps.v_to_list_NONE hv y x ⟨hr, hy⟩
    simp [hx]
  | some ys =>
    obtain ⟨xs, rel, hx⟩ := closProps.v_to_list_SOME hv y ys x ⟨hr, hy⟩
    rw [hx, Option.some.injEq, Option.some.injEq]
    exact Iff.of_eq (closProps.val_rel_to_words_lemma hv xs ys rel ns)

/- HOL4: v_rel x y ==> v_to_words y = v_to_words x -/
theorem v_rel_IMP_v_to_words (x y : v) :
    v_rel x y → closSem.v_to_words y = closSem.v_to_words x := by
  intro h
  exact (closProps.simple_val_rel_v_to_words x y ⟨_root_.Aux.M10PartD.letop_simple_val_rel, h⟩).symm

/- HOL4: !x args opp. dest_op x args = SOME opp ==>
      ?t xs. x = Op t opp xs /\
             var_list 0 xs args -/
theorem dest_op_SOME_IMP {α : Type} :
    ∀x (args : List α) opp, clos_letop.dest_op x args = some opp → ∃t xs, x = Op t opp xs ∧ var_list 0 xs args := by
  intro x args opp
  cases x <;> simp only [clos_letop.dest_op]
  all_goals try { intro h; cases h }
  split
  · intro h; cases h; exact ⟨_,_,rfl,by assumption⟩
  · intro h; cases h

/- HOL4: !n xs ys. var_list n xs ys ==> LENGTH xs = LENGTH ys -/
theorem var_list_IMP_LENGTH {α : Type} :
    ∀n xs (ys : List α), var_list n xs ys → LENGTH xs = LENGTH ys := by
  intro n xs
  induction xs generalizing n with
  | nil => intro ys h; cases ys <;> simp_all [var_list, clos_letop.var_list]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => cases x <;> simp_all [var_list, clos_letop.var_list]
    | cons y ys =>
      cases x <;> simp_all [var_list, clos_letop.var_list]
      exact ih _ _ h.2

/- HOL4: !a2 a1 xs (ys:closLang$exp list) (s:('c,'ffi) closSem$state) env.
      var_list (LENGTH a1) xs ys /\ LENGTH ys = LENGTH a2 ==>
      evaluate (xs,a1++a2++env,s) = (Rval a2,s) -/
theorem var_list_IMP_evaluate {κ φ : Type} :
    ∀ a2 a1 xs (ys : List exp) (s : state κ φ) env,
          var_list (LENGTH a1) xs ys ∧ LENGTH ys = LENGTH a2 →
          evaluate (xs,a1++a2++env,s) = (semanticPrimitives.Rval a2,s) := by
  have el (a1 : List v) (x : v) (ys : List v) : EL (LENGTH a1) (a1 ++ x::ys) = x := by
    induction a1 with
    | nil => rfl
    | cons a as ih => simpa [LENGTH,EL,TL] using ih
  intro a2
  induction a2 with
  | nil =>
    rintro a1 xs ys s env ⟨hv,hl⟩
    have hx := var_list_IMP_LENGTH _ _ _ hv
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by simpa [LENGTH,hl] using hx)
    subst xs
    exact evaluate_def.1 _ _
  | cons a as ih =>
    rintro a1 xs ys s env ⟨hv,hl⟩
    cases ys with
    | nil => simp [LENGTH] at hl
    | cons y ys =>
      have hl' : LENGTH ys = LENGTH as := by simpa [LENGTH] using hl
      cases xs with
      | nil => cases hv
      | cons x xs =>
        cases x <;> simp only [var_list,clos_letop.var_list] at hv
        all_goals try contradiction
        rename_i tr n
        obtain ⟨hn,hv⟩ := hv
        subst n
        have he : evaluate ([Var tr (LENGTH a1)],a1 ++ (a::as) ++ env,s) =
            (semanticPrimitives.Rval [a],s) := by
          rw [evaluate_def.2.2.1]
          have hb : LENGTH a1 < LENGTH (a1 ++ (a::as) ++ env) := by
            simp [LENGTH]
          simp only [if_pos hb]
          rw [List.append_assoc, List.cons_append, el]
        cases xs with
        | nil =>
          have hys : ys = [] := by
            cases ys with
            | nil => rfl
            | cons z zs => cases hv
          subst ys
          have has : as = [] := List.length_eq_zero_iff.mp (by simpa [LENGTH] using hl'.symm)
          subst as
          exact he
        | cons z zs =>
          have ht := ih (a1 ++ [a]) (z::zs) ys s env ⟨by simpa [LENGTH] using hv,hl'⟩
          have ht' : evaluate (z::zs,a1 ++ (a::as) ++ env,s) = (semanticPrimitives.Rval as,s) := by
            simpa [List.append_assoc] using ht
          rw [evaluate_def.2.1,he]
          simp only [ht',HD]

/- HOL4: !vs xs (ys:closLang$exp list) (s:('c,'ffi) closSem$state) env.
      var_list 0 xs ys /\ LENGTH ys = LENGTH vs ==>
        evaluate (xs, vs ++ env, s) = (Rval vs, s) -/
theorem var_list_IMP_evaluate_second {κ φ : Type} :
    ∀ vs xs (ys : List exp) (s : state κ φ) env,
          var_list 0 xs ys ∧ LENGTH ys = LENGTH vs →
            evaluate (xs, vs ++ env, s) = (semanticPrimitives.Rval vs, s) := by
  intro vs xs ys s env h
  simpa using var_list_IMP_evaluate vs [] xs ys s env h

/- HOL4: !vs env1 env2. LIST_REL v_rel env1 env2 ==>
    case lookup_vars vs env1 of
      | NONE => lookup_vars vs env2 = NONE
      | SOME l1 => ?l2. LIST_REL v_rel l1 l2 /\ lookup_vars vs env2 = SOME l2 -/
theorem lookup_vars_lemma :
    ∀vs env1 env2,
        LIST_REL v_rel env1 env2 →
        match misc.lookup_vars vs env1 with
        | none => misc.lookup_vars vs env2 = none
        | some l1 => ∃l2, LIST_REL v_rel l1 l2 ∧ misc.lookup_vars vs env2 = some l2 := by
  have len (xs ys : List v) (h : LIST_REL v_rel xs ys) : LENGTH xs = LENGTH ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [LIST_REL, LENGTH]
    | cons x xs ih =>
      cases ys with
      | nil => exact h.elim
      | cons y ys => exact congrArg Nat.succ (ih ys h.2)
  have el (xs ys : List v) (h : LIST_REL v_rel xs ys) (n : Nat) (hn : n < LENGTH xs) :
      v_rel (EL n xs) (EL n ys) := by
    induction xs generalizing ys n with
    | nil => simp [LENGTH] at hn
    | cons x xs ih =>
      cases ys with
      | nil => exact h.elim
      | cons y ys =>
        cases n with
        | zero => exact h.1
        | succ n => exact ih ys h.2 n (by simpa [LENGTH] using hn)
  intro vs
  induction vs with
  | nil => intros; exact ⟨[], trivial, rfl⟩
  | cons n ns ih =>
    intro xs ys hr
    have hl := len xs ys hr
    by_cases hn : n < LENGTH xs
    · have hn' : n < LENGTH ys := by omega
      simp only [misc.lookup_vars, if_pos hn, if_pos hn']
      have hh := ih xs ys hr
      cases he : misc.lookup_vars ns xs with
      | none => simp_all
      | some zs =>
        rw [he] at hh
        obtain ⟨ws, hw, hew⟩ := hh
        simp only [hew]
        exact ⟨EL n ys :: ws, ⟨el xs ys hr n hn, hw⟩, rfl⟩
    · have hn' : ¬ n < LENGTH ys := by omega
      simp [misc.lookup_vars, hn, hn']

/- HOL4: !s t p args. state_rel s t ==>
      find_code p args s.code = NONE /\
      find_code p args t.code = NONE -/
theorem find_code_lemma {κ φ α : Type} :
    ∀ (s : state κ φ) t p (args : List α), state_rel s t → find_code p args s.code = none ∧ find_code p args t.code = none := by
  intro s t p args h
  simp [h.2.1, h.2.2.1, find_code, FLOOKUP, FEMPTY]

/- HOL4: dest_closure max_app loc_opt f2 xs = SOME x ==>
    (?loc arg_env clo_env num_args e. f2 = Closure loc arg_env clo_env num_args e) \/
    (?loc arg_env clo_env fns i. f2 = Recclosure loc arg_env clo_env fns i) -/
theorem dest_closure_SOME_IMP (max_app : Nat) (loc_opt : Option Nat) (f2 : v) (xs : List v) (x : app_kind) :
    dest_closure max_app loc_opt f2 xs = some x →
      (∃loc arg_env clo_env num_args e, f2 = Closure loc arg_env clo_env num_args e) ∨
      ∃loc arg_env clo_env fns i, f2 = Recclosure loc arg_env clo_env fns i := by
  cases f2 <;> simp [dest_closure]

/- HOL4: v_rel f1 f2 /\ v_rel a1 a2 /\ LIST_REL v_rel args1 args2 /\
    dest_closure max_app loc_opt f1 (a1::args1) = SOME (Full_app exp1 env1 rest_args1) ==>
      ?exp2 env2 rest_args2.
      code_rel [exp1] [exp2] /\
      LIST_REL v_rel env1 env2 /\
      LIST_REL v_rel rest_args1 rest_args2 /\
      dest_closure max_app loc_opt f2 (a2::args2) = SOME (Full_app exp2 env2 rest_args2) -/
theorem dest_closure_SOME_Full_app (f1 f2 a1 a2 : v) (args1 args2 : List v) (max_app : Nat)
    (loc_opt : Option Nat) (exp1 : exp) (env1 rest_args1 : List v) :
    v_rel f1 f2 ∧ v_rel a1 a2 ∧ LIST_REL v_rel args1 args2 ∧
      dest_closure max_app loc_opt f1 (a1::args1) = some (Full_app exp1 env1 rest_args1) →
      ∃exp2 env2 rest_args2,
        code_rel [exp1] [exp2] ∧ LIST_REL v_rel env1 env2 ∧ LIST_REL v_rel rest_args1 rest_args2 ∧
        dest_closure max_app loc_opt f2 (a2::args2) = some (Full_app exp2 env2 rest_args2) := by
  have vs {xs ys : List v} (h : Aux.vs xs ys) : LIST_REL v_rel xs ys := by
    induction xs generalizing ys with
    | nil => cases h; trivial
    | cons x xs ih =>
      cases h with
      | cons hx hs => exact ⟨hx,ih hs⟩
  rintro ⟨hf,ha,has,hd⟩
  have hargs : LIST_REL v_rel (a1::args1) (a2::args2) := ⟨ha,has⟩
  have hlen := _root_.Aux.M10PartD.list_rel_length hargs
  cases hf with
  | closure p n he hx hc =>
    have he' := vs he
    have hx' := vs hx
    have hxl := _root_.Aux.M10PartD.list_rel_length hx'
    simp only [dest_closure] at hd ⊢
    simp only [LENGTH] at *
    rw [← hlen, ← hxl]
    split at hd <;> try (simp at hd; done)
    rename_i hk
    rw [if_pos hk]
    split at hd <;> try (simp at hd; done)
    rename_i hn
    rw [if_pos hn]
    cases hd
    exact ⟨_,_,_,hc,
      _root_.Aux.M10PartD.list_rel_append
        (_root_.Aux.M10PartD.list_rel_append
          (_root_.Aux.M10PartD.list_rel_reverse
            (_root_.Aux.M10PartD.list_rel_take
              (_root_.Aux.M10PartD.list_rel_reverse hargs) _)) hx') he',
      _root_.Aux.M10PartD.list_rel_reverse
        (_root_.Aux.M10PartD.list_rel_drop
          (_root_.Aux.M10PartD.list_rel_reverse hargs) _),rfl⟩
  | @recclosure xs ys es fs u w p i he hx hf =>
    have he' := vs he
    have hx' := vs hx
    have hxl := _root_.Aux.M10PartD.list_rel_length hx'
    have hfl := _root_.Aux.M10PartD.list_rel_length hf
    simp only [dest_closure] at hd
    split at hd <;> try (simp at hd; done)
    rename_i hk
    have hi : i < u.length := by
      have hh := hk
      simp only [not_or, LENGTH] at hh
      omega
    have hel := _root_.Aux.M10PartD.list_rel_el hf i hi
    obtain ⟨har,hcode⟩ := hel
    change (EL i u).1 = (EL i w).1 at har
    simp only [dest_closure,LENGTH]
    rw [← hlen, ← hxl, ← hfl, ← har, if_neg hk]
    split at hd <;> try (simp at hd; done)
    rename_i hn
    rw [if_pos hn]
    cases hd
    refine ⟨_,_,_,hcode,?_,?_,rfl⟩
    · apply _root_.Aux.M10PartD.list_rel_append
      · apply _root_.Aux.M10PartD.list_rel_append
        · apply _root_.Aux.M10PartD.list_rel_append
          · exact _root_.Aux.M10PartD.list_rel_reverse
              (_root_.Aux.M10PartD.list_rel_take
                (_root_.Aux.M10PartD.list_rel_reverse hargs) _)
          · exact hx'
        · apply _root_.Aux.M10PartD.list_rel_genlist
          intro j hj
          exact v_rel.recclosure p j he (Aux.vs.nil) hf
      · exact he'
    · exact _root_.Aux.M10PartD.list_rel_reverse
        (_root_.Aux.M10PartD.list_rel_drop
          (_root_.Aux.M10PartD.list_rel_reverse hargs) _)
  | _ => simp [dest_closure] at hd

/- HOL4: simple_state_rel v_rel state_rel -/
theorem simple_state_rel {κ φ : Type} :
    closProps.simple_state_rel v_rel (state_rel : state κ φ → state κ φ → Prop) := by
  have lookup (s t : state κ φ) (h : state_rel s t) (p : Nat) :=
    _root_.Aux.M10PartD.fmap_lookup_optrel ref_rel s.refs t.refs
      h.2.2.2.2.2.2.2.2.1.1 h.2.2.2.2.2.2.2.2.1.2 p
  have upd (s t : state κ φ) (p : Nat) (x y : ref v)
      (h : FMAP_REL ref_rel s.refs t.refs) (hr : ref_rel x y) :
      FMAP_REL ref_rel (FUPDATE s.refs (p,x)) (FUPDATE t.refs (p,y)) := by
    constructor
    · funext k
      by_cases hk : k = p
      · simp [FDOM, FUPDATE, hk]
      · simpa [FDOM, FUPDATE, hk] using congrFun h.1 k
    · intro k z hz
      by_cases hk : k = p
      · simp [FLOOKUP, FUPDATE, hk] at hz
        subst z
        exact ⟨y, by simp [FLOOKUP, FUPDATE, hk], hr⟩
      · simp [FLOOKUP, FUPDATE, hk] at hz ⊢
        exact h.2 k z hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s t p ⟨hp,h⟩
    have hh := lookup s t h p
    cases hs : FLOOKUP s.refs p <;> simp_all [OPTREL]
  · rintro w t s p ⟨hp,h⟩
    have hh := lookup s t h p
    cases hs : FLOOKUP s.refs p <;> simp_all [OPTREL]
    cases hh
    rfl
  · rintro w t s p ⟨hp,h⟩
    have hh := lookup s t h p
    cases hs : FLOOKUP s.refs p <;> simp_all [OPTREL]
    cases hh with
    | array hr => exact ⟨_, rfl, hr⟩
  · rintro m x t s p ⟨hp,h⟩
    have hh := lookup s t h p
    cases hs : FLOOKUP s.refs p <;> simp_all [OPTREL]
    cases hh with
    | thunk _ hr => exact ⟨_, rfl, hr⟩
  · intro s t h
    exact ⟨h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.2.1⟩
  · intro f s t h
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,e,f,rfl,h,i,j,k,l⟩
  · intro bs s t p h
    have hr := upd s t p _ _ h.2.2.2.2.2.2.2.2.1 (ref_rel.bytes bs)
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,e,f,g,h,hr,j,k,l⟩
  · rintro s t p xs ys ⟨h,hh⟩
    have hr := upd s t p _ _ h.2.2.2.2.2.2.2.2.1 (ref_rel.array hh)
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,e,f,g,h,hr,j,k,l⟩
  · rintro s t p m x y ⟨h,hh⟩
    have hr := upd s t p _ _ h.2.2.2.2.2.2.2.2.1 (ref_rel.thunk m hh)
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,e,f,g,h,hr,j,k,l⟩
  · rintro s t xs ys ⟨h,hh⟩
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,e,f,g,hh,i,j,k,l⟩
  · intro s t h
    exact h.2.2.2.2.2.2.2.2.2.2.2.symm
  · intro s t pe h
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,rfl⟩

/- HOL4: state_rel s t /\ LIST_REL v_rel xs ys ==>
    case do_app opp xs s of
      | Rerr err1 => ?err2. do_app opp ys t = Rerr err2 /\
                            exc_rel v_rel err1 err2
      | Rval (x, s1) => ?y t1. v_rel x y /\ state_rel s1 t1 /\
                               do_app opp ys t = Rval (y, t1) -/
theorem do_app_lemma {κ φ : Type} (s t : state κ φ) (xs ys : List v) (opp : op) :
    state_rel s t ∧ LIST_REL v_rel xs ys →
        match do_app opp xs s with
          | semanticPrimitives.Rerr err1 => ∃err2, do_app opp ys t = semanticPrimitives.Rerr err2 ∧
                                semanticPrimitivesProps.exc_rel v_rel err1 err2
          | semanticPrimitives.Rval (x, s1) => ∃y t1, v_rel x y ∧ state_rel s1 t1 ∧
                                   do_app opp ys t = semanticPrimitives.Rval (y, t1) := by
  exact closProps.simple_val_rel_do_app
    ⟨_root_.Aux.M10PartD.letop_simple_val_rel, simple_state_rel⟩

/- HOL4: state_rel s t /\ LIST_REL v_rel xs ys ==>
    case do_install xs s of
      | (Rerr err1, s1) => ?err2 t1. do_install ys t = (Rerr err2, t1) /\
                            exc_rel v_rel err1 err2 /\ state_rel s1 t1
      | (Rval exps1, s1) => ?exps2 t1. state_rel s1 t1 /\ (~ (exps1 = [])) /\
                               code_rel exps1 exps2 /\
                               do_install ys t = (Rval exps2, t1) -/
theorem do_install_lemma {κ φ : Type} (s t : state κ φ) (xs ys : List v) :
    state_rel s t ∧ LIST_REL v_rel xs ys →
        match do_install xs s with
          | (semanticPrimitives.Rerr err1, s1) => ∃err2 t1, do_install ys t = (semanticPrimitives.Rerr err2, t1) ∧
                                semanticPrimitivesProps.exc_rel v_rel err1 err2 ∧ state_rel s1 t1
          | (semanticPrimitives.Rval exps1, s1) => ∃exps2 t1, state_rel s1 t1 ∧ (¬ (exps1 = [])) ∧
                                   code_rel exps1 exps2 ∧
                                   do_install ys t = (semanticPrimitives.Rval exps2, t1) := by
  apply closProps.simple_val_rel_do_install clos_letop.compile_inc
  refine ⟨_root_.Aux.M10PartD.letop_simple_val_rel, simple_state_rel, ?_⟩
  intro s t h
  rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
  refine ⟨f,j,k,?_,a,?_⟩
  · intro n exps res p aux hp hc
    cases hc
    exact ⟨rfl, (code_rel_IMP_LENGTH p (let_op p) rfl).symm, rfl⟩
  · intro n
    refine ⟨?_,b,c,d,e,rfl,g,h,i,j,?_,l⟩
    · intro q
      exact a (q+1)
    · rw [k]
      rfl

/- HOL4: (state_rel s1 s2 ∧ FLOOKUP s1.refs n = r1 ⇒
     ∃r2. FLOOKUP s2.refs n = r2 ∧ OPTREL ref_rel r1 r2) ∧
  (state_rel s1 s2 ∧ FLOOKUP s2.refs n = r2 ⇒
     ∃r1. FLOOKUP s1.refs n = r1 ∧ OPTREL ref_rel r1 r2) -/
theorem state_rel_opt_rel_refs {κ φ : Type} (s1 s2 : state κ φ) (n : Nat) (r1 r2 : Option (ref v)) :
    (state_rel s1 s2 ∧ FLOOKUP s1.refs n = r1 →
         ∃r2, FLOOKUP s2.refs n = r2 ∧ OPTREL ref_rel r1 r2) ∧
      (state_rel s1 s2 ∧ FLOOKUP s2.refs n = r2 →
         ∃r1, FLOOKUP s1.refs n = r1 ∧ OPTREL ref_rel r1 r2) := by
  have rel (h : state_rel s1 s2) :=
    _root_.Aux.M10PartD.fmap_lookup_optrel ref_rel s1.refs s2.refs
      h.2.2.2.2.2.2.2.2.1.1 h.2.2.2.2.2.2.2.2.1.2 n
  constructor
  · rintro ⟨h, he⟩
    exact ⟨_, rfl, he ▸ rel h⟩
  · rintro ⟨h, he⟩
    exact ⟨_, rfl, he ▸ rel h⟩

/- HOL4: state_rel s1 s2 ⇒ s1.clock = s2.clock -/
theorem state_rel_clocks_eqs {κ φ : Type} (s1 s2 : state κ φ) :
    state_rel s1 s2 → s1.clock = s2.clock := by
  intro h
  exact h.2.2.2.2.2.1.symm

/- HOL4: state_rel s1 s2 ⇒ state_rel (dec_clock 1 s1) (dec_clock 1 s2) -/
theorem state_rel_dec_clock {κ φ : Type} (s1 s2 : state κ φ) :
    state_rel s1 s2 → state_rel (dec_clock 1 s1) (dec_clock 1 s2) := by
  intro h
  rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
  exact ⟨a,b,c,d,e,congrArg (fun n => n-1) f,g,h,i,j,k,l⟩

/- HOL4: state_rel s1 s2 ∧
  LIST_REL v_rel vs ys ⇒
    (update_thunk [RefPtr v ptr] s1.refs vs = NONE ⇒
       update_thunk [RefPtr v ptr] s2.refs ys = NONE) ∧
    (update_thunk [RefPtr v ptr] s1.refs vs = SOME refs1 ⇒
       ∃refs2. update_thunk [RefPtr v ptr] s2.refs ys = SOME refs2 ∧
               state_rel (s1 with refs := refs1) (s2 with refs := refs2)) -/
theorem rel_update_thunk {κ φ : Type} (s1 s2 : state κ φ) (vs ys : List v) (v : Prop) (ptr : Nat) (refs1 : fmap Nat (ref closSem.v)) :
    state_rel s1 s2 ∧
      LIST_REL v_rel vs ys →
        (update_thunk [RefPtr v ptr] s1.refs vs = none →
           update_thunk [RefPtr v ptr] s2.refs ys = none) ∧
        (update_thunk [RefPtr v ptr] s1.refs vs = some refs1 →
           ∃refs2, update_thunk [RefPtr v ptr] s2.refs ys = some refs2 ∧
                   state_rel {s1 with refs := refs1} {s2 with refs := refs2}) := by
  rintro ⟨hs,hl⟩
  have h := _root_.Aux.M10PartD.update_thunk_rel
    _root_.Aux.M10PartD.letop_simple_val_rel simple_state_rel hs hl v ptr
  cases ha : update_thunk [RefPtr v ptr] s1.refs vs <;>
    cases hb : update_thunk [RefPtr v ptr] s2.refs ys <;> simp_all
  rintro rfl
  exact h

end clos_letopProof

namespace Aux.M10PartF
open HOL closLang closSem closProps clos_letopProof
open semanticPrimitives (result Rval Rerr Rraise Rabort Rtype_error)

theorem letop_vs {xs ys : List v} (h : LIST_REL v_rel xs ys) : clos_letopProof.Aux.vs xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact clos_letopProof.Aux.vs.nil
    | cons y ys => exact h.elim
  | cons x xs ih => cases ys with
    | nil => exact h.elim
    | cons y ys => exact clos_letopProof.Aux.vs.cons h.1 (ih h.2)

theorem letop_vs' {xs ys : List v} (h : clos_letopProof.Aux.vs xs ys) : LIST_REL v_rel xs ys := by
  induction xs generalizing ys with
  | nil => cases h; trivial
  | cons x xs ih => cases h with
    | cons hx hs => exact ⟨hx,ih hs⟩

theorem letop_good {κ φ : Type} : Good v_rel (state_rel : state κ φ → state κ φ → Prop) where
  val := _root_.Aux.M10PartD.letop_simple_val_rel
  st := simple_state_rel
  clock := state_rel_clocks_eqs
  setClock := by
    intro s t n h
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,e,rfl,g,h,i,j,k,l⟩

/-- A `Let` whose body is an operation on exactly the bound variables is that operation. -/
theorem let_op_eval {κ φ : Type} {t : backend_common.tra} {o : op} {xs : List exp} {b : exp}
    (hd : clos_letop.dest_op b xs = some o) (env : List v) (s : state κ φ) :
    evaluate ([.Let t xs b],env,s) = evaluate ([.Op t o xs],env,s) := by
  obtain ⟨t',zs,rfl,hv⟩ := dest_op_SOME_IMP b xs o hd
  rw [evaluate_def.2.2.2.2.1,evaluate_def.2.2.2.2.2.2.2.1]
  rcases e : evaluate (xs,env,s) with ⟨r,s1⟩
  cases r with
  | Rerr e => rfl
  | Rval vs =>
    dsimp only
    have hz := var_list_IMP_evaluate_second vs zs xs s1 env ⟨hv,evaluate_IMP_LENGTH e⟩
    rw [evaluate_def.2.2.2.2.2.2.2.1,hz]

/-- Related closures and arguments give related applications. -/
theorem letop_dest {f g : v} {as bs : List v} (m : Nat) (l : Option Nat) (hf : v_rel f g) (hl : LIST_REL v_rel as bs) :
    (dest_closure m l f as = none ∧ dest_closure m l g bs = none) ∨
    (∃ a b, dest_closure m l f as = some (.Partial_app a) ∧ dest_closure m l g bs = some (.Partial_app b) ∧ v_rel a b) ∨
    ∃ e env rest e' env' rest', dest_closure m l f as = some (.Full_app e env rest) ∧
      dest_closure m l g bs = some (.Full_app e' env' rest') ∧ LIST_REL v_rel rest rest' ∧
      code_rel [e] [e'] ∧ LIST_REL v_rel env env' := by
  have hlen := _root_.Aux.M10PartD.list_rel_length hl
  have hr := _root_.Aux.M10PartD.list_rel_reverse hl
  cases hf with
  | @closure xs ys es fs x y p n he hx hc =>
    have hxl := _root_.Aux.M10PartD.list_rel_length (letop_vs' hx)
    simp only [dest_closure,LENGTH]
    rw [← hlen,← hxl]
    split
    · split
      · right; right
        exact ⟨_,_,_,_,_,_,rfl,rfl,
          _root_.Aux.M10PartD.list_rel_reverse (_root_.Aux.M10PartD.list_rel_drop hr _),hc,
          _root_.Aux.M10PartD.list_rel_append (_root_.Aux.M10PartD.list_rel_append
            (_root_.Aux.M10PartD.list_rel_reverse (_root_.Aux.M10PartD.list_rel_take hr _)) (letop_vs' hx)) (letop_vs' he)⟩
      · right; left
        exact ⟨_,_,rfl,rfl,v_rel.closure _ _ he (letop_vs (_root_.Aux.M10PartD.list_rel_append hl (letop_vs' hx))) hc⟩
    · left; exact ⟨rfl,rfl⟩
  | @recclosure xs ys es fs u w p i he hx hf =>
    have hxl := _root_.Aux.M10PartD.list_rel_length (letop_vs' hx)
    have hfl := _root_.Aux.M10PartD.list_rel_length hf
    simp only [dest_closure,LENGTH]
    rw [← hlen,← hxl,← hfl]
    by_cases hi : u.length ≤ i
    · left; simp [hi]
    · obtain ⟨h1,h2⟩ := _root_.Aux.M10PartD.list_rel_el hf i (by omega)
      change (EL i u).1 = (EL i w).1 at h1
      rw [← h1]
      split
      · left; exact ⟨rfl,rfl⟩
      · split
        · right; right
          refine ⟨_,_,_,_,_,_,rfl,rfl,
            _root_.Aux.M10PartD.list_rel_reverse (_root_.Aux.M10PartD.list_rel_drop hr _),h2,
            _root_.Aux.M10PartD.list_rel_append (_root_.Aux.M10PartD.list_rel_append (_root_.Aux.M10PartD.list_rel_append
              (_root_.Aux.M10PartD.list_rel_reverse (_root_.Aux.M10PartD.list_rel_take hr _)) (letop_vs' hx)) ?_) (letop_vs' he)⟩
          exact _root_.Aux.M10PartD.list_rel_genlist _ _ _ fun j _ => v_rel.recclosure p j he clos_letopProof.Aux.vs.nil hf
        · right; left
          exact ⟨_,_,rfl,rfl,v_rel.recclosure _ _ he (letop_vs (_root_.Aux.M10PartD.list_rel_append hl (letop_vs' hx))) hf⟩
  | _ => left; exact ⟨rfl,rfl⟩

theorem letop_fns (fs : List (Nat × exp)) : LIST_REL f_rel fs (clos_letop.let_op_let fs) := by
  induction fs with
  | nil => simp [clos_letop.let_op_let,LIST_REL]
  | cons f fs ih =>
    rcases f with ⟨n,x⟩
    rw [clos_letop.let_op_let]
    exact ⟨⟨rfl,rfl⟩,ih⟩

theorem letop_every (m : Nat) (fs : List (Nat × exp)) :
    EVERY (fun p : Nat × exp => p.1 ≤ m ∧ p.1 ≠ 0) (clos_letop.let_op_let fs) ↔
    EVERY (fun p : Nat × exp => p.1 ≤ m ∧ p.1 ≠ 0) fs := by
  induction fs with
  | nil => simp [clos_letop.let_op_let]
  | cons f fs ih => rcases f with ⟨n,x⟩; simp [clos_letop.let_op_let,EVERY,ih]

abbrev LSim {κ φ : Type} (p q : result (List v) v × state κ φ) := Sim False v_rel state_rel p q

theorem letop_sim {κ φ : Type} :
    (∀ x : List exp × List v × state κ φ, ∀ env2 t1, LIST_REL v_rel x.2.1 env2 → state_rel x.2.2 t1 →
      LSim (evaluate x) (evaluate (clos_letop.let_op_list x.1,env2,t1))) ∧
    ∀ l f as (s : state κ φ), ∀ g bs t, v_rel f g → LIST_REL v_rel as bs → state_rel s t →
      LSim (evaluate_app l f as s) (evaluate_app l g bs t) := by
  have G := letop_good (κ := κ) (φ := φ)
  apply evaluate_ind
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro env s env2 t1 he hs
    exact sim_nil hs
  · rintro x y xs env s ⟨ih2,ih1⟩ env2 t1 he hs
    exact sim_cons (ih1 env2 t1 he hs) fun a b s' t' e1 _ hs' => ih2 _ _ _ ⟨e1,rfl⟩ env2 t' he hs'
  · intro k n env s env2 t1 he hs
    have hlen := _root_.Aux.M10PartD.list_rel_length he
    change LSim _ (evaluate ([.Var k n],env2,t1))
    rw [evaluate_def.2.2.1,evaluate_def.2.2.1]
    dsimp only [LENGTH] at he hs hlen ⊢
    rw [← hlen]
    split
    · exact Sim.val1 (_root_.Aux.M10PartD.list_rel_el he n (by assumption)) hs
    · exact Sim.abort hs
  · rintro k x y z env s ⟨ih3,ih2,ih1⟩ env2 t1 he hs
    exact sim_if G (ih1 env2 t1 he hs)
      (fun a b s' t' e1 _ hs' h _ => ih2 _ _ _ ⟨e1,rfl,h⟩ env2 t' he hs')
      (fun a b s' t' e1 _ hs' h _ h' _ => ih3 _ _ _ ⟨e1,rfl,h,h'⟩ env2 t' he hs')
  · rintro k xs y env s ⟨ih2,ih1⟩ env2 t1 he hs
    have hh : LSim (evaluate ([.Let k xs y],env,s))
        (evaluate ([.Let k (clos_letop.let_op_list xs) (clos_letop.let_op_sing y)],env2,t1)) :=
      sim_let (ih1 env2 t1 he hs) fun vs ws s' t' e1 _ hv hs' =>
        ih2 _ _ _ ⟨e1,rfl⟩ _ t' (_root_.Aux.M10PartD.list_rel_append hv he) hs'
    rw [clos_letop.let_op_list,clos_letop.let_op_list,clos_letop.let_op_sing]
    split
    · rename_i o ho
      rw [← let_op_eval ho]
      exact hh
    · exact hh
  · rintro k x env s ih env2 t1 he hs
    exact sim_raise (ih env2 t1 he hs)
  · rintro k x y env s ⟨ih2,ih1⟩ env2 t1 he hs
    exact sim_handle (ih1 env2 t1 he hs) fun a b s' t' e1 _ hv hs' =>
      ih2 _ _ _ _ ⟨e1,rfl,rfl⟩ _ t' ⟨hv,he⟩ hs'
  · rintro k o xs env s ⟨ihI,ihT,ih1⟩ env2 t1 he hs
    refine sim_op G (ih1 env2 t1 he hs) ?_ ?_
    · intro vs ws s' t' e1 _ hv hs' ho
      have hi := do_install_lemma s' t' _ _ ⟨hs',_root_.Aux.M10PartD.list_rel_reverse hv⟩
      rcases d : do_install (REVERSE vs) s' with ⟨r,u⟩
      rw [d] at hi
      cases r with
      | Rerr e =>
        obtain ⟨f,w,hd,hf,hu⟩ := hi
        rw [hd]; exact Or.inr (Or.inl ⟨_,_,_,_,rfl,rfl,hf,hu⟩)
      | Rval es =>
        obtain ⟨fs,w,hu,hne,hc,hd⟩ := hi
        rw [hd]
        refine Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,hne,?_⟩)
        have hh := ihI _ _ _ _ _ _ ⟨e1,rfl,ho,d,rfl⟩ [] w trivial hu
        rw [show fs = clos_letop.let_op_list es from hc.trans (_root_.Aux.M10PartD.let_op_list_eq es)]
        exact hh
    · intro vs ws s' t' a b e1 _ hv hs' ho d1 _ hab
      exact ihT _ _ _ _ _ ⟨e1,rfl,by rw [ho]; simp,ho,d1,rfl⟩ [b] t' ⟨hab,trivial⟩ hs'
  · intro nm loc ns n e env s env2 t1 he hs
    change LSim _ (evaluate ([.Fn nm loc ns n (clos_letop.let_op_sing e)],env2,t1))
    rw [evaluate_def.2.2.2.2.2.2.2.2.1,evaluate_def.2.2.2.2.2.2.2.2.1]
    have hm : t1.max_app = s.max_app := hs.2.2.2.1
    rw [hm]
    split
    · cases ns with
      | none => exact Sim.val1 (v_rel.closure _ _ (letop_vs he) clos_letopProof.Aux.vs.nil rfl) hs
      | some ns =>
        have hh := lookup_vars_lemma ns env env2 he
        dsimp only
        cases hl : misc.lookup_vars ns env with
        | none => rw [hl] at hh; rw [hh]; exact Sim.abort hs
        | some l1 =>
          rw [hl] at hh
          obtain ⟨l2,hr,hl2⟩ := hh
          rw [hl2]
          exact Sim.val1 (v_rel.closure _ _ (letop_vs hr) clos_letopProof.Aux.vs.nil rfl) hs
    · exact Sim.abort hs
  · intro nm loc ns fs e env s ih env2 t1 he hs
    change LSim _ (evaluate ([.Letrec nm loc ns (clos_letop.let_op_let fs) (clos_letop.let_op_sing e)],env2,t1))
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.1,evaluate_def.2.2.2.2.2.2.2.2.2.1]
    have hm : t1.max_app = s.max_app := hs.2.2.2.1
    have hf := letop_fns fs
    have hflen := _root_.Aux.M10PartD.list_rel_length hf
    have hrec {l1 l2 : List v} (h : LIST_REL v_rel l1 l2) :
        LIST_REL v_rel (GENLIST (Recclosure loc [] l1 fs) (LENGTH fs))
          (GENLIST (Recclosure loc [] l2 (clos_letop.let_op_let fs)) (LENGTH fs)) :=
      _root_.Aux.M10PartD.list_rel_genlist _ _ _ fun j _ =>
        v_rel.recclosure _ _ (letop_vs h) clos_letopProof.Aux.vs.nil hf
    rw [hm]
    simp only [letop_every]
    dsimp only [LENGTH] at hrec ⊢
    rw [← hflen]
    split
    · rename_i hev
      cases ns with
      | none =>
        dsimp only
        exact ih _ _ _ ⟨hev,rfl,rfl,rfl⟩ _ t1 (_root_.Aux.M10PartD.list_rel_append (hrec he) he) hs
      | some ns =>
        have hh := lookup_vars_lemma ns env env2 he
        dsimp only
        cases hl : misc.lookup_vars ns env with
        | none => rw [hl] at hh; rw [hh]; exact Sim.abort hs
        | some l1 =>
          rw [hl] at hh
          obtain ⟨l2,hr,hl2⟩ := hh
          rw [hl2]
          exact ih _ _ _ ⟨hev,rfl,rfl,by simp only [hl]; rfl⟩ _ t1 (_root_.Aux.M10PartD.list_rel_append (hrec hr) he) hs
    · exact Sim.abort hs
  · rintro k l x xs env s ⟨ih3,ih2,ih1⟩ env2 t1 he hs
    exact sim_app hs (_root_.Aux.M10PartD.let_op_list_length xs).symm (fun hp => ih1 hp env2 t1 he hs)
      (fun vs ws s' t' hp e1 _ hs' => ih2 _ _ _ ⟨hp,e1,rfl⟩ env2 t' he hs')
      (fun vs ws s' t' a b s'' t'' hp e1 _ e2 _ hv hab hs' => ih3 _ _ _ _ _ _ ⟨hp,e1,rfl,e2,rfl⟩ _ _ _ hab hv hs')
  · rintro k x env s ih env2 t1 he hs
    exact sim_tick G hs fun hz _ => ih hz env2 _ he (G.dec hs 1)
  · rintro k n d xs env s ⟨_,ih1⟩ env2 t1 he hs
    refine sim_call G (ih1 env2 t1 he hs) fun vs ws s' t' e1 _ hv hs' => Or.inl ?_
    exact ⟨(find_code_lemma s' t' d vs hs').1,Or.inr (find_code_lemma s' t' d ws hs').2⟩
  · intro l f s g bs t hf hl hs
    cases bs with
    | nil => exact sim_evapp_nil hf hs
    | cons b bs => exact hl.elim
  · rintro l f a as s ⟨ih2,ih1⟩ g bs t hf hl hs
    refine sim_evapp G hs hl (by simp) ?_
    have hm : t.max_app = s.max_app := hs.2.2.2.1
    rw [hm]
    rcases letop_dest s.max_app l hf hl with ⟨d1,d2⟩ | h | ⟨e,env,rest,e',env',rest',d1,d2,hr,hc,he⟩
    · exact Or.inl ⟨d1,Or.inr d2⟩
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨e,env,rest,e',env',rest',d1,d2,hr,fun hz => ⟨?_,?_⟩⟩)
      · rw [show [e'] = clos_letop.let_op_list [e] from hc]
        exact ih1 _ _ _ _ ⟨d1,rfl,hz⟩ env' _ he (G.dec hs _)
      · intro a b s' t' e1 _ hab hs'
        exact ih2 _ _ _ _ _ _ _ _ _ ⟨d1,rfl,hz,e1,rfl,rfl,rfl⟩ _ _ _ hab hr hs'

end Aux.M10PartF

namespace clos_letopProof
open HOL closLang closSem closProps backend_common backendProps

/- HOL4: (!xs env1 (s1:('c,'ffi) closSem$state) res1 s2 ys env2 t1.
      evaluate (xs, env1, s1) = (res1, s2) /\
      LIST_REL v_rel env1 env2 /\ state_rel s1 t1 /\
      code_rel xs ys ==>
      ?res2 t2.
        evaluate (ys, env2, t1) = (res2, t2) /\
        result_rel (LIST_REL v_rel) v_rel res1 res2 /\
        state_rel s2 t2) /\
   (!loc_opt f1 args1 (s1:('c,'ffi) closSem$state) res1 s2 f2 args2 t1.
      evaluate_app loc_opt f1 args1 s1 = (res1, s2) /\
      v_rel f1 f2 /\ LIST_REL v_rel args1 args2 /\
      state_rel s1 t1 ==>
      ?res2 t2.
        evaluate_app loc_opt f2 args2 t1 = (res2, t2) /\
        result_rel (LIST_REL v_rel) v_rel res1 res2 /\
        state_rel s2 t2) -/
theorem evaluate_let_op {κ φ : Type} :
    (∀xs env1 (s1 : state κ φ) res1 s2 ys env2 t1,
         evaluate (xs,env1,s1) = (res1,s2) ∧ LIST_REL v_rel env1 env2 ∧ state_rel s1 t1 ∧ code_rel xs ys →
         ∃res2 t2, evaluate (ys,env2,t1) = (res2,t2) ∧ semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel res1 res2 ∧ state_rel s2 t2) ∧
      ∀loc_opt f1 args1 (s1 : state κ φ) res1 s2 f2 args2 t1,
        evaluate_app loc_opt f1 args1 s1 = (res1,s2) ∧ v_rel f1 f2 ∧ LIST_REL v_rel args1 args2 ∧ state_rel s1 t1 →
        ∃res2 t2,
          evaluate_app loc_opt f2 args2 t1 = (res2,t2) ∧ semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel res1 res2 ∧ state_rel s2 t2 := by
  constructor
  · rintro xs env1 s1 res1 s2 ys env2 t1 ⟨h1,h2,h3,h4⟩
    have h := _root_.Aux.M10PartF.letop_sim.1 (xs,env1,s1) env2 t1 h2 h3
    rw [show ys = clos_letop.let_op_list xs from h4.trans (_root_.Aux.M10PartD.let_op_list_eq xs)]
    exact h.out h1 (fun h => h.elim)
  · rintro l f1 args1 s1 res1 s2 f2 args2 t1 ⟨h1,h2,h3,h4⟩
    have h := _root_.Aux.M10PartF.letop_sim.2 l f1 args1 s1 f2 args2 t1 h2 h3 h4
    rw [h1] at h
    rcases h with ⟨h,_⟩ | ⟨h,h'⟩
    · exact h.elim
    · exact ⟨_,_,rfl,h,h'⟩

/- HOL4: !xs env1 (s1:('c,'ffi) closSem$state) res1 s2 env2 t1.
       evaluate (xs, env1, s1) = (res1, s2) /\
       LIST_REL v_rel env1 env2 /\ state_rel s1 t1 ==>
       ?res2 t2.
         evaluate (let_op xs, env2, t1) = (res2, t2) /\
         result_rel (LIST_REL v_rel) v_rel res1 res2 /\
         state_rel s2 t2 -/
theorem let_op_correct {κ φ : Type} :
    ∀xs env1 (s1 : state κ φ) res1 s2 env2 t1,
        evaluate (xs,env1,s1) = (res1,s2) ∧ LIST_REL v_rel env1 env2 ∧ state_rel s1 t1 →
        ∃res2 t2, evaluate (let_op xs,env2,t1) = (res2,t2) ∧ semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel res1 res2 ∧ state_rel s2 t2 := by
  rintro xs env1 s1 res1 s2 env2 t1 ⟨h1,h2,h3⟩
  exact evaluate_let_op.1 xs env1 s1 res1 s2 (let_op xs) env2 t1 ⟨h1,h2,h3,rfl⟩

/- HOL4: semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (pure_cc compile_inc cc) pe xs <> Fail ==>
   (!n. SND (SND (co n)) = []) /\ 1 <= max_app ==>
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     (pure_co compile_inc o co) cc pe (let_op xs) =
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (pure_cc compile_inc cc) pe xs -/
theorem semantics_let_op {κ φ : Type} (io : ffi.ffi_state φ) (max_app : Nat)
    (co : clos_co κ) (cc : clos_cc κ)
    (pe : Nat → Nat → Prop) (xs : List exp) :
    semantics io max_app FEMPTY co (pure_cc (clos_letop.compile_inc : clos_prog → clos_prog) cc) pe xs ≠ ffi.Fail →
      (∀n, Prod.snd (Prod.snd (co n)) = []) ∧ 1 ≤ max_app →
      semantics io max_app FEMPTY (pure_co (clos_letop.compile_inc : clos_prog → clos_prog) ∘ co) cc pe (let_op xs) =
      semantics io max_app FEMPTY co (pure_cc (clos_letop.compile_inc : clos_prog → clos_prog) cc) pe xs := by
  rintro hn ⟨ho,hm⟩
  have hi (k : Nat) : state_rel
      (initial_state io max_app FEMPTY co (pure_cc clos_letop.compile_inc cc) pe k)
      (initial_state io max_app FEMPTY (pure_co clos_letop.compile_inc ∘ co) cc pe k) := by
    refine ⟨ho,rfl,rfl,rfl,hm,rfl,rfl,?_,?_,rfl,rfl,rfl⟩
    · simp [initial_state,LIST_REL]
    · simp [initial_state,FMAP_REL,FEMPTY,FDOM,FLOOKUP]
  apply closProps.IMP_semantics_eq (rel := fun _ _ _ _ _ _ _ _ => True) ⟨?_,hn⟩ trivial
  rintro k res s ⟨he,_,_⟩
  obtain ⟨res',t,ht,hr,hs⟩ := let_op_correct xs [] _ res s [] _ ⟨he,by simp [LIST_REL],hi k⟩
  refine ⟨0,res',t,by simpa using ht,?_,hs.2.2.2.2.2.2.1.symm⟩
  cases res with
  | Rval vs => cases res' <;> simp_all [semanticPrimitivesProps.result_rel]
  | Rerr err =>
    cases res' with
    | Rval vs => simp [semanticPrimitivesProps.result_rel] at hr
    | Rerr err' =>
      cases err <;> cases err' <;> simp_all [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel]

/- HOL4: !k l x. var_list k l x ==> code_locs l = [] -/
theorem var_list_IMP_code_locs {α : Type} :
    ∀k l (x : List α), var_list k l x → code_locs l = [] := by
  intro k l
  induction l generalizing k with
  | nil => intros; simp [code_locs]
  | cons e es ih =>
    intro x h
    cases x with
    | nil => cases e <;> simp_all [var_list, clos_letop.var_list]
    | cons a x =>
      cases e <;> simp_all [var_list, clos_letop.var_list]
      rw [code_locs_cons]
      simp [code_locs, ih _ _ h.2]

/- HOL4: !k l x. var_list k (let_op l) x ==> code_locs l = [] -/
theorem var_list_let_op_IMP_code_locs {α : Type} :
    ∀k l (x : List α), var_list k (let_op l) x → code_locs l = [] := by
  have h : ∀ k l (x : List α),
      var_list k (clos_letop.let_op_list l) x → code_locs l = [] := by
    intro k l
    induction l generalizing k with
    | nil => intros; simp [code_locs]
    | cons e es ih =>
      intro xs hv
      cases he : clos_letop.let_op_sing e <;>
        cases xs <;> simp only [clos_letop.let_op_list, he, var_list, clos_letop.var_list] at hv
      all_goals try contradiction
      have ee := _root_.Aux.M10PartD.let_op_sing_eq_var _ _ _ he
      subst e
      rw [code_locs_cons, code_locs, ih _ _ hv.2]
      rfl
  simpa [let_op, _root_.Aux.M10PartD.let_op_list_eq] using h

/- HOL4: !xs. code_locs (let_op xs) = code_locs xs -/
theorem code_locs_let_op :
    ∀xs, code_locs (let_op xs) = code_locs xs := by
  have h := clos_letop.let_op_sing.mutual_induct
    (motive_1 := fun e => code_locs [clos_letop.let_op_sing e] = code_locs [e])
    (motive_2 := fun fs => code_locs (MAP Prod.snd (clos_letop.let_op_let fs)) =
      code_locs (MAP Prod.snd fs))
    (motive_3 := fun es => code_locs (clos_letop.let_op_list es) = code_locs es)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es
    simpa [let_op, _root_.Aux.M10PartD.let_op_list_eq] using h.2.2 es
  all_goals try { solve | (intros; simp_all [clos_letop.let_op_sing, clos_letop.let_op_list,
    clos_letop.let_op_let, code_locs, LENGTH, _root_.Aux.M10PartD.let_op_let_length]) }
  · intro t xs y
    dsimp only
    intro o hd hi hy
    rcases dest_op_SOME_IMP _ _ _ hd with ⟨t', vs, he, hv⟩
    have hh := var_list_IMP_code_locs _ _ _ hv
    have hb : code_locs [y] = [] := by
      rw [← hy, he, code_locs]
      exact hh
    simp only [clos_letop.let_op_sing, hd, code_locs, hi, hb, List.append_nil]
  · intro t xs y
    dsimp only
    intro hd hi hy
    simp only [clos_letop.let_op_sing, hd, code_locs, hi, hy]
  · intro t l w fs x hf hx
    have hl : LENGTH (clos_letop.let_op_let fs) = LENGTH fs :=
      _root_.Aux.M10PartD.let_op_let_length fs
    cases l <;> simp only [clos_letop.let_op_sing, code_locs, hf, hx, hl]
  · intro t l w a x hx
    cases l <;> simp only [clos_letop.let_op_sing, code_locs, hx]
  · intro x xs hx hs
    simp only [clos_letop.let_op_list]
    rw [code_locs_cons, code_locs_cons x, hx, hs]
  · intro a x xs hx hs
    simp only [clos_letop.let_op_let, MAP, List.map_cons, Prod.snd]
    rw [code_locs_cons, code_locs_cons x, hx, hs]

/- HOL4: ∀es. every_Fn_SOME (let_op es) ⇔ every_Fn_SOME es -/
theorem let_op_every_Fn_SOME :
    ∀es, every_Fn_SOME (let_op es) ↔ every_Fn_SOME es := by
  have hc (e : exp) (es : List exp) :
      every_Fn_SOME (e::es) ↔ every_Fn_SOME [e] ∧ every_Fn_SOME es := by
    cases es <;> simp [every_Fn_SOME]
  have h := clos_letop.let_op_sing.mutual_induct
    (motive_1 := fun e => every_Fn_SOME [clos_letop.let_op_sing e] ↔ every_Fn_SOME [e])
    (motive_2 := fun fs => every_Fn_SOME (MAP Prod.snd (clos_letop.let_op_let fs)) ↔
      every_Fn_SOME (MAP Prod.snd fs))
    (motive_3 := fun es => every_Fn_SOME (clos_letop.let_op_list es) ↔ every_Fn_SOME es)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es
    simpa [let_op, _root_.Aux.M10PartD.let_op_list_eq] using h.2.2 es
  all_goals try { solve | (intros; clear hc; simp_all [clos_letop.let_op_sing, clos_letop.let_op_list,
    clos_letop.let_op_let, every_Fn_SOME]) }
  · intro t xs y
    dsimp only
    intro o hd hi hy
    rcases dest_op_SOME_IMP _ _ _ hd with ⟨t', vs, he, hv⟩
    have hh : every_Fn_SOME vs := (every_Fn_SOME_EVERY vs).mpr
      (_root_.Aux.M10PartD.var_list_every _ (by intros; simp [every_Fn_SOME]) _ _ _ hv)
    have hb : every_Fn_SOME [y] := hy.mp (by simpa [he, every_Fn_SOME] using hh)
    simp only [clos_letop.let_op_sing, hd, every_Fn_SOME]
    rw [hi]
    simp [hb]
  · intro t xs y
    dsimp only
    intro hd hi hy
    simp only [clos_letop.let_op_sing, hd, every_Fn_SOME]
    rw [hi, hy]
  · intro x xs hx hs
    simp only [clos_letop.let_op_list]
    rw [hc, hc x, hx, hs]
  · intro a x xs hx hs
    simp only [clos_letop.let_op_let, MAP, List.map_cons, Prod.snd]
    rw [hc, hc x, hx, hs]

/- HOL4: ∀es. every_Fn_vs_NONE (let_op es) ⇔ every_Fn_vs_NONE es -/
theorem let_op_every_Fn_vs_NONE :
    ∀es, every_Fn_vs_NONE (let_op es) ↔ every_Fn_vs_NONE es := by
  have hc (e : exp) (es : List exp) :
      every_Fn_vs_NONE (e::es) ↔ every_Fn_vs_NONE [e] ∧ every_Fn_vs_NONE es := by
    cases es <;> simp [every_Fn_vs_NONE]
  have h := clos_letop.let_op_sing.mutual_induct
    (motive_1 := fun e => every_Fn_vs_NONE [clos_letop.let_op_sing e] ↔ every_Fn_vs_NONE [e])
    (motive_2 := fun fs => every_Fn_vs_NONE (MAP Prod.snd (clos_letop.let_op_let fs)) ↔
      every_Fn_vs_NONE (MAP Prod.snd fs))
    (motive_3 := fun es => every_Fn_vs_NONE (clos_letop.let_op_list es) ↔ every_Fn_vs_NONE es)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es
    simpa [let_op, _root_.Aux.M10PartD.let_op_list_eq] using h.2.2 es
  all_goals try { solve | (intros; clear hc; simp_all [clos_letop.let_op_sing, clos_letop.let_op_list,
    clos_letop.let_op_let, every_Fn_vs_NONE]) }
  · intro t xs y
    dsimp only
    intro o hd hi hy
    rcases dest_op_SOME_IMP _ _ _ hd with ⟨t', vs, he, hv⟩
    have hh : every_Fn_vs_NONE vs := (every_Fn_vs_NONE_EVERY vs).mpr
      (_root_.Aux.M10PartD.var_list_every _ (by intros; simp [every_Fn_vs_NONE]) _ _ _ hv)
    have hb : every_Fn_vs_NONE [y] := hy.mp (by simpa [he, every_Fn_vs_NONE] using hh)
    simp only [clos_letop.let_op_sing, hd, every_Fn_vs_NONE]
    rw [hi]
    simp [hb]
  · intro t xs y
    dsimp only
    intro hd hi hy
    simp only [clos_letop.let_op_sing, hd, every_Fn_vs_NONE]
    rw [hi, hy]
  · intro x xs hx hs
    simp only [clos_letop.let_op_list]
    rw [hc, hc x, hx, hs]
  · intro a x xs hx hs
    simp only [clos_letop.let_op_let, MAP, List.map_cons, Prod.snd]
    rw [hc, hc x, hx, hs]

/- HOL4: EVERY f (let_op [x]) = f (HD (let_op [x])) -/
theorem EVERY_let_op_sing (f : exp → Prop) (x : exp) :
    EVERY f (let_op [x]) ↔ f (HD (let_op [x])) := by
  simp [let_op, clos_letop.let_op, EVERY, HD]

/- HOL4: !n l m. var_list n l m ==> EVERY no_Labels l /\ EVERY (obeys_max_app k) l -/
theorem var_list_no_Labels {α : Type} (k : Nat) :
    ∀n l (m : List α), var_list n l m → EVERY no_Labels l ∧ EVERY (obeys_max_app k) l := by
  intro n l
  induction l generalizing n with
  | nil => intros; exact ⟨trivial,trivial⟩
  | cons e es ih =>
    intro m h
    cases m with
    | nil => cases e <;> simp_all [var_list, clos_letop.var_list]
    | cons a m =>
      cases e <;> simp_all [var_list, clos_letop.var_list]
      have hh := ih _ _ h.2
      simpa [EVERY, no_Labels, obeys_max_app] using hh

/- HOL4: ∀es. EVERY (obeys_max_app k) (let_op es) ⇔ EVERY (obeys_max_app k) es -/
theorem let_op_obeys_max_app (k : Nat) :
    ∀es, EVERY (obeys_max_app k) (let_op es) ↔ EVERY (obeys_max_app k) es := by
  have h := clos_letop.let_op_sing.mutual_induct
    (motive_1 := fun e => obeys_max_app k (clos_letop.let_op_sing e) ↔ obeys_max_app k e)
    (motive_2 := fun fs =>
      (∀ f ∈ clos_letop.let_op_let fs, obeys_max_app k f.2) ↔ ∀ f ∈ fs, obeys_max_app k f.2)
    (motive_3 := fun es =>
      (∀ e ∈ clos_letop.let_op_list es, obeys_max_app k e) ↔ ∀ e ∈ es, obeys_max_app k e)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es
    simpa [let_op, _root_.Aux.M10PartD.let_op_list_eq,
      _root_.Aux.M10PartD.every_iff] using h.2.2 es
  all_goals try { intros; simp_all [clos_letop.let_op_sing, clos_letop.let_op_list,
    clos_letop.let_op_let, obeys_max_app, LENGTH, _root_.Aux.M10PartD.let_op_list_length] }
  · intro t xs y
    dsimp only
    intro o hd hi hy
    rcases dest_op_SOME_IMP _ _ _ hd with ⟨t', vs, he, hv⟩
    have hh := (var_list_no_Labels k _ _ _ hv).2
    have hb : obeys_max_app k (clos_letop.let_op_sing y) := by
      rw [he, obeys_max_app]
      exact (_root_.Aux.M10PartD.every_iff _ _).mp hh
    simp only [clos_letop.let_op_sing, hd, obeys_max_app]
    rw [hi]
    simp [hy.mp hb]
  · intro t xs y
    dsimp only
    intro hd hi hy
    simp only [clos_letop.let_op_sing, hd, obeys_max_app]
    rw [hi, hy]

/- HOL4: ∀es. EVERY no_Labels (let_op es) ⇔ EVERY no_Labels es -/
theorem let_op_no_Labels :
    ∀es, EVERY no_Labels (let_op es) ↔ EVERY no_Labels es := by
  have h := clos_letop.let_op_sing.mutual_induct
    (motive_1 := fun e => no_Labels (clos_letop.let_op_sing e) ↔ no_Labels e)
    (motive_2 := fun fs =>
      (∀ f ∈ clos_letop.let_op_let fs, no_Labels f.2) ↔ ∀ f ∈ fs, no_Labels f.2)
    (motive_3 := fun es =>
      (∀ e ∈ clos_letop.let_op_list es, no_Labels e) ↔ ∀ e ∈ es, no_Labels e)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es
    simpa [let_op, _root_.Aux.M10PartD.let_op_list_eq,
      _root_.Aux.M10PartD.every_iff] using h.2.2 es
  all_goals try { intros; simp_all [clos_letop.let_op_sing, clos_letop.let_op_list,
    clos_letop.let_op_let, no_Labels] }
  · intro t xs y
    dsimp only
    intro o hd hi hy
    rcases dest_op_SOME_IMP _ _ _ hd with ⟨t', vs, he, hv⟩
    have hh := (var_list_no_Labels 0 _ _ _ hv).1
    have hb : no_Labels (clos_letop.let_op_sing y) ↔ ∀ n, o ≠ Label n := by
      rw [he, no_Labels]
      exact ⟨And.left, fun h => ⟨h, (_root_.Aux.M10PartD.every_iff _ _).mp hh⟩⟩
    simp only [clos_letop.let_op_sing, hd]
    simp only [no_Labels]
    rw [hi, ← hy, hb]
    exact and_comm
  · intro t xs y
    dsimp only
    intro hd hi hy
    simp only [clos_letop.let_op_sing, hd, no_Labels]
    rw [hi, hy]

/- HOL4: ∀x y z. var_list x y z ⇒ app_call_dests a y = {} -/
theorem var_list_app_call_dests {α : Type} (a : Option Prop) :
    ∀x y (z : List α), var_list x y z → app_call_dests a y = EMPTY := by
  intro n es
  induction es generalizing n with
  | nil => intros; simp [app_call_dests]
  | cons e es ih =>
    intro zs h
    cases zs with
    | nil => cases e <;> simp_all [var_list, clos_letop.var_list]
    | cons z zs =>
      cases e <;> simp_all [var_list, clos_letop.var_list]
      cases es with
      | nil => simp [app_call_dests]
      | cons e es =>
        rw [app_call_dests, app_call_dests, ih _ _ h.2]
        funext k
        simp [UNION, EMPTY]

/- HOL4: ∀es. app_call_dests x (let_op es) = app_call_dests x es -/
theorem let_op_app_call_dests (x : Option Prop) :
    ∀es, app_call_dests x (let_op es) = app_call_dests x es := by
  have h := clos_letop.let_op_sing.mutual_induct
    (motive_1 := fun e => app_call_dests x [clos_letop.let_op_sing e] = app_call_dests x [e])
    (motive_2 := fun fs => app_call_dests x (MAP Prod.snd (clos_letop.let_op_let fs)) =
      app_call_dests x (MAP Prod.snd fs))
    (motive_3 := fun es => app_call_dests x (clos_letop.let_op_list es) = app_call_dests x es)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es
    simpa [let_op, _root_.Aux.M10PartD.let_op_list_eq] using h.2.2 es
  all_goals try { solve | (intros; simp_all [clos_letop.let_op_sing, clos_letop.let_op_list,
    clos_letop.let_op_let, app_call_dests]) }
  · intro t xs y
    dsimp only
    intro o hd hi hy
    rcases dest_op_SOME_IMP _ _ _ hd with ⟨t', vs, he, hv⟩
    have hh := var_list_app_call_dests x _ _ _ hv
    have hb : app_call_dests x [y] = EMPTY := by
      rw [← hy, he, app_call_dests]
      exact hh
    simp only [clos_letop.let_op_sing, hd, app_call_dests, hi, hb]
    funext k
    simp [UNION, EMPTY]
  · intro t xs y
    dsimp only
    intro hd hi hy
    simp only [clos_letop.let_op_sing, hd, app_call_dests, hi, hy]
  · intro t k l es hs
    by_cases hx : x = some False <;> simp_all [clos_letop.let_op_sing, app_call_dests]
  · intro t l e es he hs
    cases l <;> by_cases hx : x = some True <;>
      simp_all [clos_letop.let_op_sing, app_call_dests]
  · intro e es he hs
    simp only [clos_letop.let_op_list]
    rw [app_call_dests_cons, app_call_dests_cons es e, he, hs]
  · intro a e es he hs
    simp only [clos_letop.let_op_let, MAP, List.map_cons]
    rw [app_call_dests_cons, app_call_dests_cons (List.map Prod.snd es) e, he, hs]

/- HOL4: ∀n x y. var_list n x y ⇒ BIGUNION (set (MAP get_code_labels x)) = {} -/
theorem var_list_code_labels_imp {α : Type} :
    ∀n x (y : List α), var_list n x y → BIGUNION (LIST_TO_SET (MAP get_code_labels x)) = EMPTY := by
  intro n es
  induction es generalizing n with
  | nil => intros; funext k; simp [MAP, BIGUNION, LIST_TO_SET, EMPTY]
  | cons e es ih =>
    intro zs h
    cases zs with
    | nil => cases e <;> simp_all [var_list, clos_letop.var_list]
    | cons z zs =>
      cases e <;> simp_all [var_list, clos_letop.var_list]
      have hh := ih _ _ h.2
      funext k
      have ht := congrFun hh k
      simpa [MAP, BIGUNION, LIST_TO_SET, get_code_labels, EMPTY] using ht

/- HOL4: ∀es. MAP get_code_labels (clos_letop$let_op es) = MAP get_code_labels es -/
theorem let_op_get_code_labels :
    ∀es, MAP get_code_labels (let_op es) = MAP get_code_labels es := by
  have h := clos_letop.let_op_sing.mutual_induct
    (motive_1 := fun e => get_code_labels (clos_letop.let_op_sing e) = get_code_labels e)
    (motive_2 := fun fs =>
      (clos_letop.let_op_let fs).map (fun f => get_code_labels f.2) = fs.map (fun f => get_code_labels f.2))
    (motive_3 := fun es => MAP get_code_labels (clos_letop.let_op_list es) = MAP get_code_labels es)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es
    simpa [let_op, _root_.Aux.M10PartD.let_op_list_eq] using h.2.2 es
  all_goals try { solve | (intros; simp_all [clos_letop.let_op_sing, clos_letop.let_op_list,
    clos_letop.let_op_let, get_code_labels, MAP, LENGTH, _root_.Aux.M10PartD.let_op_let_length]) }
  · intro t xs y
    dsimp only
    intro o hd hi hy
    rcases dest_op_SOME_IMP _ _ _ hd with ⟨t', vs, he, hv⟩
    have hh := var_list_code_labels_imp _ _ _ hv
    have hb : get_code_labels y = assign_get_code_label o := by
      rw [← hy, he, get_code_labels]
      change UNION (BIGUNION (LIST_TO_SET (MAP get_code_labels vs))) _ = _
      rw [hh]
      funext k
      simp [UNION, EMPTY]
    simp only [clos_letop.let_op_sing, hd, get_code_labels, hb]
    change UNION (BIGUNION (LIST_TO_SET (MAP get_code_labels (clos_letop.let_op_list xs)))) _ = _
    rw [hi]
  · intro t xs y
    dsimp only
    intro hd hi hy
    simp only [clos_letop.let_op_sing, hd, get_code_labels, hy]
    change UNION (BIGUNION (LIST_TO_SET (MAP get_code_labels (clos_letop.let_op_list xs)))) _ = _
    rw [hi]
  · intro t l e es he hs
    cases l <;> simp [clos_letop.let_op_sing, get_code_labels, he, hs, MAP] at *
  · intro t l w fs e hf he
    have hl : LENGTH (clos_letop.let_op_let fs) = LENGTH fs :=
      _root_.Aux.M10PartD.let_op_let_length fs
    cases l <;> simp only [clos_letop.let_op_sing, get_code_labels, hf, he, hl]
  · intro t l w a e he
    cases l <;> simp only [clos_letop.let_op_sing, get_code_labels, he]

end clos_letopProof
