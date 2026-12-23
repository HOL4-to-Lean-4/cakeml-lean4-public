/-
  Auxiliary (certificates of the translated programs, part A): unchecked arithmetic and pointer equality tests of
  the translator test.
-/
import CakeML.Aux.MCUPartA.TestRules

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE
open ml_translator_test
  (smallnum_div_test_v smallint_div_test_v smallnum_add_vec_test_v smallint_lt_vec_test_v smallnum_sub_pre_test_v
   smallnum_div_pre_test_v smallnum_mod_pre_test_v smallint_div_pre_test_v smallint_mod_pre_test_v
   smallnum_sub_str_pre_test_v smallnum_div_str_pre_test_v smallnum_mod_str_pre_test_v smallint_div_str_pre_test_v
   smallint_mod_str_pre_test_v smallint_lt_str_pre_test_v
   smallnum_div_test smallint_div_test smallnum_add_vec_test smallint_lt_vec_test smallnum_sub_pre_test
   smallnum_div_pre_test smallnum_mod_pre_test smallint_div_pre_test smallint_mod_pre_test
   smallnum_sub_str_pre_test smallnum_div_str_pre_test smallnum_mod_str_pre_test smallint_div_str_pre_test
   smallint_mod_str_pre_test smallint_lt_str_pre_test
   smallnum_div_test_side smallint_div_test_side smallnum_add_vec_test_side smallint_lt_vec_test_side
   smallnum_sub_pre_test_side smallnum_div_pre_test_side smallnum_mod_pre_test_side smallint_div_pre_test_side
   smallint_mod_pre_test_side smallnum_sub_str_pre_test_side smallnum_div_str_pre_test_side
   smallnum_mod_str_pre_test_side smallint_div_str_pre_test_side smallint_mod_str_pre_test_side
   smallint_lt_str_pre_test_side
   ptr_eq_fast_eq ptr_eq_fast_eq_v ptr_eq_pre_test ptr_eq_pre_test_v ptr_eq_pair_fast ptr_eq_pair_fast_v
   ptr_eq_guard_fast ptr_eq_guard_fast_v ptr_eq_many_guard_fast ptr_eq_many_guard_fast_v
   ptr_eq_grouped_guard_fast ptr_eq_grouped_guard_fast_v ptr_eq_conj_pre_test ptr_eq_conj_pre_test_v
   ptr_eq_conj_pre_test_side)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type}

theorem t_numdiv (x y : Nat) (h : smallnum_div_test_side x y) :
    Ap (NUM x) (Ap (NUM y) (NUM (smallnum_div_test x y))) smallnum_div_test_v :=
  clE fun _ h1 => funE fun _ h2 => Eval_smallnum_div _ _ _ _ _ (varE rfl h1) (varE rfl h2) h

theorem t_intdiv (x y : Int) (h : smallint_div_test_side x y) :
    Ap (INT x) (Ap (INT y) (INT (smallint_div_test x y))) smallint_div_test_v :=
  clE fun _ h1 => funE fun _ h2 => Eval_smallint_div _ _ _ _ _ (varE rfl h1) (varE rfl h2) h

theorem t_addvec (A : α → v → Prop) (x y : Nat) (w : regexp_compiler.vector α) (h : smallnum_add_vec_test_side x y w) :
    Ap (NUM x) (Ap (NUM y) (Ap (VECTOR_TYPE A w) (NUM (smallnum_add_vec_test x y w)))) smallnum_add_vec_test_v :=
  clE fun _ h1 => funE fun _ h2 => funE fun _ h3 =>
    Eval_smallnum_add_vec _ _ _ _ _ _ A _ (varE rfl h1) (varE rfl h2) (varE rfl h3) h

theorem t_ltvec (A : α → v → Prop) (x y : Int) (w : regexp_compiler.vector α) (h : smallint_lt_vec_test_side x y w) :
    Ap (INT x) (Ap (INT y) (Ap (VECTOR_TYPE A w) (BOOL (smallint_lt_vec_test x y w)))) smallint_lt_vec_test_v :=
  clE fun _ h1 => funE fun _ h2 => funE fun _ h3 =>
    Eval_smallint_lt_vec _ _ _ _ _ _ A _ (varE rfl h1) (varE rfl h2) (varE rfl h3) h

theorem t_subpre (x y : Nat) (w : regexp_compiler.vector Nat) (h : smallnum_sub_pre_test_side x y w) :
    Ap (NUM x) (Ap (NUM y) (Ap (VECTOR_TYPE NUM w) (PAIR_TYPE NUM NUM (smallnum_sub_pre_test x y w))))
      smallnum_sub_pre_test_v :=
  clE fun _ h1 => funE fun _ h2 => funE fun _ h3 => pairE
    (Eval_smallnum_sub _ _ _ _ _ (varE rfl h1) (varE rfl h2) ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
    (Eval_smallnum_sub_vec _ _ _ _ _ _ NUM _ (varE rfl h1) (varE rfl h2) (varE rfl h3) ⟨h.1, h.2.1, h.2.2.1⟩)

theorem t_divpre (x y : Nat) (w : regexp_compiler.vector Nat) (h : smallnum_div_pre_test_side x y w) :
    Ap (NUM x) (Ap (NUM y) (Ap (VECTOR_TYPE NUM w) (PAIR_TYPE NUM NUM (smallnum_div_pre_test x y w))))
      smallnum_div_pre_test_v :=
  clE fun _ h1 => funE fun _ h2 => funE fun _ h3 => pairE
    (Eval_smallnum_div _ _ _ _ _ (varE rfl h1) (varE rfl h2) ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
    (Eval_smallnum_div_vec _ _ _ _ _ _ NUM _ (varE rfl h1) (varE rfl h2) (varE rfl h3) ⟨h.1, h.2.1, h.2.2.1⟩)

theorem t_modpre (x y : Nat) (w : regexp_compiler.vector Nat) (h : smallnum_mod_pre_test_side x y w) :
    Ap (NUM x) (Ap (NUM y) (Ap (VECTOR_TYPE NUM w) (PAIR_TYPE NUM NUM (smallnum_mod_pre_test x y w))))
      smallnum_mod_pre_test_v :=
  clE fun _ h1 => funE fun _ h2 => funE fun _ h3 => pairE
    (Eval_smallnum_mod _ _ _ _ _ (varE rfl h1) (varE rfl h2) ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
    (Eval_smallnum_mod_vec _ _ _ _ _ _ NUM _ (varE rfl h1) (varE rfl h2) (varE rfl h3) ⟨h.1, h.2.1, h.2.2.1⟩)

theorem t_idivpre (x y : Int) (w : regexp_compiler.vector Nat) (h : smallint_div_pre_test_side x y w) :
    Ap (INT x) (Ap (INT y) (Ap (VECTOR_TYPE NUM w) (PAIR_TYPE INT INT (smallint_div_pre_test x y w))))
      smallint_div_pre_test_v :=
  clE fun _ h1 => funE fun _ h2 => funE fun _ h3 => pairE
    (Eval_smallint_div _ _ _ _ _ (varE rfl h1) (varE rfl h2)
      ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
    (Eval_smallint_div_vec _ _ _ _ _ _ NUM _ (varE rfl h1) (varE rfl h2) (varE rfl h3)
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)

theorem t_imodpre (x y : Int) (w : regexp_compiler.vector Nat) (h : smallint_mod_pre_test_side x y w) :
    Ap (INT x) (Ap (INT y) (Ap (VECTOR_TYPE NUM w) (PAIR_TYPE INT INT (smallint_mod_pre_test x y w))))
      smallint_mod_pre_test_v :=
  clE fun _ h1 => funE fun _ h2 => funE fun _ h3 => pairE
    (Eval_smallint_mod _ _ _ _ _ (varE rfl h1) (varE rfl h2) ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
    (Eval_smallint_mod_vec _ _ _ _ _ _ NUM _ (varE rfl h1) (varE rfl h2) (varE rfl h3) ⟨h.1, h.2.1, h.2.2.1⟩)

theorem t_substr (x y : Nat) (w : mlstring) (h : smallnum_sub_str_pre_test_side x y w) :
    Ap (NUM x) (Ap (NUM y) (Ap (STRING_TYPE w) (NUM (smallnum_sub_str_pre_test x y w)))) smallnum_sub_str_pre_test_v :=
  clE fun _ h1 => funE fun _ h2 => funE fun _ h3 =>
    Eval_smallnum_sub_str _ _ _ _ _ _ _ (varE rfl h1) (varE rfl h2) (varE rfl h3) h

theorem t_divstr (x y : Nat) (w : mlstring) (h : smallnum_div_str_pre_test_side x y w) :
    Ap (NUM x) (Ap (NUM y) (Ap (STRING_TYPE w) (NUM (smallnum_div_str_pre_test x y w)))) smallnum_div_str_pre_test_v :=
  clE fun _ h1 => funE fun _ h2 => funE fun _ h3 =>
    Eval_smallnum_div_str _ _ _ _ _ _ _ (varE rfl h1) (varE rfl h2) (varE rfl h3) h

theorem t_modstr (x y : Nat) (w : mlstring) (h : smallnum_mod_str_pre_test_side x y w) :
    Ap (NUM x) (Ap (NUM y) (Ap (STRING_TYPE w) (NUM (smallnum_mod_str_pre_test x y w)))) smallnum_mod_str_pre_test_v :=
  clE fun _ h1 => funE fun _ h2 => funE fun _ h3 =>
    Eval_smallnum_mod_str _ _ _ _ _ _ _ (varE rfl h1) (varE rfl h2) (varE rfl h3) h

theorem t_idivstr (x y : Int) (w : mlstring) (h : smallint_div_str_pre_test_side x y w) :
    Ap (INT x) (Ap (INT y) (Ap (STRING_TYPE w) (INT (smallint_div_str_pre_test x y w)))) smallint_div_str_pre_test_v :=
  clE fun _ h1 => funE fun _ h2 => funE fun _ h3 =>
    Eval_smallint_div_str _ _ _ _ _ _ _ (varE rfl h1) (varE rfl h2) (varE rfl h3) h

theorem t_imodstr (x y : Int) (w : mlstring) (h : smallint_mod_str_pre_test_side x y w) :
    Ap (INT x) (Ap (INT y) (Ap (STRING_TYPE w) (INT (smallint_mod_str_pre_test x y w)))) smallint_mod_str_pre_test_v :=
  clE fun _ h1 => funE fun _ h2 => funE fun _ h3 =>
    Eval_smallint_mod_str _ _ _ _ _ _ _ (varE rfl h1) (varE rfl h2) (varE rfl h3) h

theorem t_iltstr (x y : Int) (w : mlstring) (h : smallint_lt_str_pre_test_side x y w) :
    Ap (INT x) (Ap (INT y) (Ap (STRING_TYPE w) (BOOL (smallint_lt_str_pre_test x y w)))) smallint_lt_str_pre_test_v :=
  clE fun _ h1 => funE fun _ h2 => funE fun _ h3 =>
    Eval_smallint_lt_str _ _ _ _ _ _ _ (varE rfl h1) (varE rfl h2) (varE rfl h3) h

/-! pointer equality: the test may only be true for equal values -/

variable {env : sem_env v} {a b c d e : exp}

/-- the value of a guard: a Boolean that is only true if `p` holds -/
def Guard (p : Prop) (u : v) : Prop := ∃ c, u = Boolv c ∧ (c → p)

theorem ptrG {A : α → v → Prop} {x y : α} (hA : EqualityType A) (h : Eval env a (A x)) (g : Eval env b (A y)) :
    Eval env (App PtrEq [a,b]) (Guard (x = y)) := Eval_PtrEq_guard env a b A x y ⟨h, g⟩ hA
theorem boolG {p : Prop} (h : Eval env a (BOOL p)) : Eval env a (Guard p) := Eval_Bool_guard env a p h
theorem andGG {p q : Prop} (h : Eval env a (Guard p)) (g : Eval env b (Guard q)) :
    Eval env (Log Andalso a b) (Guard (p ∧ q)) := Eval_And_guard env a b p q ⟨h, g⟩
/-- a conditional on a guard: both branches give the result, the first one if the guard is true -/
theorem ifG {T : α → v → Prop} {p : Prop} {x y z : α} (h : Eval env a (Guard p)) (g : Eval env b (T x))
    (k : Eval env c (T y)) (h1 : p → x = z) (h2 : y = z) : Eval env (If a b c) (T z) := by
  subst h2
  have := Eval_PtrEq_If env a b c p T x y ⟨h, g, k⟩ h1
  by_cases hp : p
  · rw [if_pos hp, h1 hp] at this; exact this
  · rw [if_neg hp] at this; exact this

theorem t_ptr1 : Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) BOOL) ptr_eq_fast_eq ptr_eq_fast_eq_v := by
  refine clA fun x _ h1 => funA fun y _ h2 => ?_
  have e : ptr_eq_fast_eq x y = (x = y) := by
    unfold ptr_eq_fast_eq ptr_eq; by_cases h : x = y <;> simp [h]
  rw [e]
  exact ifG (ptrG eqNums (varE rfl h1) (varE rfl h2)) trueE (polyEq eqNums (varE rfl h1) (varE rfl h2))
    (fun h => (eq_true h).symm) rfl

theorem t_ptr2 (x y : Nat) (h : x ≠ y) : Ap (NUM x) (Ap (NUM y) (NUM (ptr_eq_pre_test x y))) ptr_eq_pre_test_v :=
  clE fun _ h1 => funE fun _ h2 => ifG (ptrG eqNum (varE rfl h1) (varE rfl h2)) (varE rfl h1) (succE (varE rfl h2))
    (fun e => (h e).elim) (if_neg h).symm

theorem t_ptr3 : Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) (Arrow NUM (Arrow NUM (PAIR_TYPE (LIST_TYPE NUM) NUM))))
    ptr_eq_pair_fast ptr_eq_pair_fast_v := by
  refine clA fun x _ h1 => funA fun y _ h2 => funA fun m _ h3 => funA fun n _ h4 => ?_
  have e : ptr_eq_pair_fast x y m n = (y, n + 1) := by
    unfold ptr_eq_pair_fast ptr_eq
    split
    · rename_i h; rw [h.1, h.2]
    · rfl
  exact ifG (andGG (ptrG eqNums (varE rfl h1) (varE rfl h2)) (ptrG eqNum (succE (varE rfl h3)) (succE (varE rfl h4))))
    (pairE (varE rfl h1) (succE (varE rfl h3))) (pairE (varE rfl h2) (succE (varE rfl h4)))
    (fun h => by rw [e, h.1, h.2]) e.symm

theorem t_ptr4 : Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) (Arrow BOOL BOOL)) ptr_eq_guard_fast ptr_eq_guard_fast_v := by
  refine clA fun x _ h1 => funA fun y _ h2 => funA fun r _ h3 => ?_
  have e : ptr_eq_guard_fast x y r = (x = y ∧ r) := by
    unfold ptr_eq_guard_fast ptr_eq
    split
    · rename_i h; exact (eq_true h).symm
    · rfl
  rw [e]
  exact ifG (andGG (ptrG eqNums (varE rfl h1) (varE rfl h2)) (boolG (varE rfl h3))) trueE
    (andE (polyEq eqNums (varE rfl h1) (varE rfl h2)) (varE rfl h3)) (fun h => (eq_true h).symm) rfl

theorem t_ptr5 : Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM)
    (Arrow NUM (Arrow NUM (Arrow BOOL (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE (LIST_TYPE NUM) NUM))))))))
    ptr_eq_many_guard_fast ptr_eq_many_guard_fast_v := by
  refine clA fun x _ h1 => funA fun y _ h2 => funA fun z _ h3 => funA fun t _ h4 => funA fun m _ h5 =>
    funA fun n _ h6 => funA fun r _ h7 => ?_
  have e : ptr_eq_many_guard_fast x y z t m n r = (y, t, n) := by
    unfold ptr_eq_many_guard_fast ptr_eq
    split
    · rename_i h; rw [h.1, h.2.1, h.2.2.1]
    · rfl
  exact ifG (andGG (ptrG eqNums (varE rfl h1) (varE rfl h2)) (andGG (ptrG eqNums (varE rfl h3) (varE rfl h4))
      (andGG (ptrG eqNum (varE rfl h5) (varE rfl h6)) (boolG (varE rfl h7)))))
    (pairE (varE rfl h1) (pairE (varE rfl h3) (varE rfl h5))) (pairE (varE rfl h2) (pairE (varE rfl h4) (varE rfl h6)))
    (fun h => by rw [e, h.1, h.2.1, h.2.2.1]) e.symm

theorem t_ptr6 : Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM BOOL)))))
    ptr_eq_grouped_guard_fast ptr_eq_grouped_guard_fast_v := by
  refine clA fun x _ h1 => funA fun y _ h2 => funA fun z _ h3 => funA fun t _ h4 => funA fun m _ h5 =>
    funA fun n _ h6 => ?_
  have e : ptr_eq_grouped_guard_fast x y z t m n = (x = y ∧ z = t ∧ m ≤ n ∧ n ≤ m) := by
    unfold ptr_eq_grouped_guard_fast ptr_eq
    split
    · rename_i h; exact (eq_true ⟨h.1.1, h.1.2, h.2⟩).symm
    · rfl
  rw [e]
  exact ifG (andGG (andGG (ptrG eqNum (varE rfl h1) (varE rfl h2)) (ptrG eqNum (varE rfl h3) (varE rfl h4)))
      (andGG (boolG (numLe (varE rfl h5) (varE rfl h6))) (boolG (numLe (varE rfl h6) (varE rfl h5))))) trueE
    (andE (numEq (varE rfl h1) (varE rfl h2)) (andE (numEq (varE rfl h3) (varE rfl h4))
      (andE (numLe (varE rfl h5) (varE rfl h6)) (numLe (varE rfl h6) (varE rfl h5)))))
    (fun h => (eq_true ⟨h.1.1, h.1.2, h.2⟩).symm) rfl

theorem t_ptr7 (x y z t : Nat) (r : Prop) (h : ptr_eq_conj_pre_test_side x y z t r) :
    Ap (NUM x) (Ap (NUM y) (Ap (NUM z) (Ap (NUM t) (Ap (BOOL r) (NUM (ptr_eq_conj_pre_test x y z t r))))))
      ptr_eq_conj_pre_test_v := by
  have g : ¬ (x = y ∧ z = t ∧ r) := fun k => h ⟨k.1, k.2.1⟩ k.2.2
  exact clE fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => funE fun _ h5 =>
    ifG (andGG (ptrG eqNum (varE rfl h1) (varE rfl h2)) (andGG (ptrG eqNum (varE rfl h3) (varE rfl h4))
      (boolG (varE rfl h5)))) (varE rfl h1) (succE (varE rfl h1)) (fun k => (g k).elim) (if_neg g).symm

end Aux.MCUPartA
