/-
  Auxiliary (certificates of the translated programs, part A): number functions, modules and records of the
  translator test.
-/
import CakeML.Aux.MCUPartA.TestRules

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE
open ml_translator_test (tuple_termination tuple_termination_v nested_tuple_termination nested_tuple_termination_v
  my_even my_odd my_even_v my_odd_v native_state_step native_state_step_v foo foo_v foo_sub foo_sub_v foo_sub_1_v
  hidden hidden_v hidden_v_0 uses_hidden1 uses_hidden1_v uses_hidden2 uses_hidden2_v and_pre and_pre_v or_pre or_pre_v
  m1_m2_f m1_m2_f_v m1_m3_f m1_m3_f_v m1_f m1_f_v m4_f m4_f_v m4_m5_f m4_m5_f_v
  my_fun my_fun_v the_v test test_v test1 test1_v test2 test2_v idrec
  ML_TRANSLATOR_TEST_FOO_TYPE ML_TRANSLATOR_TEST_IDREC_TYPE ML_TRANSLATOR_TEST_T_TYPE ML_TRANSLATOR_TEST_MY_TYPE_TYPE)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type}

theorem t_tuple : ∀ k a b : Nat, a - b = k → Ap (PAIR_TYPE NUM NUM (a,b)) (UNIT_TYPE ()) tuple_termination_v := by
  unfold tuple_termination_v
  intro k
  induction k with
  | zero =>
    intro a b hk
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    exact matV rfl rfl (ifE (numLe (varE rfl g1) (varE rfl g2)) (fun _ => unitE) (fun e => by dsimp only at e; omega))
  | succ k ih =>
    intro a b hk
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    exact matV rfl rfl (ifE (numLe (varE rfl g1) (varE rfl g2)) (fun _ => unitE) (fun e =>
      apE (varE rfl (ih a (b + 1) (by omega))) (pairE (varE rfl g1) (succE (varE rfl g2)))))

theorem t_nested : ∀ k a b c : Nat, a - b = k →
    Ap (PAIR_TYPE NUM (PAIR_TYPE NUM NUM) (a,b,c)) (NUM (nested_tuple_termination (a,b,c))) nested_tuple_termination_v := by
  unfold nested_tuple_termination_v
  intro k
  induction k with
  | zero =>
    intro a b c hk
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨w1, w2, rfl, g1, ⟨w3, w4, rfl, g3, g4⟩⟩ := h1
    rw [nested_tuple_termination, if_pos (by omega)]
    exact matV rfl rfl (matV rfl rfl (ifE (numLe (varE rfl g1) (varE rfl g3)) (fun _ => varE rfl g4)
      (fun e => by dsimp only at e; omega)))
  | succ k ih =>
    intro a b c hk
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨w1, w2, rfl, g1, ⟨w3, w4, rfl, g3, g4⟩⟩ := h1
    rw [nested_tuple_termination, if_neg (by omega)]
    exact matV rfl rfl (matV rfl rfl (ifE (numLe (varE rfl g1) (varE rfl g3)) (fun e => by dsimp only at e; omega)
      (fun _ => apE (varE rfl (ih a (b + 1) c (by omega)))
        (pairE (varE rfl g1) (pairE (succE (varE rfl g3)) (varE rfl g4))))))

theorem t_parity : ∀ n : Nat, Ap (NUM n) (BOOL (my_even n)) my_even_v ∧ Ap (NUM n) (BOOL (my_odd n)) my_odd_v := by
  intro n
  induction n with
  | zero =>
    constructor
    · unfold my_even_v
      refine recE rfl rfl fun u1 h1 => ?_
      exact ifE (numEq (varE rfl h1) zeroE) (fun _ => boolC trueE (by simp [my_even])) (fun e => (e rfl).elim)
    · unfold my_odd_v
      refine recE rfl rfl fun u1 h1 => ?_
      exact ifE (numEq (varE rfl h1) zeroE) (fun _ => boolC falseE (by simp [my_odd])) (fun e => (e rfl).elim)
  | succ n ih =>
    constructor
    · unfold my_even_v
      refine recE rfl rfl fun u1 h1 => ?_
      rw [my_even]
      exact ifE (numEq (varE rfl h1) zeroE) (fun e => by omega) (fun _ =>
        apE (varE (w := my_odd_v) rfl ih.2) (predE (varE rfl h1)))
    · unfold my_odd_v
      refine recE rfl rfl fun u1 h1 => ?_
      rw [my_odd]
      exact ifE (numEq (varE rfl h1) zeroE) (fun e => by omega) (fun _ =>
        apE (varE (w := my_even_v) rfl ih.1) (predE (varE rfl h1)))

theorem t_native : ∀ n s : Nat, Ap (NUM n) (Ap (NUM s) (NUM (native_state_step n s))) native_state_step_v := by
  unfold native_state_step_v
  intro n
  induction n with
  | zero =>
    intro s
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    exact ifE (numEq (varE rfl h1) zeroE) (fun _ => varE rfl h2) (fun e => (e rfl).elim)
  | succ n ih =>
    intro s
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    exact ifE (numEq (varE rfl h1) zeroE) (fun e => by omega) (fun _ =>
      apE (apE (varE rfl (ih (s + 1))) (predE (varE rfl h1))) (succE (varE rfl h2)))

theorem t_foo : ∀ n k : Nat, Ap (NUM k) (Ap (NUM n) (LIST_TYPE NUM (foo k n))) foo_v := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro k
    unfold foo_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    refine ifE (numEq (varE rfl h2) zeroE) (fun e => ?_) (fun e => ?_)
    · rw [foo, if_pos e]; exact nilE rfl
    · refine ifE (p := n ≤ 256) (numLe (varE rfl h2) (litNum 256 (by decide))) (fun g => ?_) (fun g => ?_)
      · rw [foo, if_neg e, if_pos g]; exact consE rfl (varE rfl h1) (nilE rfl)
      · rw [foo, if_neg e, if_neg g]
        exact apE (apE (varE (w := foo_v) rfl (ih (n - 256) (by omega) (k + 1))) (succE (varE rfl h1)))
          (numSub (n := 256) (by omega) (varE rfl h2) (litNum 256 (by decide)))

theorem t_foo_sub (x y : Nat) (h : y ≤ x) : Ap (NUM x) (Ap (NUM y) (NUM (foo_sub x y))) foo_sub_v :=
  clE fun _ h1 => funE fun _ h2 => numSub h (varE rfl h1) (varE rfl h2)

theorem t_foo_sub1 : Arrow NUM (Arrow NUM NUM) foo_sub foo_sub_1_v := by
  refine clA fun x u1 h1 => funA fun y u2 h2 => ?_
  refine letE (P := INT ((x : Int) - (y : Int))) (intSub (varE rfl h1) (varE rfl h2)) fun w hw => ?_
  refine ifE (intLt (varE rfl hw) (intE 0)) (fun e => ?_) (fun e => ?_)
  · exact congrE zeroE (by unfold foo_sub; omega)
  · refine varE rfl ?_
    have : (x : Int) - (y : Int) = ((foo_sub x y : Nat) : Int) := by unfold foo_sub; omega
    rw [this] at hw
    exact hw

/-! local definitions and modules -/

theorem t_hidden : Arrow NUM NUM hidden hidden_v :=
  clA fun _ _ h => numAdd (varE rfl h) (litNum 5 (by decide))
theorem t_hidden0 : Arrow NUM NUM hidden hidden_v_0 :=
  clA fun _ _ h => numAdd (varE rfl h) (litNum 5 (by decide))
theorem t_uses1 : Arrow NUM NUM uses_hidden1 uses_hidden1_v :=
  clA fun _ _ h => apE (varE rfl (arr1 t_hidden)) (varE rfl h)
theorem t_uses2 : Arrow NUM NUM uses_hidden2 uses_hidden2_v :=
  clA fun _ _ h => numMul (apE (varE rfl (arr1 t_hidden0)) (varE rfl h)) (apE (varE rfl (arr1 t_uses1)) (varE rfl h))

theorem t_m1_m2 : Arrow NUM NUM m1_m2_f m1_m2_f_v :=
  clA fun _ _ h => numAdd (numAdd oneE oneE) (varE rfl h)
theorem t_m1_m3 : Arrow NUM NUM m1_m3_f m1_m3_f_v :=
  clA fun x _ h => apE (varE rfl (arr1 (x := x + 1) t_m1_m2)) (succE (varE rfl h))
theorem t_m1 : Arrow NUM NUM m1_f m1_f_v :=
  clA fun x _ h => apE (varE rfl (arr1 (x := m1_m3_f x) t_m1_m2)) (apE (varE rfl (arr1 t_m1_m3)) (varE rfl h))
theorem t_m4 : Arrow NUM NUM m4_f m4_f_v :=
  clA fun x _ h => numAdd (apE (varE rfl (arr1 t_m1)) (varE rfl h))
    (apE (varE rfl (arr1 (x := m1_m2_f x) t_m1_m3)) (apE (varE rfl (arr1 t_m1_m2)) (varE rfl h)))
theorem t_m4_m5 : Arrow NUM NUM m4_m5_f m4_m5_f_v :=
  clA fun _ _ h => numAdd (numAdd (apE (varE rfl (arr1 t_m1)) (varE rfl h)) (apE (varE rfl (arr1 t_m4)) (varE rfl h)))
    (apE (varE rfl (arr1 t_m1_m2)) (varE rfl h))

/-! preconditions from the control flow -/

theorem t_and_pre : Arrow INT BOOL and_pre and_pre_v :=
  clA fun _ _ h => andG (notE (intEq (varE rfl h) (intE 0))) fun g => intGt (intDiv (intE 2) (varE rfl h) g) (intE 0)

theorem t_or_pre : Arrow INT BOOL or_pre or_pre_v := by
  refine clA fun x u h => ?_
  unfold or_pre
  exact ifD (orG (intEq (varE rfl h) (intE 0)) fun g => intGt (intDiv (intE 2) (varE rfl h) g) (intE 0))
    (fun _ => orE (apE (varE rfl (arr1 t_and_pre)) (varE rfl h)) (intLt (intE 0) (varE rfl h)))
    (fun _ => intLt (varE rfl h) (intE 0))

/-! records -/

theorem t_next_loc : Arrow ML_TRANSLATOR_TEST_FOO_TYPE NUM ml_translator_test.fooRec.next_loc
    ml_translator_test.recordtypefooseldefnext_loc_v := by
  rintro ⟨x0, x1, x2, x3, x4⟩
  refine clE fun u h => ?_
  obtain ⟨y0, y1, y2, y3, y4, rfl, h0, h1, h2, h3, h4⟩ := h
  exact matV rfl rfl (varE rfl h0)
theorem t_start : Arrow ML_TRANSLATOR_TEST_FOO_TYPE NUM ml_translator_test.fooRec.start
    ml_translator_test.recordtypefooseldefstart_v := by
  rintro ⟨x0, x1, x2, x3, x4⟩
  refine clE fun u h => ?_
  obtain ⟨y0, y1, y2, y3, y4, rfl, h0, h1, h2, h3, h4⟩ := h
  exact matV rfl rfl (varE rfl h1)
theorem t_do_mti : Arrow ML_TRANSLATOR_TEST_FOO_TYPE BOOL ml_translator_test.fooRec.do_mti
    ml_translator_test.recordtypefooseldefdo_mti_v := by
  rintro ⟨x0, x1, x2, x3, x4⟩
  refine clE fun u h => ?_
  obtain ⟨y0, y1, y2, y3, y4, rfl, h0, h1, h2, h3, h4⟩ := h
  exact matV rfl rfl (varE rfl h2)
theorem t_do_known : Arrow ML_TRANSLATOR_TEST_FOO_TYPE BOOL ml_translator_test.fooRec.do_known
    ml_translator_test.recordtypefooseldefdo_known_v := by
  rintro ⟨x0, x1, x2, x3, x4⟩
  refine clE fun u h => ?_
  obtain ⟨y0, y1, y2, y3, y4, rfl, h0, h1, h2, h3, h4⟩ := h
  exact matV rfl rfl (varE rfl h3)
theorem t_do_call : Arrow ML_TRANSLATOR_TEST_FOO_TYPE BOOL ml_translator_test.fooRec.do_call
    ml_translator_test.recordtypefooseldefdo_call_v := by
  rintro ⟨x0, x1, x2, x3, x4⟩
  refine clE fun u h => ?_
  obtain ⟨y0, y1, y2, y3, y4, rfl, h0, h1, h2, h3, h4⟩ := h
  exact matV rfl rfl (varE rfl h4)

theorem t_next_loc_fupd : Arrow (Arrow NUM NUM) (Arrow ML_TRANSLATOR_TEST_FOO_TYPE ML_TRANSLATOR_TEST_FOO_TYPE)
    ml_translator_test.fooRec.next_loc_fupd ml_translator_test.recordtypefooseldefnext_loc_fupd_v := by
  refine clA fun f w g => funA fun x u h => ?_
  obtain ⟨x0, x1, x2, x3, x4⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, rfl, h0, h1, h2, h3, h4⟩ := h
  exact matV rfl rfl (con5 rfl (apE (varE rfl (arr1 g)) (varE rfl h0)) (varE rfl h1) (varE rfl h2) (varE rfl h3)
    (varE rfl h4) fun z0 z1 z2 z3 z4 k0 k1 k2 k3 k4 => ⟨z0, z1, z2, z3, z4, rfl, k0, k1, k2, k3, k4⟩)
theorem t_start_fupd : Arrow (Arrow NUM NUM) (Arrow ML_TRANSLATOR_TEST_FOO_TYPE ML_TRANSLATOR_TEST_FOO_TYPE)
    ml_translator_test.fooRec.start_fupd ml_translator_test.recordtypefooseldefstart_fupd_v := by
  refine clA fun f w g => funA fun x u h => ?_
  obtain ⟨x0, x1, x2, x3, x4⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, rfl, h0, h1, h2, h3, h4⟩ := h
  exact matV rfl rfl (con5 rfl (varE rfl h0) (apE (varE rfl (arr1 g)) (varE rfl h1)) (varE rfl h2) (varE rfl h3)
    (varE rfl h4) fun z0 z1 z2 z3 z4 k0 k1 k2 k3 k4 => ⟨z0, z1, z2, z3, z4, rfl, k0, k1, k2, k3, k4⟩)
theorem t_do_mti_fupd : Arrow (Arrow BOOL BOOL) (Arrow ML_TRANSLATOR_TEST_FOO_TYPE ML_TRANSLATOR_TEST_FOO_TYPE)
    ml_translator_test.fooRec.do_mti_fupd ml_translator_test.recordtypefooseldefdo_mti_fupd_v := by
  refine clA fun f w g => funA fun x u h => ?_
  obtain ⟨x0, x1, x2, x3, x4⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, rfl, h0, h1, h2, h3, h4⟩ := h
  exact matV rfl rfl (con5 rfl (varE rfl h0) (varE rfl h1) (apE (varE rfl (arr1 g)) (varE rfl h2)) (varE rfl h3)
    (varE rfl h4) fun z0 z1 z2 z3 z4 k0 k1 k2 k3 k4 => ⟨z0, z1, z2, z3, z4, rfl, k0, k1, k2, k3, k4⟩)
theorem t_do_known_fupd : Arrow (Arrow BOOL BOOL) (Arrow ML_TRANSLATOR_TEST_FOO_TYPE ML_TRANSLATOR_TEST_FOO_TYPE)
    ml_translator_test.fooRec.do_known_fupd ml_translator_test.recordtypefooseldefdo_known_fupd_v := by
  refine clA fun f w g => funA fun x u h => ?_
  obtain ⟨x0, x1, x2, x3, x4⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, rfl, h0, h1, h2, h3, h4⟩ := h
  exact matV rfl rfl (con5 rfl (varE rfl h0) (varE rfl h1) (varE rfl h2) (apE (varE rfl (arr1 g)) (varE rfl h3))
    (varE rfl h4) fun z0 z1 z2 z3 z4 k0 k1 k2 k3 k4 => ⟨z0, z1, z2, z3, z4, rfl, k0, k1, k2, k3, k4⟩)
theorem t_do_call_fupd : Arrow (Arrow BOOL BOOL) (Arrow ML_TRANSLATOR_TEST_FOO_TYPE ML_TRANSLATOR_TEST_FOO_TYPE)
    ml_translator_test.fooRec.do_call_fupd ml_translator_test.recordtypefooseldefdo_call_fupd_v := by
  refine clA fun f w g => funA fun x u h => ?_
  obtain ⟨x0, x1, x2, x3, x4⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, rfl, h0, h1, h2, h3, h4⟩ := h
  exact matV rfl rfl (con5 rfl (varE rfl h0) (varE rfl h1) (varE rfl h2) (varE rfl h3)
    (apE (varE rfl (arr1 g)) (varE rfl h4)) fun z0 z1 z2 z3 z4 k0 k1 k2 k3 k4 =>
      ⟨z0, z1, z2, z3, z4, rfl, k0, k1, k2, k3, k4⟩)

theorem t_idrec_v (A : α → v → Prop) : Arrow (ML_TRANSLATOR_TEST_IDREC_TYPE A) NUM idrec.v
    ml_translator_test.recordtypeidrecseldefv_v := by
  rintro ⟨x0, x1⟩
  refine clE fun u h => ?_
  obtain ⟨y0, y1, rfl, h0, h1⟩ := h
  exact matV rfl rfl (varE rfl h0)
theorem t_idrec_f (A : α → v → Prop) : Arrow (ML_TRANSLATOR_TEST_IDREC_TYPE A) A idrec.f
    ml_translator_test.recordtypeidrecseldeff_v := by
  rintro ⟨x0, x1⟩
  refine clE fun u h => ?_
  obtain ⟨y0, y1, rfl, h0, h1⟩ := h
  exact matV rfl rfl (varE rfl h1)
theorem t_idrec_v_fupd (A : α → v → Prop) :
    Arrow (Arrow NUM NUM) (Arrow (ML_TRANSLATOR_TEST_IDREC_TYPE A) (ML_TRANSLATOR_TEST_IDREC_TYPE A))
      idrec.v_fupd ml_translator_test.recordtypeidrecseldefv_fupd_v := by
  refine clA fun f w g => funA fun x u h => ?_
  obtain ⟨x0, x1⟩ := x
  obtain ⟨y0, y1, rfl, h0, h1⟩ := h
  exact matV rfl rfl (con2 rfl (apE (varE rfl (arr1 g)) (varE rfl h0)) (varE rfl h1)
    fun z0 z1 k0 k1 => ⟨z0, z1, rfl, k0, k1⟩)
theorem t_idrec_f_fupd (A : α → v → Prop) (B : β → v → Prop) :
    Arrow (Arrow A B) (Arrow (ML_TRANSLATOR_TEST_IDREC_TYPE A) (ML_TRANSLATOR_TEST_IDREC_TYPE B))
      idrec.f_fupd ml_translator_test.recordtypeidrecseldeff_fupd_v := by
  refine clA fun f w g => funA fun x u h => ?_
  obtain ⟨x0, x1⟩ := x
  obtain ⟨y0, y1, rfl, h0, h1⟩ := h
  exact matV rfl rfl (con2 rfl (varE rfl h0) (apE (varE rfl (arr1 g)) (varE rfl h1))
    fun z0 z1 k0 k1 => ⟨z0, z1, rfl, k0, k1⟩)

theorem t_test (A : α → v → Prop) :
    Arrow (ML_TRANSLATOR_TEST_IDREC_TYPE A) (ML_TRANSLATOR_TEST_T_TYPE A) test test_v := by
  refine clA fun x u h => ?_
  refine con2 (P := ML_TRANSLATOR_TEST_T_TYPE A (.F x.f)) (Q := ML_TRANSLATOR_TEST_T_TYPE A (.V x.v)) rfl
    (con1 rfl (apE (varE rfl (arr1 (t_idrec_f A))) (varE rfl h)) fun z k => ?_)
    (con1 rfl (apE (varE rfl (arr1 (t_idrec_v A))) (varE rfl h)) fun z k => ?_) fun z0 z1 k0 k1 => ?_
  · simp only [ML_TRANSLATOR_TEST_T_TYPE]; exact ⟨z, rfl, k⟩
  · simp only [ML_TRANSLATOR_TEST_T_TYPE]; exact ⟨z, rfl, k⟩
  · unfold ml_translator_test.test
    simp only [ML_TRANSLATOR_TEST_T_TYPE] at k0 k1 ⊢
    exact ⟨z0, z1, rfl, k0, k1⟩

/-! floating-point numbers, constructors in modules, a missing case -/

theorem t_test1 : Arrow FLOAT64 FLOAT64 test1 test1_v :=
  clA fun _ _ h => Eval_FLOAT_ADD _ _ _ _ _ (varE rfl h) (varE rfl h)

theorem t_test2 : Arrow FLOAT64 (Arrow FLOAT64 (Arrow FLOAT64 FLOAT64)) test2 test2_v :=
  clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 =>
    Eval_FLOAT_FMA _ _ _ _ _ _ _ (varE rfl h1) (varE rfl h2) (varE rfl h3)

theorem t_my_fun : Arrow ML_TRANSLATOR_TEST_MY_TYPE_TYPE NUM my_fun my_fun_v := by
  refine clA fun x u h => ?_
  cases x with
  | my_case1 =>
    obtain rfl : u = _ := h
    exact matV rfl rfl (litNum 0 (by decide))
  | my_case2 =>
    obtain rfl : u = _ := h
    exact matV rfl rfl (litNum 1 (by decide))
  | my_case3 =>
    obtain rfl : u = _ := h
    exact matV rfl rfl (litNum 2 (by decide))

theorem t_the [Nonempty α] (A : α → v → Prop) (x : Option α) (hx : x ≠ none) :
    Ap (ml_translator_test.OPTION_TYPE A x) (A (THE x)) the_v := by
  cases x with
  | none => exact (hx rfl).elim
  | some x =>
    refine clE fun u h => ?_
    obtain ⟨y, rfl, h⟩ := h
    exact matV rfl rfl (varE rfl h)

end Aux.MCUPartA
