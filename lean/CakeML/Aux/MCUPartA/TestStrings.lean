/-
  Auxiliary (certificates of the translated programs, part A): string functions, modules and shape assertions of
  the translator test.
-/
import CakeML.Aux.MCUPartA.TestLists

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE
open ml_translator_test (str_ex1 str_ex2 str_ex3 str_ex4 str_ex5 str_ex6 str_ex1_v str_ex2_v str_ex3_v str_ex4_v str_ex5_v
  str_ex6_v id_to_string id_to_string_v chop_str chop_str_v char_at char_at_v char_at_unsafe char_at_unsafe_v
  char_at_side char_at_unsafe_side count_char count_char_v hidden_f1 hidden_f1_v global_f2 global_f2_v hidden_f3
  hidden_f3_v module_f4 module_f4_v module_f5 module_f5_v global_f6 global_f6_v assert_shape_test assert_shape_test_v
  assert_cons_test assert_cons_test_v assert_cons_list_test assert_cons_list_test_v
  ML_TRANSLATOR_TEST_OLDLIT_TYPE ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE NAMESPACE_ID_TYPE)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem t_strcat : Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) mlstring.strcat ml_translator_test.strcat_v := by
  refine clA fun x u h => funA fun y w g => ?_
  cert_go []
  rfl

theorem t_ex1 : Arrow HOL_STRING_TYPE (Arrow HOL_STRING_TYPE HOL_STRING_TYPE) str_ex1 str_ex1_v := by
  refine clA fun s _ h1 => funA fun t _ h2 => ?_
  unfold str_ex1
  refine ifD (numEq (Eval_HOL_STRING_LENGTH _ _ _ (varE rfl h1)) zeroE) (fun _ => hLit _) fun e => ?_
  refine ifD (charEq (Eval_HOL_STRING_EL _ _ _ _ _ zeroE (varE rfl h1) (Nat.pos_of_ne_zero e)) (charE _))
    (fun _ => varE rfl h1) fun _ => ?_
  exact Eval_HOL_STRING_APPEND _ _ _ _ _ () (varE rfl h1) (varE rfl h2)
    ⟨(getName_eq _ _).symm.trans rfl, (getName_eq _ _).symm.trans rfl⟩

theorem t_ex2 : Arrow HOL_STRING_TYPE (LIST_TYPE NUM) str_ex2 str_ex2_v :=
  clA fun s _ h => apE (apE (varE rfl (t_map1 CHAR NUM ORD (str_ex1 s (HOL.lit "Test"))))
    (funV fun _ _ => clE fun _ g => ordE (varE rfl g)))
    (Eval_HOL_STRING_DEST _ _ _ (apE (apE (varE rfl (arr2 t_ex1)) (varE rfl h)) (hLit _)))

theorem t_ex3 : Arrow HOL_STRING_TYPE (LIST_TYPE NUM) str_ex3 str_ex3_v :=
  clA fun s _ h => apE (apE (varE rfl (t_map1 CHAR NUM ORD (str_ex1 s (HOL.lit "Test"))))
    (funV fun _ _ => clE fun _ g => ordE (varE rfl g)))
    (Eval_HOL_STRING_DEST _ _ _ (apE (apE (varE rfl (arr2 t_ex1)) (varE rfl h)) (hLit _)))

theorem ex3_small (s : string) : ∀ n ∈ str_ex3 s, n < 256 := by
  intro n hn
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn
  exact c.val.isLt

theorem t_ex4 : Arrow HOL_STRING_TYPE (LIST_TYPE CHAR) str_ex4 str_ex4_v :=
  clA fun s _ h => apE (apE (varE rfl (t_map1 NUM CHAR CHR (str_ex3 s)))
    (funV fun n hn => clE fun _ g => chrE (varE rfl g) (ex3_small s n hn))) (apE (varE rfl (arr1 t_ex3)) (varE rfl h))

theorem t_ex5 : Arrow HOL_STRING_TYPE HOL_STRING_TYPE str_ex5 str_ex5_v := by
  refine clA fun s _ h => ?_
  unfold str_ex5
  exact ifD (hEq (varE rfl h) (hLit _)) (fun _ => hLit _) fun _ =>
    Eval_HOL_STRING_INTRO _ _ _ (apE (apE (varE rfl (t_map1 NUM CHAR CHR (str_ex3 s)))
      (funV fun n hn => clE fun _ g => chrE (varE rfl g) (ex3_small s n hn))) (apE (varE rfl (arr1 t_ex3)) (varE rfl h)))

theorem t_ex6 : Arrow HOL_STRING_TYPE BOOL str_ex6 str_ex6_v := by
  refine clA fun s _ h => ?_
  refine andE (notE (hEq (varE rfl h) (hLit _))) (andE (notE (hEq (varE rfl h) (hLit _)))
    (andE (notE (hEq (varE rfl h) (hLit _))) (andE (notE (hEq (varE rfl h) (hLit _)))
      (ifE (p := s = []) (hEq (varE rfl h) (hLit "")) (fun e => boolC trueE (by simp [e])) (fun e =>
        boolC (charEq (Eval_HOL_STRING_HD _ _ _ () (varE rfl h) e) (charE (CHR 32))) (by simp [e]))))))

theorem t_id : ∀ i : «namespace».id string string,
    Ap (NAMESPACE_ID_TYPE HOL_STRING_TYPE HOL_STRING_TYPE i) (STRING_TYPE (id_to_string i)) id_to_string_v := by
  unfold id_to_string_v
  intro i
  induction i with
  | Short s =>
    refine recE rfl rfl fun u h => ?_
    simp only [NAMESPACE_ID_TYPE] at h
    obtain ⟨y0, rfl, h0⟩ := h
    exact matV rfl rfl (varE rfl h0)
  | Long x i ih =>
    refine recE rfl rfl fun u h => ?_
    simp only [NAMESPACE_ID_TYPE] at h
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    have h0 : STRING_TYPE (implode x) y0 := h0
    exact matV rfl rfl (concatE (consE rfl (varE rfl h0) (consE rfl (strE _)
      (consE rfl (apE (varE rfl ih) (varE rfl h1)) (nilE rfl)))))

theorem t_chop : ∀ (n : Nat) (s : string), s.length ≤ n →
    Ap (LIST_TYPE CHAR s) (LIST_TYPE ML_TRANSLATOR_TEST_OLDLIT_TYPE (chop_str s)) chop_str_v := by
  unfold chop_str_v
  intro n
  induction n with
  | zero =>
    intro s hs
    obtain rfl : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine recE rfl rfl fun u h => ?_
    obtain rfl : u = _ := h
    rw [chop_str, if_pos rfl]
    exact matV rfl rfl (nilE rfl)
  | succ n ih =>
    intro s hs
    refine recE rfl rfl fun u h => ?_
    cases s with
    | nil =>
      obtain rfl : u = _ := h
      rw [chop_str, if_pos rfl]
      exact matV rfl rfl (nilE rfl)
    | cons c cs =>
      obtain ⟨y0, y1, rfl, h0, h1⟩ := h
      rw [chop_str, if_neg (by simp)]
      have ih := ih ((c :: cs).drop 5) (by simp at hs ⊢; omega)
      refine matV rfl rfl (consE rfl (con1 (P := HOL_STRING_TYPE ((c :: cs).take 5)) rfl
        (Eval_HOL_STRING_INTRO _ _ _ (apE (apE (varE rfl (t_take CHAR (c :: cs) 5)) (litNum 5 (by decide)))
          (consE rfl (varE rfl h0) (varE rfl h1)))) fun z k => ⟨z, rfl, k⟩)
        (apE (varE rfl ih) (apE (apE (varE rfl (t_drop CHAR (c :: cs) 5)) (litNum 5 (by decide)))
          (consE rfl (varE rfl h0) (varE rfl h1)))))

theorem t_char_at (s : mlstring) (n : Nat) (h : n < strlen s) :
    Ap (STRING_TYPE s) (Ap (NUM n) (CHAR (char_at s n))) char_at_v :=
  clE fun _ h1 => funE fun _ h2 => strsubE (varE rfl h1) (varE rfl h2) h

theorem t_char_at_unsafe (s : mlstring) (n : Nat) (h : n < strlen s) :
    Ap (STRING_TYPE s) (Ap (NUM n) (CHAR (char_at_unsafe s n))) char_at_unsafe_v :=
  clE fun _ h1 => funE fun _ h2 => Eval_strsub_unsafe _ _ _ _ _ (varE rfl h1) (varE rfl h2) h

theorem t_count_char (c : char) (s : mlstring) : ∀ k i, strlen s - i = k →
    Ap (CHAR c) (Ap (STRING_TYPE s) (Ap (NUM i) (NUM (count_char c s i)))) count_char_v := by
  unfold count_char_v
  intro k
  induction k with
  | zero =>
    intro i hk
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    rw [count_char, if_neg (by omega)]
    exact ifE (numLt (varE rfl h3) (strlenE (varE rfl h2))) (fun e => by omega) (fun _ => zeroE)
  | succ k ih =>
    intro i hk
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    rw [count_char, if_pos (by omega)]
    refine ifE (numLt (varE rfl h3) (strlenE (varE rfl h2))) (fun e => ?_) (fun e => by omega)
    exact numAdd (ifD (charEq (Eval_strsub_unsafe _ _ _ _ _ (varE rfl h2) (varE rfl h3) e) (varE rfl h1))
        (fun _ => oneE) (fun _ => zeroE))
      (apE (apE (apE (varE rfl (ih (i + 1) (by omega))) (varE rfl h1)) (varE rfl h2)) (succE (varE rfl h3)))

/-! modules -/

theorem t_f1 : Arrow (LIST_TYPE UNIT_TYPE) (LIST_TYPE UNIT_TYPE) hidden_f1 hidden_f1_v :=
  clA fun xs _ h => appendE (apE (varE rfl (t_reverse1 UNIT_TYPE xs)) (varE rfl h)) (consE rfl unitE (nilE rfl))
theorem t_f2 : Arrow (LIST_TYPE UNIT_TYPE) (LIST_TYPE UNIT_TYPE) global_f2 global_f2_v :=
  clA fun _ _ h => appendE (apE (varE rfl (arr1 t_f1)) (varE rfl h)) (consE rfl unitE (nilE rfl))
theorem t_f3 : Arrow (LIST_TYPE UNIT_TYPE) (LIST_TYPE UNIT_TYPE) hidden_f3 hidden_f3_v :=
  clA fun xs _ h => apE (varE rfl (arr1 (x := hidden_f1 xs) t_f2)) (apE (varE rfl (arr1 t_f1)) (varE rfl h))
theorem t_f4 : Arrow (LIST_TYPE UNIT_TYPE) (LIST_TYPE UNIT_TYPE) module_f4 module_f4_v :=
  clA fun xs _ h => apE (varE rfl (arr1 (x := global_f2 xs) t_f3)) (apE (varE rfl (arr1 t_f2)) (varE rfl h))
theorem t_f5 : Arrow (LIST_TYPE UNIT_TYPE) (LIST_TYPE UNIT_TYPE) module_f5 module_f5_v :=
  clA fun xs _ h => apE (varE rfl (arr1 (x := xs) t_f4)) (varE rfl h)
theorem t_f6 : Arrow (LIST_TYPE UNIT_TYPE) (LIST_TYPE UNIT_TYPE) global_f6 global_f6_v :=
  clA fun xs _ h => appendE (apE (varE rfl (arr1 (x := xs) t_f5)) (varE rfl h))
    (apE (varE rfl (arr1 (x := xs) t_f4)) (varE rfl h))

/-! shape assertions -/

theorem t_shape1 : Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) NUM assert_shape_test assert_shape_test_v :=
  clA fun xs _ h => apE (varE rfl (t_length (PAIR_TYPE STRING_TYPE NUM) xs)) (Eval_Assert _ _ _ xs _ AnyA ⟨varE rfl h,
    LIST_TYPE_check_shape _ _ _ (PAIR_TYPE_check_shape _ _ _ _ _ (STRING_TYPE_check_shape _) (NUM_check_shape _)) xs⟩)

theorem shapeA {c : «namespace» modN conN (Nat × stamp)}
    (h : getName c (Short (mlit "Shapetesta")) = some (1, TypeStamp (mlit "Shapetesta") 34 0)) :
    ∀ x u, ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE x u → check_shape c (ConsA (Short (mlit "Shapetesta"))) u := by
  intro x u g
  have h := (getName_eq _ _).symm.trans h
  cases x with
  | ShapeTestA n =>
    obtain ⟨y0, rfl, h0⟩ := g
    exact check_shape_ConsA _ _ _ _ _ _ _ ⟨h, rfl, rfl, fun _ => rfl⟩
  | ShapeTestB s n =>
    obtain ⟨y0, y1, rfl, h0, h1⟩ := g
    exact check_shape_ConsA _ _ _ _ _ _ _ ⟨h, rfl, rfl, fun k => by simp [same_ctor] at k⟩

theorem shapeB {c : «namespace» modN conN (Nat × stamp)}
    (h : getName c (Short (mlit "Shapetestb")) = some (2, TypeStamp (mlit "Shapetestb") 34 1)) :
    ∀ x u, ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE x u → check_shape c (ConsA (Short (mlit "Shapetestb"))) u := by
  intro x u g
  have h := (getName_eq _ _).symm.trans h
  cases x with
  | ShapeTestA n =>
    obtain ⟨y0, rfl, h0⟩ := g
    exact check_shape_ConsA _ _ _ _ _ _ _ ⟨h, rfl, rfl, fun k => by simp [same_ctor] at k⟩
  | ShapeTestB s n =>
    obtain ⟨y0, y1, rfl, h0, h1⟩ := g
    exact check_shape_ConsA _ _ _ _ _ _ _ ⟨h, rfl, rfl, fun _ => rfl⟩

theorem t_shape2 : Arrow ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE
    assert_cons_test assert_cons_test_v :=
  clA fun x _ h => Eval_Assert _ _ _ x _ AnyA ⟨varE rfl h, shapeA rfl x⟩

theorem t_shape3 : Arrow (LIST_TYPE ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE) NUM
    assert_cons_list_test assert_cons_list_test_v :=
  clA fun xs _ h => apE (varE rfl (t_length ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE xs)) (Eval_Assert _ _ _ xs _ AnyA
    ⟨varE rfl h, LIST_TYPE_check_shape _ _ _ (shapeB rfl) xs⟩)

end Aux.MCUPartA
