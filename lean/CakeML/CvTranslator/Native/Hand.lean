import CakeML.CvTranslator.NativeEval
import CakeML.Prelude.CvInference
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-! HOL4's equations of the ten evaluator functions that the library writes by hand, by pattern matching. -/
namespace CvNative
open HOL Classical

theorem c2b_pair' (a b : cv) : c2b (cv_ispair (.Pair a b)) = True := eq_true ⟨0, rfl⟩
theorem if_num0 (a b : cv) : cv_if (.Num 0) a b = b := if_neg not_c2b_zero
theorem if_num1 (n : Nat) (a b : cv) : cv_if (.Num (n + 1)) a b = a := if_pos (c2b_num n)
theorem if_one (a b : cv) : cv_if (.Num 1) a b = a := if_pos (c2b_num 0)
theorem if_pair (x y a b : cv) : cv_if (.Pair x y) a b = b := if_neg (not_c2b_pair x y)
theorem eq_true' (a b : cv) : cv_eq a b = if a = b then .Num 1 else .Num 0 := by unfold cv_eq b2c; split <;> simp_all

theorem hand_cv_exp (v0 v1 : cv) : HOL.cv_exp v0 v1 = (cv_if v1 (cv_if (cv_mod v1 (cv.Num 2)) (cv_mul v0 (HOL.cv_exp v0 (cv_sub v1 (cv.Num 1)))) (let l2 := (HOL.cv_exp v0 (cv_div v1 (cv.Num 2))); (cv_mul l2 l2))) (cv.Num 1)) := by
  rcases v1 with (_ | n) | ⟨a, b⟩
  · simp [cv_exp, cv_ispair, cv_fst, cv_snd, if_num0, if_num1, if_one, if_pair, eq_true', c2n]
  · have e : cv_mod (.Num (n + 1)) (.Num 2) = .Num ((n + 1) % 2) := rfl
    rw [if_num1, e]
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with h | h
    · rw [h, if_num0]
      show cv.Num (c2n v0 ^ (n + 1)) = cv.Num (c2n v0 ^ ((n + 1) / 2) * c2n v0 ^ ((n + 1) / 2))
      rw [← Nat.pow_add]; congr 2; omega
    · rw [h, if_one]
      show cv.Num (c2n v0 ^ (n + 1)) = cv.Num (c2n v0 * c2n v0 ^ (n + 1 - 1))
      rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  · simp [cv_exp, cv_ispair, cv_fst, cv_snd, if_num0, if_num1, if_one, if_pair, eq_true', c2n]

theorem hand_cv_map_snd (v0 : cv) : HOL.cv_map_snd v0 = (cv_if (cv_ispair v0) (cv.Pair (cv_snd (cv_fst v0)) (HOL.cv_map_snd (cv_snd v0))) (cv.Num 0)) := by cases v0 <;> simp [cv_map_snd, cv_ispair, cv_fst, cv_snd, if_num0, if_num1, if_one, if_pair, eq_true']

theorem hand_cv_ZIP (v0 : cv) : HOL.cv_ZIP v0 = (cv_if (cv_ispair v0) (cv_if (cv_ispair (cv_fst v0)) (cv_if (cv_ispair (cv_snd v0)) (cv.Pair (cv.Pair (cv_fst (cv_fst v0)) (cv_fst (cv_snd v0))) (HOL.cv_ZIP (cv.Pair (cv_snd (cv_fst v0)) (cv_snd (cv_snd v0))))) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)) := by
  rcases v0 with _ | ⟨_ | ⟨_, _⟩, _ | ⟨_, _⟩⟩ <;> rw [cv_ZIP] <;> simp [cv_ispair, cv_fst, cv_snd, if_num0, if_num1, if_one, if_pair, eq_true']

theorem hand_cv_replicate_acc (v0 v1 v2 : cv) : HOL.cv_replicate_acc v0 v1 v2 = (cv_if (cv_lt (cv.Num 0) v0) (HOL.cv_replicate_acc (cv_sub v0 (cv.Num 1)) v1 (cv.Pair v1 v2)) v2) := by
  rcases v0 with (_ | n) | ⟨_, _⟩ <;> rw [cv_replicate_acc] <;> simp [cv_lt, cv_sub, c2n, if_num0, if_num1, if_one]

theorem hand_cv_st_inter (v0 v1 : cv) : HOL.cv_st_inter v0 v1 = (let l2 := (cv.Pair v0 v1); (cv_if (cv_ispair l2) (cv_if (cv_ispair (cv_fst l2)) (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst l2))) (cv_if (cv_ispair (cv_snd l2)) (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd l2))) (cv_if (cv_lt (cv_fst (cv_snd (cv_fst l2))) (cv_fst (cv_snd (cv_snd l2)))) (HOL.cv_st_inter (cv_snd (cv_snd (cv_snd (cv_fst l2)))) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd l2))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd l2)))) (cv_snd (cv_snd (cv_snd (cv_snd l2)))))))) (cv_if (cv_lt (cv_fst (cv_snd (cv_snd l2))) (cv_fst (cv_snd (cv_fst l2)))) (HOL.cv_st_inter (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_fst l2))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst l2)))) (cv_snd (cv_snd (cv_snd (cv_fst l2))))))) (cv_snd (cv_snd (cv_snd (cv_snd l2))))) (HOL.cv_mk_Branch (cv_fst (cv_snd (cv_fst l2))) (HOL.cv_st_inter (cv_fst (cv_snd (cv_snd (cv_fst l2)))) (cv_fst (cv_snd (cv_snd (cv_snd l2))))) (HOL.cv_st_inter (cv_snd (cv_snd (cv_snd (cv_fst l2)))) (cv_snd (cv_snd (cv_snd (cv_snd l2)))))))) (HOL.cv_st_inter (cv_snd (cv_snd (cv_snd (cv_fst l2)))) (cv.Pair (cv.Num 1) (cv_snd (cv_snd l2))))) (cv.Num 0)) (cv_if (cv_ispair (cv_snd l2)) (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd l2))) (HOL.cv_st_inter (cv.Pair (cv.Num 1) (cv_snd (cv_fst l2))) (cv_snd (cv_snd (cv_snd (cv_snd l2))))) (cv.Pair (cv.Num 1) (cv_snd (cv_fst l2)))) (cv.Num 0))) (cv.Num 0)) (cv.Num 0))) := by
  rw [cv_st_inter]; simp only [cv_if, c2b_pair', cv_fst, cv_snd, if_true, dite_eq_ite]

theorem hand_cv_REV (v0 v1 : cv) : HOL.cv_REV v0 v1 = (cv_if (cv_ispair v0) (HOL.cv_REV (cv_snd v0) (cv.Pair (cv_fst v0) v1)) v1) := by cases v0 <;> simp [cv_REV, cv_ispair, cv_fst, cv_snd, if_num0, if_num1, if_one, if_pair, eq_true']

theorem hand_cv_list_mem (v0 v1 : cv) : HOL.cv_list_mem v0 v1 = (cv_if (cv_ispair v1) (cv_if (cv_eq (cv_fst v1) v0) (cv.Num 1) (HOL.cv_list_mem v0 (cv_snd v1))) (cv.Num 0)) := by cases v1 <;> simp [cv_list_mem, cv_ispair, cv_fst, cv_snd, if_num0, if_num1, if_one, if_pair, eq_true', eq_comm]

theorem hand_cv_map_fst (v0 : cv) : HOL.cv_map_fst v0 = (cv_if (cv_ispair v0) (cv.Pair (cv_fst (cv_fst v0)) (HOL.cv_map_fst (cv_snd v0))) (cv.Num 0)) := by cases v0 <;> simp [cv_map_fst, cv_ispair, cv_fst, cv_snd, if_num0, if_num1, if_one, if_pair, eq_true']

theorem hand_cv_st_union (v0 v1 : cv) : HOL.cv_st_union v0 v1 = (let l2 := (cv.Pair v0 v1); (cv_if (cv_ispair l2) (cv_if (cv_ispair (cv_fst l2)) (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst l2))) (cv_if (cv_ispair (cv_snd l2)) (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd l2))) (cv_if (cv_lt (cv_fst (cv_snd (cv_fst l2))) (cv_fst (cv_snd (cv_snd l2)))) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_fst l2))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst l2)))) (HOL.cv_st_union (cv_snd (cv_snd (cv_snd (cv_fst l2)))) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd l2))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd l2)))) (cv_snd (cv_snd (cv_snd (cv_snd l2))))))))))) (cv_if (cv_lt (cv_fst (cv_snd (cv_snd l2))) (cv_fst (cv_snd (cv_fst l2)))) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd l2))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd l2)))) (HOL.cv_st_union (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_fst l2))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst l2)))) (cv_snd (cv_snd (cv_snd (cv_fst l2))))))) (cv_snd (cv_snd (cv_snd (cv_snd l2)))))))) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_fst l2))) (cv.Pair (HOL.cv_st_union (cv_fst (cv_snd (cv_snd (cv_fst l2)))) (cv_fst (cv_snd (cv_snd (cv_snd l2))))) (HOL.cv_st_union (cv_snd (cv_snd (cv_snd (cv_fst l2)))) (cv_snd (cv_snd (cv_snd (cv_snd l2)))))))))) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_fst l2))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst l2)))) (HOL.cv_st_union (cv_snd (cv_snd (cv_snd (cv_fst l2)))) (cv.Pair (cv.Num 1) (cv_snd (cv_snd l2)))))))) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_fst l2))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst l2)))) (cv_snd (cv_snd (cv_snd (cv_fst l2)))))))) (cv_if (cv_ispair (cv_snd l2)) (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd l2))) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd l2))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd l2)))) (HOL.cv_st_union (cv.Pair (cv.Num 1) (cv_snd (cv_fst l2))) (cv_snd (cv_snd (cv_snd (cv_snd l2)))))))) (cv.Pair (cv.Num 1) (cv_snd (cv_fst l2)))) (cv.Pair (cv.Num 1) (cv_snd (cv_fst l2))))) (cv_snd l2)) (cv.Num 0))) := by
  rw [cv_st_union]; simp only [cv_if, c2b_pair', cv_fst, cv_snd, if_true, dite_eq_ite]

theorem hand_cv_ALOOKUP (v0 v1 : cv) : HOL.cv_ALOOKUP v0 v1 = (cv_if (cv_ispair v0) (cv_if (cv_ispair (cv_fst v0)) (cv_if (cv_eq (cv_fst (cv_fst v0)) v1) (cv.Pair (cv.Num 1) (cv_snd (cv_fst v0))) (HOL.cv_ALOOKUP (cv_snd v0) v1)) (cv.Num 0)) (cv.Num 0)) := by
  rcases v0 with _ | ⟨_ | ⟨k, v⟩, _⟩ <;> simp [cv_ALOOKUP, cv_ispair, cv_fst, cv_snd, if_num0, if_num1, if_one, if_pair, eq_true']
  by_cases h : k = v1 <;> simp [h, cv_ispair, cv_fst, cv_snd, if_num0, if_num1, if_one, if_pair, eq_true']

end CvNative
