import CakeML.Compiler.Backend.BvlJump
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.Semantics.BvlProps
import CakeML.Aux.PartA.Basic

open Classical
noncomputable section
namespace Aux.M11PartC
open HOL bvl bvl_jump bvlSem bvlProps

theorem jump_less {κ φ : Type} (cmp : closLang.int_op) (a b : Int) (env : List bvlSem.v) (s : bvlSem.state κ φ)
    (h : cmp = .Less ∨ (cmp = .Smallnum .SmallLess ∧ semanticPrimitives.index_in_bounds none a ∧
      semanticPrimitives.index_in_bounds none b)) :
    bvlSem.evaluate ([.Op (.IntOp cmp) [.Op (.IntOp (.Const a)) [], .Var 0]], .Number b :: env, s) =
      (semanticPrimitives.Rval [Boolv (b < a)], s) := by
  obtain ⟨-, hcons, hvar, -, -, -, -, hop, -⟩ := @bvlSem.evaluate_def κ φ
  have h1 : bvlSem.evaluate ([.Op (.IntOp (.Const a)) []], .Number b :: env, s) =
      (semanticPrimitives.Rval [.Number a], s) := by
    rw [hop, bvlSem.evaluate_def.1]; rfl
  have h2 : bvlSem.evaluate ([.Var 0], .Number b :: env, s) =
      (semanticPrimitives.Rval [.Number b], s) := by
    rw [hvar, if_pos (by simp)]; rfl
  rw [hop, hcons, h1]
  simp only [h2]
  rcases h with rfl | ⟨rfl, ha, hb⟩
  · rfl
  · simp only [HD, REVERSE, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      bvlSem.do_app, do_int_app, backendProps.bounded_smallnum_app, backendProps.smallnum_app, ha, hb,
      and_self, if_true, OPTION_MAP]

theorem Boolv_TF : Boolv True ≠ Boolv False := by
  intro h; exact absurd ((bvlProps.Boolv_11 True False).1 h) (by simp)

theorem jump_list {κ φ : Type} : ∀ m n xs k (env : List bvlSem.v) (s : bvlSem.state κ φ), xs.length ≤ m → k < xs.length →
    bvlSem.evaluate ([bvl_jump.JumpList n xs], .Number (Int.ofNat (n+k)) :: env, s) =
      bvlSem.evaluate ([HOL.EL k xs], .Number (Int.ofNat (n+k)) :: env, s) := by
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro n xs k env s hm hk
    rw [JumpList]
    by_cases h0 : xs.length = 0
    · omega
    by_cases h1 : xs.length = 1
    · simp only [h1]
      have : k = 0 := by omega
      subst this
      simp [EL]
    simp only [h0, h1, dite_false]
    obtain ⟨-, -, -, hif, -⟩ := @bvlSem.evaluate_def κ φ
    rw [hif, jump_less]
    · simp only [HD, bvlProps.Boolv_11]
      by_cases hlt : k < xs.length / 2
      · have hh : (Int.ofNat (n + k) < Int.ofNat (n + xs.length / 2)) := by
          simp only [Int.ofNat_eq_natCast]; omega
        simp only [hh, if_true]
        rw [ih n (xs.take (xs.length / 2)) k env s (by simp only [List.length_take]; omega)
          (by simp only [List.length_take]; omega)]
        rw [_root_.Aux.EL_eq k _ (by simp only [List.length_take]; omega), _root_.Aux.EL_eq k xs hk]
        simp
      · have hh : ¬ (Int.ofNat (n + k) < Int.ofNat (n + xs.length / 2)) := by
          simp only [Int.ofNat_eq_natCast]; omega
        simp only [hh, if_false, if_true]
        have := ih (n + xs.length / 2) (xs.drop (xs.length / 2)) (k - xs.length / 2) env s
          (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)
        have e : n + xs.length / 2 + (k - xs.length / 2) = n + k := by omega
        rw [e] at this
        simp only [true_iff, if_false, if_true, this]
        rw [_root_.Aux.EL_eq _ _ (by simp only [List.length_drop]; omega), _root_.Aux.EL_eq k xs hk]
        simp only [List.getElem_drop]
        have e2 : xs.length / 2 + (k - xs.length / 2) = k := by omega
        simp only [e2]
    · split
      · right
        refine ⟨rfl, ?_, ?_⟩ <;> simp only [semanticPrimitives.index_in_bounds, Int.ofNat_eq_natCast] <;> omega
      · left; rfl

end Aux.M11PartC
namespace bvl_jumpProof
open HOL bvl bvl_jump bvlSem bvlProps

/- HOL4: !n xs k. k < LENGTH xs ==> evaluate ([JumpList n xs],Number (&(n+k))::env,s) = evaluate ([EL k xs],Number (&(n+k))::env,s) -/
theorem evaluate_JumpList {κ φ : Type} : ∀ n xs k (env : List bvlSem.v) (s : bvlSem.state κ φ), k < xs.length →
    evaluate ([bvl_jump.JumpList n xs], .Number (Int.ofNat (n+k)) :: env, s) =
      evaluate ([HOL.EL k xs], .Number (Int.ofNat (n+k)) :: env, s) :=
  fun n xs k env s h => _root_.Aux.M11PartC.jump_list xs.length n xs k env s (Nat.le_refl _) h

/- HOL4: (evaluate ([x],env,s) = (Rval [Number (&n)],t)) /\ n < LENGTH xs ==> evaluate ([Jump x xs],env,s) = evaluate ([EL n xs],Number (&n)::env,t) -/
theorem evaluate_Jump {κ φ : Type} (env : List bvlSem.v) (s : bvlSem.state κ φ) (t : bvlSem.state κ φ) :
    (evaluate ([x], env, s) = (semanticPrimitives.Rval [.Number (Int.ofNat n)], t)) ∧ n < xs.length →
      evaluate ([bvl_jump.Jump x xs], env, s) = evaluate ([HOL.EL n xs], .Number (Int.ofNat n) :: env, t) := by
  rintro ⟨h, hn⟩
  obtain ⟨-, -, -, -, hlet, -⟩ := @bvlSem.evaluate_def κ φ
  rw [Jump, hlet, h]
  have := evaluate_JumpList 0 xs n env t hn
  simpa using this

/- HOL4: ∀n xs. get_code_labels (JumpList n xs) = BIGUNION (set (MAP get_code_labels xs)) -/
theorem bvl_get_code_labels_JumpList : ∀ n xs,
    get_code_labels (bvl_jump.JumpList n xs) = BIGUNION (HOL.LIST_TO_SET (xs.map get_code_labels)) := by
  have key : ∀ m n xs, xs.length ≤ m → get_code_labels (bvl_jump.JumpList n xs) =
      BIGUNION (HOL.LIST_TO_SET (xs.map get_code_labels)) := by
    obtain ⟨hv, hif, -, -, -, -, -, -, hop⟩ := bvlProps.get_code_labels_def
    intro m
    induction m with
    | zero =>
      intro n xs h
      have : xs = [] := List.length_eq_zero_iff.1 (by omega)
      subst this
      rw [JumpList]
      simp only [List.length_nil, dite_true, hop, closLang.assign_get_code_label]
      funext i; simp [UNION, EMPTY, BIGUNION, LIST_TO_SET]
    | succ m ih =>
      intro n xs h
      rw [JumpList]
      by_cases h0 : xs.length = 0
      · have : xs = [] := List.length_eq_zero_iff.1 (by omega)
        subst this
        simp only [List.length_nil, dite_true, hop, closLang.assign_get_code_label]
        funext i; simp [UNION, EMPTY, BIGUNION, LIST_TO_SET]
      by_cases h1 : xs.length = 1
      · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h1
        simp only [List.length_singleton, Nat.one_ne_zero, dite_false, dite_true, HD]
        funext i; simp [BIGUNION, LIST_TO_SET]
      simp only [h0, h1, dite_false, hif, hop]
      rw [ih _ _ (by simp only [List.length_take]; omega), ih _ _ (by simp only [List.length_drop]; omega)]
      have e : xs.map get_code_labels = (xs.take (xs.length / 2)).map get_code_labels ++
          (xs.drop (xs.length / 2)).map get_code_labels := by
        rw [← List.map_append, List.take_append_drop]
      rw [e]
      generalize (xs.take (xs.length / 2)).map get_code_labels = A
      generalize (xs.drop (xs.length / 2)).map get_code_labels = B
      funext i
      split <;> simp [UNION, EMPTY, BIGUNION, LIST_TO_SET, closLang.assign_get_code_label, hop, hv, or_and_right, exists_or]
  exact fun n xs => key xs.length n xs (Nat.le_refl _)

end bvl_jumpProof
