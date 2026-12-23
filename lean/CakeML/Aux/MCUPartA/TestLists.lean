/-
  Auxiliary (certificates of the translated programs, part A): list functions of the translator test.
-/
import CakeML.Aux.MCUPartA.TestRules

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE
open ml_translator_test (append_v reverse_v reverse_1_v member_v zip2_v zip4_v last_v tabulate_aux_v aevery_aux_v
  adel_v state_fold_v state_fold_1_v list_rel_v map_v map_1_v map_again_v flat_v length_v take_v drop_v inc_list_v
  ZIP2 ZIP4 AEVERY_AUX ADEL state_fold inc_list)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type}

theorem t_append (A : α → v → Prop) (ys : List α) : ∀ xs : List α,
    Ap (LIST_TYPE A xs) (Ap (LIST_TYPE A ys) (LIST_TYPE A (xs ++ ys))) append_v := by
  unfold append_v
  intro xs
  induction xs with
  | nil =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u1 = _ := h1
    exact matV rfl rfl (varE rfl h2)
  | cons x xs ih =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    exact matV rfl rfl (consE rfl (varE rfl g1) (apE (apE (varE rfl ih) (varE rfl g2)) (varE rfl h2)))

theorem t_reverse (A : α → v → Prop) : ∀ xs : List α, Ap (LIST_TYPE A xs) (LIST_TYPE A xs.reverse) reverse_v := by
  unfold reverse_v
  intro xs
  induction xs with
  | nil =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain rfl : u1 = _ := h1
    exact matV rfl rfl (nilE rfl)
  | cons x xs ih =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    exact matV rfl rfl (congrE (appendE (apE (varE rfl ih) (varE rfl g2)) (consE rfl (varE rfl g1) (nilE rfl)))
      List.reverse_cons.symm)

theorem t_reverse1 (A : α → v → Prop) : ∀ xs : List α, Ap (LIST_TYPE A xs) (LIST_TYPE A xs.reverse) reverse_1_v := by
  unfold reverse_1_v
  intro xs
  induction xs with
  | nil =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain rfl : u1 = _ := h1
    exact matV rfl rfl (nilE rfl)
  | cons x xs ih =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    exact matV rfl rfl (congrE (appendE (apE (varE rfl ih) (varE rfl g2)) (consE rfl (varE rfl g1) (nilE rfl)))
      List.reverse_cons.symm)

theorem t_member (A : α → v → Prop) (hA : EqualityType A) (x : α) : ∀ xs : List α,
    Ap (A x) (Ap (LIST_TYPE A xs) (BOOL (MEMBER x xs))) member_v := by
  unfold member_v
  intro xs
  induction xs with
  | nil =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u2 = _ := h2
    exact matV rfl rfl (boolC falseE (by simp [MEMBER]))
  | cons y xs ih =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    exact matV rfl rfl (boolC (orG (polyEq hA (varE rfl h1) (varE rfl g1)) fun _ =>
      apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl g2)) (by simp [MEMBER]))

theorem t_zip2 (A : α → v → Prop) (B : β → v → Prop) : ∀ (xs : List α) (ys : List β) (z : Int), xs.length = ys.length →
    Ap (PAIR_TYPE (LIST_TYPE A) (LIST_TYPE B) (xs,ys)) (Ap (INT z) (LIST_TYPE (PAIR_TYPE A B) (ZIP2 (xs,ys) z))) zip2_v := by
  unfold zip2_v
  intro xs
  induction xs with
  | nil =>
    intro ys z hl
    cases ys with
    | cons => cases hl
    | nil =>
      refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
      obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
      obtain rfl : w1 = _ := g1
      obtain rfl : w2 = _ := g2
      rw [ZIP2]
      exact matV rfl rfl (matV rfl rfl (matV rfl rfl (nilE rfl)))
  | cons x xs ih =>
    intro ys z hl
    cases ys with
    | nil => cases hl
    | cons y ys =>
      have ih := ih ys 5 (Nat.succ.inj hl)
      refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
      obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
      obtain ⟨w3, w4, rfl, g3, g4⟩ := g1
      obtain ⟨w5, w6, rfl, g5, g6⟩ := g2
      rw [ZIP2]
      exact matV rfl rfl (matV rfl rfl (matV rfl rfl (consE rfl (pairE (varE rfl g3) (varE rfl g5))
        (apE (apE (varE rfl ih) (pairE (varE rfl g4) (varE rfl g6))) (intE 5)))))

theorem t_zip4 (A : α → v → Prop) (B : β → v → Prop) (xs : List α) (ys : List β) (hl : xs.length = ys.length) :
    Ap (PAIR_TYPE (LIST_TYPE A) (LIST_TYPE B) (xs,ys)) (LIST_TYPE (PAIR_TYPE A B) (ZIP4 (xs,ys))) zip4_v :=
  clE fun _ h => apE (apE (varE rfl (t_zip2 A B xs ys 6 hl)) (varE rfl h)) (intE 6)

theorem t_last [Nonempty α] (A : α → v → Prop) (hA : EqualityType A) : ∀ xs : List α, xs ≠ [] →
    Ap (LIST_TYPE A xs) (A (LAST xs)) last_v := by
  unfold last_v
  intro xs
  induction xs with
  | nil => intro h; exact (h rfl).elim
  | cons x xs ih =>
    intro _
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    refine matV rfl rfl (ifE (p := xs = [])
      (polyEq (cfLetAuto.EqualityType_LIST_TYPE A hA) (varE rfl g2) (nilE rfl)) (fun e => ?_) (fun e => ?_))
    · subst e; exact varE rfl g1
    · cases xs with
      | nil => exact (e rfl).elim
      | cons y ys => exact apE (varE rfl (ih e)) (varE rfl g2)

theorem t_tabulate (A : α → v → Prop) (f : Nat → α) (m : Nat) : ∀ k n (acc : List α), m - n = k →
    Ap (NUM n) (Ap (NUM m) (Ap (Arrow NUM A f) (Ap (LIST_TYPE A acc)
      (LIST_TYPE A (mllist.tabulate_aux n m f acc))))) tabulate_aux_v := by
  unfold tabulate_aux_v
  intro k
  induction k with
  | zero =>
    intro n acc hk
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => ?_
    refine letE (numGe (varE rfl h1) (varE rfl h2)) fun w hw => ?_
    refine ifE (varE rfl hw) (fun e => ?_) (fun e => by omega)
    rw [mllist.tabulate_aux, dif_pos e]
    exact apE (varE rfl (t_reverse A acc)) (varE rfl h4)
  | succ k ih =>
    intro n acc hk
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => ?_
    refine letE (numGe (varE rfl h1) (varE rfl h2)) fun w hw => ?_
    refine ifE (varE rfl hw) (fun e => by omega) (fun e => ?_)
    have ih := ih (n + 1) (f n :: acc) (by omega)
    rw [mllist.tabulate_aux, dif_neg e]
    exact letE (apE (varE rfl (arr1 h3)) (varE rfl h1)) fun w3 g3 => letE (succE (varE rfl h1)) fun w2 g2 =>
      letE (consE rfl (varE rfl g3) (varE rfl h4)) fun w1 g1 =>
      apE (apE (apE (apE (varE rfl ih) (varE rfl g2)) (varE rfl h2)) (varE rfl h3)) (varE rfl g1)

theorem t_aevery (A : α → v → Prop) (B : β → v → Prop) (hA : EqualityType A) (Q : α × β → Prop) :
    ∀ (xs : List (α × β)) (aux : List α),
    Ap (LIST_TYPE A aux) (Ap (Arrow (PAIR_TYPE A B) BOOL Q) (Ap (LIST_TYPE (PAIR_TYPE A B) xs)
      (BOOL (AEVERY_AUX aux Q xs)))) aevery_aux_v := by
  unfold aevery_aux_v
  intro xs
  induction xs with
  | nil =>
    intro aux
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    obtain rfl : u3 = _ := h3
    exact matV rfl rfl trueE
  | cons p xs ih =>
    intro aux
    obtain ⟨x, y⟩ := p
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    obtain ⟨w1, w2, rfl, ⟨w3, w4, rfl, g3, g4⟩, g2⟩ := h3
    refine matV rfl rfl (matV rfl rfl ?_)
    refine ifE (apE (apE (varE rfl (t_member A hA x aux)) (varE rfl g3)) (varE rfl h1)) (fun e => ?_) (fun e => ?_)
    · rw [AEVERY_AUX, if_pos e]
      exact apE (apE (apE (varE rfl (ih aux)) (varE rfl h1)) (varE rfl h2)) (varE rfl g2)
    · rw [AEVERY_AUX, if_neg e]
      exact andG (apE (varE rfl (arr1 h2)) (pairE (varE rfl g3) (varE rfl g4))) fun _ =>
        apE (apE (apE (varE rfl (ih (x :: aux))) (consE rfl (varE rfl g3) (varE rfl h1))) (varE rfl h2)) (varE rfl g2)

theorem t_adel (A : α → v → Prop) (B : β → v → Prop) (hA : EqualityType A) (z : α) : ∀ (xs : List (α × β)),
    Ap (LIST_TYPE (PAIR_TYPE A B) xs) (Ap (A z) (LIST_TYPE (PAIR_TYPE A B) (ADEL xs z))) adel_v := by
  unfold adel_v
  intro xs
  induction xs with
  | nil =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u1 = _ := h1
    exact matV rfl rfl (nilE rfl)
  | cons p xs ih =>
    obtain ⟨x, y⟩ := p
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, ⟨w3, w4, rfl, g3, g4⟩, g2⟩ := h1
    refine matV rfl rfl (matV rfl rfl ?_)
    refine ifE (polyEq hA (varE rfl g3) (varE rfl h2)) (fun e => ?_) (fun e => ?_)
    · rw [ADEL, if_pos e]
      exact apE (apE (varE rfl ih) (varE rfl g2)) (varE rfl h2)
    · rw [ADEL, if_neg e]
      exact consE rfl (pairE (varE rfl g3) (varE rfl g4)) (apE (apE (varE rfl ih) (varE rfl g2)) (varE rfl h2))

theorem t_fold : ∀ (xs : List Nat) (s : Nat),
    Ap (LIST_TYPE NUM xs) (Ap (NUM s) (NUM (state_fold xs s))) state_fold_v := by
  unfold state_fold_v
  intro xs
  induction xs with
  | nil =>
    intro s
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u1 = _ := h1
    exact matV rfl rfl (varE rfl h2)
  | cons x xs ih =>
    intro s
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    exact matV rfl rfl (apE (apE (varE rfl (ih (s + x))) (varE rfl g2)) (numAdd (varE rfl h2) (varE rfl g1)))

theorem t_fold1 : ∀ (xs : List Nat) (s : Nat),
    Ap (LIST_TYPE NUM xs) (Ap (NUM s) (NUM (state_fold xs s))) state_fold_1_v := by
  unfold state_fold_1_v
  intro xs
  induction xs with
  | nil =>
    intro s
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u1 = _ := h1
    exact matV rfl rfl (varE rfl h2)
  | cons x xs ih =>
    intro s
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    exact matV rfl rfl (apE (apE (varE rfl (ih (s + x))) (varE rfl g2)) (numAdd (varE rfl h2) (varE rfl g1)))

theorem t_list_rel (A : α → v → Prop) (B : β → v → Prop) (R : α → β → Prop) : ∀ (xs : List α) (ys : List β),
    Ap (Arrow A (Arrow B BOOL) R) (Ap (LIST_TYPE A xs) (Ap (LIST_TYPE B ys) (BOOL (LIST_REL R xs ys)))) list_rel_v := by
  unfold list_rel_v
  intro xs
  induction xs with
  | nil =>
    intro ys
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    obtain rfl : u2 = _ := h2
    cases ys with
    | nil =>
      obtain rfl : u3 = _ := h3
      exact matV rfl rfl (matV rfl rfl trueE)
    | cons y ys =>
      obtain ⟨w1, w2, rfl, g1, g2⟩ := h3
      exact matV rfl rfl (matV rfl rfl falseE)
  | cons x xs ih =>
    intro ys
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    cases ys with
    | nil =>
      obtain rfl : u3 = _ := h3
      exact matV rfl rfl (matV rfl rfl falseE)
    | cons y ys =>
      obtain ⟨w3, w4, rfl, g3, g4⟩ := h3
      exact matV rfl rfl (matV rfl rfl (andG (apE (apE (varE rfl (arr2 h1)) (varE rfl g1)) (varE rfl g3)) fun _ =>
        apE (apE (apE (varE rfl (ih ys)) (varE rfl h1)) (varE rfl g2)) (varE rfl g4)))

/-- `map`, for a function value that is correct on the members of the list -/
theorem t_map (A : α → v → Prop) (B : β → v → Prop) (f : α → β) : ∀ xs : List α,
    Ap (fun w => ∀ x ∈ xs, Ap (A x) (B (f x)) w) (Ap (LIST_TYPE A xs) (LIST_TYPE B (xs.map f))) map_v := by
  unfold map_v
  intro xs
  induction xs with
  | nil =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u2 = _ := h2
    exact matV rfl rfl (nilE rfl)
  | cons x xs ih =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    exact matV rfl rfl (consE rfl (apE (varE rfl (h1 x List.mem_cons_self)) (varE rfl g1))
      (apE (apE (varE rfl ih) (varE rfl fun y hy => h1 y (List.mem_cons_of_mem _ hy))) (varE rfl g2)))

theorem t_map1 (A : α → v → Prop) (B : β → v → Prop) (f : α → β) : ∀ xs : List α,
    Ap (fun w => ∀ x ∈ xs, Ap (A x) (B (f x)) w) (Ap (LIST_TYPE A xs) (LIST_TYPE B (xs.map f))) map_1_v := by
  unfold map_1_v
  intro xs
  induction xs with
  | nil =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u2 = _ := h2
    exact matV rfl rfl (nilE rfl)
  | cons x xs ih =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    exact matV rfl rfl (consE rfl (apE (varE rfl (h1 x List.mem_cons_self)) (varE rfl g1))
      (apE (apE (varE rfl ih) (varE rfl fun y hy => h1 y (List.mem_cons_of_mem _ hy))) (varE rfl g2)))

theorem t_map_again (A : α → v → Prop) (B : β → v → Prop) (f : α → β) : ∀ xs : List α,
    Ap (Arrow A B f) (Ap (LIST_TYPE A xs) (LIST_TYPE B (ml_translator_test.map_again f xs))) map_again_v := by
  unfold map_again_v
  intro xs
  induction xs with
  | nil =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u2 = _ := h2
    exact matV rfl rfl (nilE rfl)
  | cons x xs ih =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    exact matV rfl rfl (consE rfl (apE (varE rfl (arr1 h1)) (varE rfl g1))
      (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl g2)))

theorem t_flat (A : α → v → Prop) : ∀ xs : List (List α),
    Ap (LIST_TYPE (LIST_TYPE A) xs) (LIST_TYPE A (FLAT xs)) flat_v := by
  unfold flat_v
  intro xs
  induction xs with
  | nil =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain rfl : u1 = _ := h1
    exact matV rfl rfl (nilE rfl)
  | cons x xs ih =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    exact matV rfl rfl (appendE (varE rfl g1) (apE (varE rfl ih) (varE rfl g2)))

theorem t_length (A : α → v → Prop) : ∀ xs : List α, Ap (LIST_TYPE A xs) (NUM xs.length) length_v := by
  unfold length_v
  intro xs
  induction xs with
  | nil =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain rfl : u1 = _ := h1
    exact matV rfl rfl zeroE
  | cons x xs ih =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    exact matV rfl rfl (succE (apE (varE rfl ih) (varE rfl g2)))

theorem t_take (A : α → v → Prop) : ∀ (xs : List α) (n : Nat),
    Ap (NUM n) (Ap (LIST_TYPE A xs) (LIST_TYPE A (xs.take n))) take_v := by
  unfold take_v
  intro xs
  induction xs with
  | nil =>
    intro n
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u2 = _ := h2
    exact matV rfl rfl (congrE (nilE rfl) List.take_nil.symm)
  | cons x xs ih =>
    intro n
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    refine matV rfl rfl (ifE (numEq (varE rfl h1) zeroE) (fun e => ?_) (fun e => ?_))
    · subst e; exact nilE rfl
    · cases n with
      | zero => exact (e rfl).elim
      | succ n => exact consE rfl (varE rfl g1) (apE (apE (varE rfl (ih n)) (predE (varE rfl h1))) (varE rfl g2))

theorem t_drop (A : α → v → Prop) : ∀ (xs : List α) (n : Nat),
    Ap (NUM n) (Ap (LIST_TYPE A xs) (LIST_TYPE A (xs.drop n))) drop_v := by
  unfold drop_v
  intro xs
  induction xs with
  | nil =>
    intro n
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u2 = _ := h2
    exact matV rfl rfl (congrE (nilE rfl) List.drop_nil.symm)
  | cons x xs ih =>
    intro n
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    refine matV rfl rfl (ifE (numEq (varE rfl h1) zeroE) (fun e => ?_) (fun e => ?_))
    · subst e; exact consE rfl (varE rfl g1) (varE rfl g2)
    · cases n with
      | zero => exact (e rfl).elim
      | succ n => exact apE (apE (varE rfl (ih n)) (predE (varE rfl h1))) (varE rfl g2)

theorem t_inc_list : Arrow (LIST_TYPE NUM) (LIST_TYPE NUM) inc_list inc_list_v :=
  clA fun xs _ h => apE (apE (varE rfl (t_map_again NUM NUM (fun x => x + 1) xs))
    (funA fun _ _ g => numAdd (varE rfl g) (numAdd zeroE oneE))) (varE rfl h)

end Aux.MCUPartA
