import CakeML.Aux.PartA.Basic

/-! `word_concat` joins its arguments at the type `'a + 'b`, as HOL4 does. These lemmas give the arithmetic form for finite index types.
    An infinite index type has width 1, and so has the join, so the arithmetic form is false there (HOL4 agrees). -/

open Classical HOL
noncomputable section
namespace Aux

theorem word_concat_eq {α β γ : Type} (v : HOL.word α) (w : HOL.word β)
    (h : HOL.dimindex (Sum α β) = HOL.dimindex α + HOL.dimindex β) :
    word_concat v w = (HOL.n2w (HOL.w2n v * 2 ^ HOL.dimindex β + HOL.w2n w) : HOL.word γ) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word_concat, word_join, HOL.w2w, HOL.w2n, HOL.n2w,
    BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [h]
  have hvA : HOL.w2n v < 2 ^ HOL.dimindex α :=
    BitVec.toNat_lt_twoPow_of_le (Nat.le_refl _)
  have hwB : HOL.w2n w < 2 ^ HOL.dimindex β :=
    BitVec.toNat_lt_twoPow_of_le (Nat.le_refl _)
  have hvSum : HOL.w2n v < 2 ^ (HOL.dimindex α + HOL.dimindex β) := by
    exact Nat.lt_of_lt_of_le hvA (Nat.pow_le_pow_right (by omega) (by omega))
  have hwSum : HOL.w2n w < 2 ^ (HOL.dimindex α + HOL.dimindex β) := by
    exact Nat.lt_of_lt_of_le hwB (Nat.pow_le_pow_right (by omega) (by omega))
  have hor : HOL.w2n v <<< HOL.dimindex β ||| HOL.w2n w =
      HOL.w2n v * 2 ^ HOL.dimindex β + HOL.w2n w := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (b := HOL.w2n w) hwB]
    simp [Nat.shiftLeft_eq]
  have hshiftSum : HOL.w2n v <<< HOL.dimindex β <
      2 ^ (HOL.dimindex α + HOL.dimindex β) := by
    rw [Nat.shiftLeft_eq, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hvA (Nat.two_pow_pos _)
  simp only [Nat.mod_eq_of_lt hvSum, Nat.mod_eq_of_lt hwSum,
    Nat.mod_eq_of_lt hshiftSum]
  rw [hor]

/-- Enumerate both disjoint summands before applying the minimum width of one. -/
theorem dimindex_sum_card {α β : Type}
    (ha : FINITE (UNIV : set α)) (hb : FINITE (UNIV : set β)) :
    dimindex (Sum α β) = max 1 (CARD (UNIV : set α) + CARD (UNIV : set β)) := by
  obtain ⟨xs, hx, ex⟩ := Aux.FINITE_list ha
  obtain ⟨ys, hy, ey⟩ := Aux.FINITE_list hb
  let zs : List (Sum α β) := xs.map Sum.inl ++ ys.map Sum.inr
  have enum : ∀ z, (UNIV : set (Sum α β)) z ↔ z ∈ zs := by
    intro z
    cases z with
    | inl a => simp [UNIV, zs, (ex a).mp trivial]
    | inr b => simp [UNIV, zs, (ey b).mp trivial]
  have distinct : zs.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map _ (fun _ _ h e => h (Sum.inl.inj e)) hx,
      List.Pairwise.map _ (fun _ _ h e => h (Sum.inr.inj e)) hy, ?_⟩
    intro x h y k
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp k
    exact Sum.inl_ne_inr
  rw [dimindex, if_pos (Aux.FINITE_of_list _ _ enum), Aux.CARD_eq _ _ distinct enum,
    Aux.CARD_eq _ _ hx ex, Aux.CARD_eq _ _ hy ey]
  simp [zs]

theorem dimindex_le_sum_right {α β : Type}
    (ha : FINITE (UNIV : set α)) (hb : FINITE (UNIV : set β)) :
    dimindex β ≤ dimindex (Sum α β) := by
  rw [dimindex_sum_card ha hb, dimindex, if_pos hb]
  omega

private theorem card_pos {α : Type} [Nonempty α] (ha : FINITE (UNIV : set α)) :
    0 < CARD (UNIV : set α) := by
  obtain ⟨xs, hx, ex⟩ := Aux.FINITE_list ha
  rw [Aux.CARD_eq _ _ hx ex]
  have h := (ex (Classical.choice ‹Nonempty α›)).mp trivial
  cases xs <;> simp_all

theorem dimindex_sum_of_finite {α β : Type} [Nonempty α] [Nonempty β]
    (ha : FINITE (UNIV : set α)) (hb : FINITE (UNIV : set β)) :
    dimindex (Sum α β) = dimindex α + dimindex β := by
  rw [dimindex_sum_card ha hb, dimindex, if_pos ha, dimindex, if_pos hb]
  have := card_pos ha
  have := card_pos hb
  omega

theorem finite_fin (n : Nat) : FINITE (UNIV : set (Fin n)) :=
  Aux.FINITE_of_list (List.finRange n) _ (fun x => by simp [UNIV])

theorem dimindex_sum_fin (n m : Nat) (hn : 0 < n) (hm : 0 < m) :
    dimindex (Sum (Fin n) (Fin m)) = dimindex (Fin n) + dimindex (Fin m) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact dimindex_sum_of_finite (finite_fin n) (finite_fin m)

/-- Numeral widths discharge the two typeclass arguments during rewriting. -/
theorem word_concat_fin {n m : Nat} [NeZero n] [NeZero m] {γ : Type}
    (a : word (Fin n)) (b : word (Fin m)) :
    (word_concat a b : word γ) = n2w (w2n a * 2 ^ dimindex (Fin m) + w2n b) :=
  word_concat_eq a b (dimindex_sum_fin n m
    (Nat.pos_of_ne_zero (NeZero.ne n)) (Nat.pos_of_ne_zero (NeZero.ne m)))

/-- When the low operand fits, truncation of the high operand happens
    independently of the low bits, even for empty Lean index types. -/
theorem word_join_low {α β : Type} (a : word α) (b : word β)
    (h : dimindex β ≤ dimindex (Sum α β)) :
    w2n (word_join a b) =
      w2n a % 2 ^ (dimindex (Sum α β) - dimindex β) * 2 ^ dimindex β + w2n b := by
  have hw := BitVec.toNat_lt_twoPow_of_le (x := b) h
  have hs : 2 ^ dimindex (Sum α β) =
      2 ^ (dimindex (Sum α β) - dimindex β) * 2 ^ dimindex β := by
    rw [← Nat.pow_add, Nat.sub_add_cancel h]
  simp only [word_join, w2n, w2w, n2w, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [hs, Nat.mul_mod_mul_right, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt]

theorem concat_add_low {α β γ : Type} (a : word α) (b : word β) (y : Nat)
    (h : dimindex β ≤ dimindex (Sum α β)) (hy : w2n b + y < 2 ^ dimindex β) :
    (word_concat a b : word γ) + n2w y = word_concat a (b + n2w y) := by
  have low : w2n (b + n2w y) = w2n b + y := by
    simp only [w2n, n2w, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod,
      Nat.mod_eq_of_lt hy]
  unfold word_concat w2w
  rw [word_join_low a b h, word_join_low a _ h, low]
  apply BitVec.eq_of_toNat_eq
  simp only [n2w, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod,
    Nat.mod_add_mod, Nat.add_assoc]

theorem fcp_index_in_range {α : Type} (w : HOL.word α) (i : Nat)
    (h : i < HOL.dimindex α) :
    fcp_index w i = (w.getLsbD i = true) := by simp [fcp_index, h]

/-- One representative works simultaneously for every word of this type. -/
theorem fcp_index_in_range_representative {α : Type} (i : Nat) :
    ∃ j, j < dimindex α ∧ ∀ v : word α, fcp_index v i = fcp_index v j := by
  by_cases h : i < dimindex α
  · exact ⟨i, h, fun _ => rfl⟩
  · let j := finite_index (α := α) i
    refine ⟨j.val, j.isLt, fun v => ?_⟩
    rw [fcp_index_in_range v _ j.isLt, fcp_index, if_neg h]

theorem fcp_index_uniform {α : Type} (_w : word α) (i : Nat) :
    ∃ j, j < dimindex α ∧ ∀ v : word α, fcp_index v i = fcp_index v j :=
  fcp_index_in_range_representative i

theorem fcp_index_width_one {α : Type} (h : dimindex α = 1) (w : word α) (i : Nat) :
    fcp_index w i = fcp_index w 0 := by
  obtain ⟨j,hj,e⟩ := fcp_index_in_range_representative (α := α) i
  rw [e w, show j = 0 by omega]

theorem fcp_index_fin_one (w : word (Fin 1)) (i : Nat) : fcp_index w i = fcp_index w 0 :=
  fcp_index_width_one (Aux.dimindex_fin 1 (by decide)) w i

end Aux
