/-
  Bitmaps of constants and `copy_words`.
-/
import CakeML.Aux.M13PartM.Comp

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

/-- The natural number behind `bitmap_chunk_bits`. -/
def cbits : List (Prop × Int) → Nat
  | [] => 1
  | (b,_) :: ws => 2 * cbits ws + if b then 1 else 0

theorem cbits_ge : ∀ ws, 2 ^ ws.length ≤ cbits ws
  | [] => by simp [cbits]
  | (b,i) :: ws => by
    have := cbits_ge ws
    simp only [cbits, List.length_cons, Nat.pow_succ]; omega

theorem cbits_lt : ∀ ws, cbits ws < 2 ^ (ws.length + 1)
  | [] => by simp [cbits]
  | (b,i) :: ws => by
    have := cbits_lt ws
    simp only [cbits, List.length_cons]
    rw [Nat.pow_succ]; split <;> omega

theorem chunk_eq {α : Type} : ∀ ws, (bitmap_chunk_bits ws : word α) = BitVec.ofNat (dimindex α) (cbits ws)
  | [] => rfl
  | (b,i) :: ws => by
    rw [bitmap_chunk_bits, cbits, chunk_eq ws]
    apply BitVec.eq_of_toNat_eq
    by_cases hb : b
    · simp [hb, BitVec.toNat_add, Nat.shiftLeft_eq, Nat.mul_comm]
    · simp [hb, Nat.shiftLeft_eq, Nat.mul_comm]

theorem chunk_toNat {α : Type} {ws : List (Prop × Int)} (h : ws.length < dimindex α) :
    (bitmap_chunk_bits ws : word α).toNat = cbits ws := by
  rw [chunk_eq, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (cbits_lt ws) (Nat.pow_le_pow_right (by omega) h))

theorem dimindex_pos (α : Type) : 0 < dimindex α := by
  unfold dimindex; split <;> omega

theorem fcp_iff {α : Type} {w : word α} {i : Nat} (h : i < dimindex α) : fcp_index w i ↔ w.toNat.testBit i = true := by
  unfold fcp_index; rw [if_pos h]; rfl

theorem chunk_to_bits_bound {α : Type} : ∀ ws, ws.length < dimindex α →
    fcp_index (bitmap_chunk_bits (α := α) ws) ws.length ∧
    ∀ i, ws.length < i ∧ i < dimindex α → ¬ fcp_index (bitmap_chunk_bits (α := α) ws) i := by
  intro ws h
  constructor
  · rw [fcp_iff h, chunk_toNat h, Nat.testBit_eq_decide_div_mod_eq]
    have h1 := cbits_ge ws
    have h2 := cbits_lt ws
    rw [Nat.pow_succ] at h2
    have : cbits ws / 2 ^ ws.length = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [this]
  · rintro i ⟨h1, h2⟩
    rw [fcp_iff h2, chunk_toNat h, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (cbits_lt ws) (Nat.pow_le_pow_right (by omega) h1))]
    simp

theorem chunk_to_bits_0' {α : Type} {b : Prop} {w : Int} {words : List (Prop × Int)} :
    fcp_index (bitmap_chunk_bits (α := α) ((b,w)::words)) 0 ↔ b := by
  have h0 := dimindex_pos α
  rw [fcp_iff h0, chunk_eq, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, cbits]
  by_cases hb : b <;> simp [hb, h0, Nat.testBit_zero]

theorem chunk_to_bits_0 {α : Type} {b : Prop} {w : Int} {words : List (Prop × Int)} :
    fcp_index (bitmap_chunk_bits (α := α) ((b,w)::words)) 0 ↔ b = true := by
  rw [chunk_to_bits_0']; simp

theorem word_msb_bitmap_chunk_bits {α : Type} {words : List (Prop × Int)} : words.length < dimindex α ∧ misc.good_dimindex α →
    (word_msb (bitmap_chunk_bits (α := α) words) ↔ words.length = dimindex α - 1) := by
  rintro ⟨h, _⟩
  obtain ⟨h1, h2⟩ := chunk_to_bits_bound (α := α) words h
  have h0 := dimindex_pos α
  unfold word_msb
  constructor
  · intro h3
    refine Classical.byContradiction fun h4 => h2 _ ⟨?_, ?_⟩ h3 <;> omega
  · intro h3; rw [← h3]; exact h1

theorem chunk_shift {α : Type} {b : Prop} {i : Int} {ws : List (Prop × Int)} (h : ws.length + 1 < dimindex α) :
    (bitmap_chunk_bits ((b,i)::ws) : word α) >>> 1 = bitmap_chunk_bits ws := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, chunk_toNat (by simpa using h), chunk_toNat (by omega), cbits, Nat.shiftRight_eq_div_pow]
  split <;> omega

theorem chunk_ne {α : Type} {b : Prop} {i : Int} {ws : List (Prop × Int)} (h : ws.length + 1 < dimindex α) :
    (bitmap_chunk_bits ((b,i)::ws) : word α) ≠ 0 ∧ (bitmap_chunk_bits ((b,i)::ws) : word α) ≠ 1 := by
  have h1 := chunk_toNat (α := α) (ws := (b,i)::ws) (by simpa using h)
  have h2 := cbits_ge ws
  have h3 := Nat.two_pow_pos ws.length
  rw [cbits] at h1
  constructor <;> intro h4 <;> rw [h4] at h1
  · simp at h1; omega
  · have : (1 : word α).toNat = 1 := by
      have := Nat.one_lt_two_pow (n := dimindex α) (by omega)
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    rw [this] at h1; omega

theorem go_thm {α : Type} (off : word α) (ys : List (word α)) (dm) : ∀ (words : List (Prop × Int)) (xs : List (word α)) a m fuel,
    words.length < dimindex α → wordSem.const_addresses a words dm → words.length < fuel →
    copy_words_for_pattern.go off (xs ++ words.map (fun p => i2w p.2) ++ ys) dm fuel (bitmap_chunk_bits words) xs.length a m =
      some (xs.length + words.length, a + bytes_in_word * n2w words.length,
        wordSem.const_writes a off (words.map (fun p => (p.1, i2w p.2))) m)
  | [], xs, a, m, fuel, h1, h2, h3 => by
    rw [copy_words_for_pattern.go]
    have h4 : (1 : word α) ≠ 0 := by
      intro h
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat] at this
      simp at h1; omega
    simp only [List.length_nil] at h3
    rw [if_neg (by omega), show (bitmap_chunk_bits [] : word α) = 1 from rfl, if_neg h4, if_pos rfl]
    simp [const_writes]
  | (b,i) :: ws, xs, a, m, fuel, h1, h2, h3 => by
    simp only [List.length_cons] at h1 h3
    rw [copy_words_for_pattern.go]
    obtain ⟨h4, h5⟩ := chunk_ne (α := α) (b := b) (i := i) h1
    obtain ⟨h6, h7⟩ := h2
    rw [if_neg (by omega), if_neg h4, if_neg h5, if_pos ⟨h6, by simp⟩, chunk_shift h1]
    have h8 := go_thm off ys dm ws (xs ++ [i2w i]) (a + bytes_in_word)
      (HOL.UPDATE a (.Word (if b then i2w i + off else i2w i)) m) (fuel-1) (by omega) h7 (by omega)
    have h9 : EL xs.length (xs ++ ((b,i)::ws).map (fun p => (i2w p.2 : word α)) ++ ys) = i2w i := by
      rw [Aux.EL_eq _ _ (by simp)]; simp
    rw [h9]
    simp only [chunk_to_bits_0', List.append_assoc, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.cons_append, List.nil_append] at h8 ⊢
    rw [h8]
    simp only [const_writes, biw_succ, Option.some.injEq, Prod.mk.injEq, and_true]
    omega

theorem map_true (words : List (Prop × Int)) (α : Type) :
    MAP (fun (b,i) => (b = true,(i2w i : word α))) words = words.map (fun p => (p.1, i2w p.2)) := by
  apply List.map_congr_left; rintro ⟨b, i⟩ _; simp

theorem copy_words_for_pattern_thm' {α : Type} (words : List (Prop × Int)) (xs : List (word α)) (a off : word α) ys dm m
    (h : words.length < dimindex α) (h2 : wordSem.const_addresses a words dm) :
    stackSem.copy_words_for_pattern (bitmap_chunk_bits words) xs.length a off (xs ++ words.map (fun p => i2w p.2) ++ ys) dm m =
      some (xs.length + words.length, a + bytes_in_word * n2w words.length,
        wordSem.const_writes a off (words.map (fun p => (p.1, i2w p.2))) m) := by
  unfold copy_words_for_pattern
  refine go_thm off ys dm words xs a m _ h h2 ?_
  show _ < (bitmap_chunk_bits words : word α).toNat + 2
  rw [chunk_toNat h]
  have := cbits_ge words
  have := Nat.lt_two_pow_self (n := words.length)
  omega

theorem copy_words_for_pattern_thm {α : Type} : ∀ words xs (a off : word α) ys dm m,
    words.length < dimindex α ∧ wordSem.const_addresses a words dm →
    stackSem.copy_words_for_pattern (bitmap_chunk_bits words) xs.length a off (xs ++ MAP (i2w ∘ Prod.snd) words ++ ys) dm m =
      some (xs.length + words.length, a + bytes_in_word * n2w words.length,
        wordSem.const_writes a off (MAP (fun (b,i) => (b = true,i2w i)) words) m) := by
  rintro words xs a off ys dm m ⟨h, h2⟩
  rw [map_true]
  exact copy_words_for_pattern_thm' words xs a off ys dm m h h2

/-! ### fuel -/

theorem go_le {α : Type} (off : word α) (bs : List (word α)) (dm) : ∀ fuel p i a m r,
    copy_words_for_pattern.go off bs dm fuel p i a m = some r → i ≤ r.1
  | 0, p, i, a, m, r, h => by rw [copy_words_for_pattern.go] at h; simp at h
  | fuel+1, p, i, a, m, r, h => by
    rw [copy_words_for_pattern.go] at h
    rw [if_neg (by omega)] at h
    split at h
    · simp at h
    split at h
    · cases h; exact Nat.le_refl _
    split at h
    · have := go_le off bs dm _ _ _ _ _ _ h; omega
    · simp at h

theorem cwf_fuel {α : Type} (off : word α) (bs : List (word α)) (dm) : ∀ f1 f2 i a m,
    bs.length < f1 + i → bs.length < f2 + i → copy_words_fuel f1 i a off bs dm m = copy_words_fuel f2 i a off bs dm m
  | 0, 0, i, a, m, h1, h2 => rfl
  | 0, f2+1, i, a, m, h1, h2 => by
    rw [copy_words_fuel, copy_words_fuel, if_pos (by omega)]
  | f1+1, 0, i, a, m, h1, h2 => by
    rw [copy_words_fuel, copy_words_fuel, if_pos (by omega)]
  | f1+1, f2+1, i, a, m, h1, h2 => by
    rw [copy_words_fuel, copy_words_fuel]
    split
    · rfl
    · dsimp only
      split
      · rfl
      · rename_i i1 a1 m1 h
        have := go_le off bs dm _ _ _ _ _ _ h
        simp only at this
        rw [cwf_fuel off bs dm f1 f2 i1 a1 m1 (by omega) (by omega)]

theorem copy_words' {α : Type} {xs ys : List (word α)} {dm m} {words : List (Prop × Int)} {a off : word α}
    (h1 : wordSem.const_addresses a words dm) (h2 : misc.good_dimindex α) (h3 : words.length < dimindex α) :
    stackSem.copy_words xs.length a off (xs ++ bitmap_chunk words ++ ys) dm m =
      (if words.length = dimindex α - 1 then
        stackSem.copy_words (xs.length + (words.length+1)) (a + bytes_in_word*n2w words.length) off
          (xs ++ bitmap_chunk words ++ ys) dm (wordSem.const_writes a off (words.map (fun p => (p.1,i2w p.2))) m)
       else some (a + bytes_in_word*n2w words.length, wordSem.const_writes a off (words.map (fun p => (p.1,i2w p.2))) m)) := by
  have h4 := copy_words_for_pattern_thm' words (xs ++ [bitmap_chunk_bits words]) a off ys dm m h3 h1
  have h5 : xs ++ [bitmap_chunk_bits words] ++ words.map (fun p => (i2w p.2 : word α)) ++ ys = xs ++ bitmap_chunk words ++ ys := by
    simp [bitmap_chunk]
  have h7 : (xs ++ [(bitmap_chunk_bits words : word α)]).length = xs.length + 1 := by simp
  rw [h5, h7] at h4
  have h6 : EL xs.length (xs ++ bitmap_chunk words ++ ys) = bitmap_chunk_bits words := by
    rw [Aux.EL_eq _ _ (by simp [bitmap_chunk])]; simp [bitmap_chunk]
  unfold copy_words
  rw [copy_words_fuel, if_neg (by simp [bitmap_chunk]), h6]
  simp only [h4, word_msb_bitmap_chunk_bits ⟨h3, h2⟩]
  split
  · rw [show xs.length + 1 + words.length = xs.length + (words.length + 1) by omega]
    exact cwf_fuel off _ dm _ _ _ _ _ (by omega) (by omega)
  · rfl

theorem map_pair (words : List (Prop × Int)) (α : Type) :
    MAP (fun (b,i) => (b,(i2w i : word α))) words = words.map (fun p => (p.1, i2w p.2)) := rfl

theorem copy_words {α : Type} {xs ys : List (word α)} {dm m} {words : List (Prop × Int)} {a off : word α} :
    wordSem.const_addresses a words dm ∧ misc.good_dimindex α ∧ words.length < dimindex α →
    stackSem.copy_words xs.length a off (xs ++ bitmap_chunk words ++ ys) dm m =
      (if words.length = dimindex α - 1 then
        stackSem.copy_words (xs.length + (words.length+1)) (a + bytes_in_word*n2w words.length) off
          (xs ++ bitmap_chunk words ++ ys) dm (wordSem.const_writes a off (MAP (fun (b,i) => (b,i2w i)) words) m)
       else some (a + bytes_in_word*n2w words.length, wordSem.const_writes a off (MAP (fun (b,i) => (b,i2w i)) words) m)) :=
  fun ⟨h1, h2, h3⟩ => copy_words' h1 h2 h3

theorem biw_add {α : Type} (a b : word α) (n m : Nat) : a + b * n2w n + b * n2w m = a + b * n2w (n+m) := by
  show a + b * BitVec.ofNat _ n + b * BitVec.ofNat _ m = a + b * BitVec.ofNat _ (n+m)
  rw [BitVec.ofNat_add, BitVec.mul_add, BitVec.add_assoc]

theorem copy_words_consts {α : Type} (hg : misc.good_dimindex α) (off : word α) (ys dm) : ∀ (n : Nat) (words : List (Prop × Int)) xs (a : word α) m,
    words.length = n → wordSem.const_addresses a words dm →
    stackSem.copy_words xs.length a off (xs ++ bitmap_consts words words.length ++ ys) dm m =
      some (a+bytes_in_word*n2w words.length, wordSem.const_writes a off (words.map (fun p => (p.1, i2w p.2))) m) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro words xs a m hn ha
    have hd : 31 ≤ dimindex α - 1 := by rcases hg with h | h <;> rw [h] <;> omega
    rw [bitmap_consts]
    split
    · rename_i h
      rw [copy_words' ha hg (by omega), if_neg (by omega)]
    · rename_i h
      have h1 : (words.take (dimindex α - 1)).length = dimindex α - 1 := by rw [List.length_take]; omega
      have h2 : (words.drop (dimindex α - 1)).length = words.length - (dimindex α - 1) := List.length_drop
      have h3 := (const_addresses_append (words.take (dimindex α - 1)) (words.drop (dimindex α - 1)) dm a).1
        (by rw [List.take_append_drop]; exact ha)
      rw [← h2, ← List.append_assoc xs, List.append_assoc (xs ++ _)]
      rw [copy_words' h3.1 hg (by omega), if_pos h1, ← List.append_assoc (xs ++ _)]
      have h4 := ih (words.length - (dimindex α - 1)) (by omega) (words.drop (dimindex α - 1))
        (xs ++ bitmap_chunk (words.take (dimindex α - 1))) _
        (const_writes a off ((words.take (dimindex α - 1)).map (fun p => (p.1, i2w p.2))) m) h2 h3.2
      rw [show (xs ++ (bitmap_chunk (words.take (dimindex α - 1)) : List (word α))).length =
        xs.length + ((words.take (dimindex α - 1)).length + 1) by simp [bitmap_chunk]] at h4
      rw [h4, biw_add, ← List.length_append, List.take_append_drop]
      have h5 := const_writes_append ((words.take (dimindex α - 1)).map (fun p => (p.1, (i2w p.2 : word α))))
        ((words.drop (dimindex α - 1)).map (fun p => (p.1, i2w p.2))) a off m
      rw [← List.map_append, List.take_append_drop, List.length_map] at h5
      rw [h5]

theorem copy_words_correct {α : Type} : ∀ words xs ys (a off : word α) dm m,
    wordSem.const_addresses a words dm ∧ misc.good_dimindex α →
    stackSem.copy_words xs.length a off (xs ++ bitmap_consts words words.length ++ ys) dm m =
      some (a+bytes_in_word*n2w words.length, wordSem.const_writes a off (MAP (fun (b,i) => (b = true,i2w i)) words) m) := by
  rintro words xs ys a off dm m ⟨h, hg⟩
  rw [map_true]
  exact copy_words_consts hg off ys dm _ words xs a m rfl h

end Aux.M13PartM
