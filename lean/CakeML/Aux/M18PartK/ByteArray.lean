import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProofDefs

namespace Aux.M18PartK
open Classical HOL set_sep data_to_word_memoryProof
open misc (word_list good_dimindex)
open wordSem (word_loc Word mem_load_byte_aux)

variable {α : Type}

theorem update_length {γ : Type} (xs : List γ) (i : Nat) (x : γ) :
    LENGTH xs = LENGTH (LUPDATE x i xs) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons y ys ih =>
    cases i <;> simp [LENGTH, LUPDATE, show ∀ j, (LUPDATE x j ys).length = ys.length from fun j => (ih j).symm]

theorem el_drop {γ : Type} [Nonempty γ] (xs : List γ) (k i : Nat) (hi : i < LENGTH xs)
    (hk : k ≤ i) : EL (i - k) (DROP k xs) = EL i xs := by
  induction k generalizing xs i with
  | zero => simp [DROP]
  | succ k ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero i hi)
    | cons y ys =>
      cases i with
      | zero => omega
      | succ i =>
        simp only [DROP, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub, EL, TL]
        exact ih ys i (Nat.lt_of_succ_lt_succ hi) (Nat.le_of_succ_le_succ hk)

def within {γ : Type} (P : set (set γ)) (s : set γ) : Prop :=
  ∃ t, SUBSET t s ∧ P t

theorem parts {γ : Type} {P Q : set (set γ)} {s : set γ} (h : within (STAR P Q) s) :
    within P s ∧ within Q s := by
  obtain ⟨t, ht, u, v, ⟨huv, _⟩, hp, hq⟩ := h
  subst t
  exact ⟨⟨u, fun x hx => ht x (.inl hx), hp⟩, ⟨v, fun x hx => ht x (.inr hx), hq⟩⟩

theorem read_cons {γ : Type} {a : word α} {m : word α → γ} {dm : set (word α)}
    {x : γ} {xs : List γ} (h : within (word_list a (x :: xs)) (fun2set (m, dm))) :
    m a = x ∧ dm a ∧ within (word_list (word_add a bytes_in_word) xs) (fun2set (m, dm)) := by
  rw [word_list] at h
  obtain ⟨⟨t, hs, ht⟩, hr⟩ := parts h
  unfold one at ht
  subst t
  obtain ⟨b, he, hd⟩ := hs (a, x) (.inl rfl)
  cases he
  exact ⟨rfl, hd, hr⟩

theorem log_power (k : Nat) : LOG2 (2 ^ k) = k := by
  have h : ∃ j : Nat, 2 ^ j ≤ (2 : Nat) ^ k ∧ 2 ^ k < 2 ^ (j + 1) :=
    ⟨k, Nat.le_refl _, Nat.pow_lt_pow_right (by decide) (by omega)⟩
  have he := Classical.epsilon_spec h
  have hp : 0 < (2 : Nat) ^ k := Nat.pow_pos (by decide)
  rw [LOG2, LOG, if_pos ⟨by decide, hp⟩]
  exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp he.1)
    (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp he.2))

theorem align_nat (hd : good_dimindex α) (a : word α) :
    (byte_align a).toNat = a.toNat - a.toNat % (dimindex α / 8) := by
  have hp : dimindex α - 1 + 1 = dimindex α := by unfold good_dimindex at hd; omega
  have hlog : 2 ^ LOG2 (dimindex α / 8) = dimindex α / 8 := by
    rcases hd with h | h
    · rw [h, show 32 / 8 = (2 : Nat) ^ 2 by decide, log_power]
    · rw [h, show 64 / 8 = (2 : Nat) ^ 3 by decide, log_power]
  unfold byte_align align word_slice SLICE MOD_2EXP w2n n2w
  rw [BitVec.toNat_ofNat, hp, Nat.mod_eq_of_lt a.isLt, hlog, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt

theorem aligned_iff (hd : good_dimindex α) (a : word α) :
    byte_aligned a ↔ a.toNat % (dimindex α / 8) = 0 := by
  change byte_align a = a ↔ _
  rw [← BitVec.toNat_inj, align_nat hd]
  have := Nat.mod_le a.toNat (dimindex α / 8)
  omega

theorem aligned_step (hd : good_dimindex α) (a : word α) (ha : byte_aligned a) (n : Nat) :
    byte_aligned (word_add a (word_mul bytes_in_word (n2w n))) := by
  rw [aligned_iff hd] at ha ⊢
  simp only [word_add, word_mul, bytes_in_word, n2w, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat]
  generalize a.toNat = z at *
  rcases hd with h | h <;> rw [h] at ha ⊢ <;> omega

theorem aligned_next (hd : good_dimindex α) (a : word α) (ha : byte_aligned a) :
    byte_aligned (word_add a bytes_in_word) := by
  simpa [word_mul, n2w] using aligned_step hd a ha 1

theorem align_offset (hd : good_dimindex α) (a : word α) (ha : byte_aligned a)
    (i : Nat) (hi : i < dimindex α / 8) : byte_align (word_add a (n2w i)) = a := by
  rw [aligned_iff hd] at ha
  apply BitVec.eq_of_toNat_eq
  rw [align_nat hd, word_add, BitVec.toNat_add, n2w, BitVec.toNat_ofNat]
  have ha' := a.isLt
  generalize a.toNat = z at *
  rcases hd with h | h <;> rw [h] at ha hi ha' ⊢ <;> omega

theorem read_bytes {m : word α → word_loc α} {dm : set (word α)} {be : Prop}
    (hd : good_dimindex α)
    (read : ∀ (i : Nat) (zs : List word8) (t : word α), i < LENGTH zs →
      i < dimindex α / 8 →
      get_byte (n2w i) (bytes_to_word (dimindex α / 8) (n2w 0) zs t be) be = EL i zs)
    (offset : ∀ a b w : word α, a = word_add (byte_align a) b → get_byte a w be = get_byte b w be)
    (a : word α) (ha : byte_aligned a) (bs : List word8) (ws : List (word α))
    (hw : LENGTH bs < LENGTH ws * (dimindex α / 8))
    (h : within (word_list a (MAP Word (write_bytes bs ws be))) (fun2set (m, dm)))
    (i : Nat) (hi : i < LENGTH bs) :
    mem_load_byte_aux m dm be (word_add a (n2w i)) = some (EL i bs) := by
  induction ws generalizing i a bs with
  | nil => simp [LENGTH] at hw
  | cons w ws ih =>
    simp only [write_bytes, MAP, List.map_cons] at h
    obtain ⟨hm, hin, ht⟩ := read_cons h
    by_cases hk : i < dimindex α / 8
    · have he := align_offset hd a ha i hk
      have hg := offset (word_add a (n2w i)) (n2w i)
        (bytes_to_word (dimindex α / 8) (n2w 0) bs w be) (by rw [he])
      simp only [mem_load_byte_aux, he, hm, if_pos hin, hg, read i bs w hi hk]
    · let k := dimindex α / 8
      have hki : k ≤ i := Nat.le_of_not_gt hk
      have hlen : LENGTH (DROP k bs) = LENGTH bs - k := List.length_drop
      have hsize : LENGTH (DROP k bs) < LENGTH ws * (dimindex α / 8) := by
        simp only [LENGTH, List.length_cons, Nat.succ_mul] at hw
        unfold LENGTH at hi hlen ⊢
        unfold k at *
        omega
      have hadd : word_add a (n2w i) =
          word_add (word_add a bytes_in_word) (n2w (i - k)) := by
        change a + BitVec.ofNat _ i = a + BitVec.ofNat _ k + BitVec.ofNat _ (i - k)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hki]
      rw [hadd, ← el_drop bs k i hi hki]
      exact ih _ (aligned_next hd _ ha) _ hsize ht _ (by omega)

theorem header_bits (hd : good_dimindex α) (fl : Prop) (n s : Nat) (hs : 5 ≤ s) :
    let x : word α := n2w (n * 2 ^ s + if fl then 7 else 23)
    ¬word_bit 3 x ∧ word_bit 4 x = ¬fl := by
  have hdim : 5 ≤ dimindex α := by unfold good_dimindex at hd; omega
  have hm : (n * 2 ^ s + if fl then 7 else 23) % 2 ^ 5 = if fl then 7 else 23 := by
    have he : 2 ^ s = 2 ^ 5 * (2 : Nat) ^ (s - 5) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hs]
    rw [he, Nat.add_comm, Nat.mul_left_comm, Nat.add_mul_mod_self_left]
    split <;> decide
  have bit (i : Nat) (hi : i < 5) :
      word_bit i (n2w (n * 2 ^ s + if fl then 7 else 23) : word α) =
        ((if fl then 7 else 23 : Nat).testBit i = true) := by
    have he := congrArg (fun j : Nat => j.testBit i) hm
    simp only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at he
    have hlt : i < dimindex α := by omega
    simp only [word_bit, fcp_index, n2w, if_pos hlt, BitVec.getLsbD_ofNat, decide_eq_true hlt,
      Bool.true_and, he, show i ≤ dimindex α - 1 by omega, true_and]
  dsimp only
  rw [bit 3 (by decide), bit 4 (by decide)]
  by_cases hf : fl <;> simp [hf] <;> decide

theorem load_is_word {m : word α → word_loc α} {dm : set (word α)} {be : Prop}
    {a : word α} {b : word8} (h : mem_load_byte_aux m dm be a = some b) :
    m (byte_align a) = Word (wordSem.theWord (m (byte_align a))) := by
  cases he : m (byte_align a) with
  | Word w => rfl
  | Loc _ _ => simp [mem_load_byte_aux, he] at h

theorem byte_element {m : word α → word_loc α} {dm : set (word α)} {be fl : Prop}
    {a : word α} {c : data_to_word.config} {bs : List word8} {ws : List (word α)}
    (h : within (word_el a (Bytes be fl bs ws) c) (fun2set (m, dm))) :
    m a = Word (n2w (data_to_word.make_byte_header c fl (LENGTH bs))) ∧ dm a ∧
    within (word_list (word_add a bytes_in_word) (MAP Word (write_bytes bs ws be))) (fun2set (m, dm)) ∧
    LENGTH bs + 2 ^ backend_common.word_shift (dimindex α) <
      2 ^ (data_to_word.recordtype.config.seldef.len_size c + backend_common.word_shift (dimindex α)) := by
  simp only [Bytes, word_el, word_payload] at h
  obtain ⟨hl, _, _, _, _, _, _, _, hsize⟩ := parts h
  obtain ⟨hm, hd, ht⟩ := read_cons hl
  exact ⟨hm, hd, ht, hsize⟩

theorem offset_order (x y z t : word α) :
    word_add (word_add (word_add x y) z) t =
    word_add (word_add (word_add x z) t) y := by
  simp only [word_add, BitVec.add_assoc]
  rw [BitVec.add_comm y, BitVec.add_assoc]

end Aux.M18PartK
