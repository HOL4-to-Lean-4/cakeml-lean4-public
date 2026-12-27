import CakeML.Aux.M17PartD.Walk
noncomputable section
open Classical HOL
namespace Aux.M17PartD
open labSem (state)
open asmSem (asm_state)
open wordSem (word_loc Word)
open misc (good_dimindex)
variable {α β γ : Type}

theorem log1 : LOG2 1 = 0 := LOG2_eq _ _ (by decide) (by decide)
theorem log4 : LOG2 4 = 2 := LOG2_eq _ _ (by decide) (by decide)
theorem log8 : LOG2 8 = 3 := LOG2_eq _ _ (by decide) (by decide)

theorem aligned_iff (a : word α) (k : Nat) : aligned k a ↔ a.toNat % 2^k = 0 := by
  have eq := w2n_align k a
  unfold w2n at eq
  constructor
  · intro h
    unfold aligned at h
    rw [h] at eq
    have := Nat.mod_le a.toNat (2^k)
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    omega

theorem aligned_full (hd : good_dimindex α) (a : word α) :
    aligned (LOG2 (dimindex α / 8)) a ↔ a.toNat % (dimindex α / 8) = 0 := by
  rw [aligned_iff]
  have h : 2 ^ LOG2 (dimindex α / 8) = dimindex α / 8 := by
    rcases hd with hd|hd <;> rw [hd]
    · exact congrArg (2 ^ ·) log4
    · exact congrArg (2 ^ ·) log8
  rw [h]

theorem base_val (hd : good_dimindex α) (a : word α) :
    (byte_align a).toNat = a.toNat - a.toNat % (dimindex α / 8) := by
  have e := w2n_align (LOG2 (dimindex α / 8)) a
  have h : 2 ^ LOG2 (dimindex α / 8) = dimindex α / 8 := by
    rcases hd with hd|hd <;> rw [hd]
    · exact congrArg (2 ^ ·) log4
    · exact congrArg (2 ^ ·) log8
  rw [h] at e
  exact e

theorem plus_val (a : word α) (j : Nat) :
    (a + n2w j).toNat = (a.toNat + j) % 2 ^ dimindex α := by
  rw [BitVec.toNat_add, n2w, BitVec.toNat_ofNat, Nat.add_mod_mod]

def Block (a : word α) (n : Nat) : Prop :=
  aligned (LOG2 n) a ∧ ∀ j, j < n → byte_align (a + n2w j) = byte_align a

theorem full_base (hd : good_dimindex α) {a : word α}
    (ha : a.toNat % (dimindex α / 8) = 0) : byte_align a = a :=
  (aligned_full hd a).mpr ha

theorem full_offset (hd : good_dimindex α) {a : word α}
    (ha : a.toNat % (dimindex α / 8) = 0) {j : Nat} (hj : j < dimindex α / 8) :
    (a + n2w j).toNat = a.toNat + j ∧ (a.toNat + j) % (dimindex α / 8) = j := by
  rw [plus_val]
  have lt := a.isLt
  rcases hd with hd|hd <;> simp only [hd] at ha hj lt ⊢ <;> omega

theorem block_full (hd : good_dimindex α) {a : word α}
    (ha : a.toNat % (dimindex α / 8) = 0) : Block a (dimindex α / 8) := by
  refine ⟨(aligned_full hd a).mpr ha, fun j hj => ?_⟩
  obtain ⟨e,r⟩ := full_offset hd ha hj
  apply BitVec.eq_of_toNat_eq
  rw [full_base hd ha, base_val hd, e, r, Nat.add_sub_cancel]

theorem covers (hd : good_dimindex α) {a x : word α}
    (ha : a.toNat % (dimindex α / 8) = 0) (hx : byte_align x = byte_align a) :
    ∃ j, j < dimindex α / 8 ∧ x = a + n2w j := by
  rw [full_base hd ha] at hx
  have e := base_val hd x
  rw [hx] at e
  have lt : 0 < dimindex α / 8 := by rcases hd with h|h <;> omega
  have hj := Nat.mod_lt x.toNat lt
  refine ⟨_, hj, BitVec.eq_of_toNat_eq ?_⟩
  rw [(full_offset hd ha hj).1, e, Nat.sub_add_cancel (Nat.mod_le _ _)]

theorem full_byte (hd : good_dimindex α) {a : word α}
    (ha : a.toNat % (dimindex α / 8) = 0) (w : word α) (be : Prop) {j : Nat}
    (hj : j < dimindex α / 8) :
    get_byte (a + n2w j) w be = lane be (dimindex α / 8) j w := by
  obtain ⟨e,r⟩ := full_offset hd ha hj
  unfold get_byte byte_index lane slot w2n
  simp only [e,r]
  split <;> rfl

theorem block_four (hd : good_dimindex α) {a : word α} (ha : aligned 2 a) : Block a 4 := by
  refine ⟨by rw [log4]; exact ha, fun j hj => ?_⟩
  rw [aligned_iff] at ha
  apply BitVec.eq_of_toNat_eq
  rw [base_val hd, base_val hd, plus_val]
  have lt := a.isLt
  rcases hd with hd|hd <;> simp only [hd] at lt ⊢ <;> omega

theorem block_one (a : word α) : Block a 1 := by
  refine ⟨by rw [aligned_iff, log1, Nat.pow_zero, Nat.mod_one], ?_⟩
  intro j hj
  simp [show j = 0 by omega, n2w]

theorem add_inj (hd : good_dimindex α) (a : word α) {i j : Nat} (hi : i < 4) (hj : j < 4) :
    a + n2w i = a + n2w j ↔ i = j := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    rw [plus_val, plus_val] at e
    have lt := a.isLt
    rcases hd with hd|hd <;> simp only [hd] at lt e <;> omega
  · rintro rfl; rfl

theorem lane_cast (w : word α) (be : Prop) {j : Nat} (hj : j < 4) :
    lane be 4 j (w2w w : word32) = lane be 4 j w := by
  have ht := slot_lt be hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [dimindex_8] at hi
  simp only [lane, cast_width, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    dimindex_32, show 8 * slot be 4 j + i < 32 by omega, decide_true, Bool.true_and]

theorem lane_extend (w : word32) (hd : good_dimindex α) (be : Prop) {j : Nat} (hj : j < 4) :
    lane be 4 j (w2w w : word α) = lane be 4 j w := by
  have ht := slot_lt be hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [dimindex_8] at hi
  have h : 8 * slot be 4 j + i < dimindex α := by rcases hd with h|h <;> omega
  simp only [lane, cast_width, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    h, decide_true, Bool.true_and]

theorem top_cast (w : word β) (k : Nat) (h : dimindex β ≤ 8*k) :
    (w2w w : word α) >>> (8*k) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [cast_width, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge w (8*k+i) (by omega)]

theorem lane_one (w : word α) (be : Prop) : lane be 1 0 w = w2w w := by
  simp [lane,slot]

theorem narrow_byte (b : word8) (hd : good_dimindex α) : (w2w (w2w b : word α) : word8) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have lt : i < dimindex α := by rw [dimindex_8] at hi; rcases hd with h|h <;> omega
  simp [cast_width, hi, lt]

theorem byte_at32 (w : word32) (be : Prop) {j : Nat} (hj : j < 4) :
    get_byte (n2w j) w be = lane be 4 j w := by
  have e : (n2w j : word32).toNat = j := by
    rw [n2w, BitVec.toNat_ofNat, dimindex_32, Nat.mod_eq_of_lt (by omega)]
  simp only [get_byte, byte_index, w2n, e, dimindex_32, show 32 / 8 = 4 by rfl,
    Nat.mod_eq_of_lt hj, lane, slot]
  split <;> rfl

theorem get_put (hd : good_dimindex α) (x y : word α) (b : word8) (w : word α) (be : Prop)
    (eq : byte_align x = byte_align y) :
    get_byte x (set_byte y b w be) be = if x = y then b else get_byte x w be := by
  split
  next e => subst y; exact misc.good_dimindex_get_byte_set_byte _ _ _ _ hd
  next e => exact misc.get_byte_set_byte_diff _ _ _ _ _ ⟨hd, e, eq⟩

def put4 (a v : word α) (be : Prop) (b : Nat → word8) :=
  set_byte (a+n2w 3) (b 3) (set_byte (a+n2w 2) (b 2)
    (set_byte (a+n2w 1) (b 1) (set_byte (a+n2w 0) (b 0) v be) be) be) be

theorem put4_spec (hd : good_dimindex α) {a : word α} (ha : Block a 4)
    (v : word α) (be : Prop) (b : Nat → word8) (x : word α) (hx : byte_align x = byte_align a) :
    get_byte x (put4 a v be b) be =
      if x = a+n2w 3 then b 3 else if x = a+n2w 2 then b 2 else
      if x = a+n2w 1 then b 1 else if x = a+n2w 0 then b 0 else get_byte x v be := by
  unfold put4
  have aux (j) (hj : j < 4) := hx.trans (ha.2 j hj).symm
  rw [get_put hd _ _ _ _ _ (aux 3 (by decide)), get_put hd _ _ _ _ _ (aux 2 (by decide)),
    get_put hd _ _ _ _ _ (aux 1 (by decide)), get_put hd _ _ _ _ _ (aux 0 (by decide))]

theorem put4_in (hd : good_dimindex α) {a : word α} (ha : Block a 4)
    (v : word α) (be : Prop) (b : Nat → word8) {j : Nat} (hj : j < 4) :
    get_byte (a+n2w j) (put4 a v be b) be = b j := by
  rw [put4_spec hd ha _ _ _ _ (ha.2 _ hj)]
  simp only [add_inj hd a hj (j := 3) (by decide), add_inj hd a hj (j := 2) (by decide),
    add_inj hd a hj (j := 1) (by decide), add_inj hd a hj (j := 0) (by decide)]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> simp

theorem four_read (be : Prop) (b : Nat → word8) {j : Nat} (hj : j < 4) :
    lane be 4 j (word_of_bytes be (n2w 0 : word32) [b 0,b 1,b 2,b 3]) = b j := by
  have hd : good_dimindex (Fin 32) := Or.inl dimindex_32
  have h : Block (n2w 0 : word32) 4 := block_four hd (by simp [aligned_iff,n2w])
  have alg (i : Nat) (hi : i < 4) : byte_align (n2w i : word32) = byte_align (n2w 0) := by
    simpa [n2w] using h.2 i hi
  have inj (i : Nat) (hi : i < 4) : ((n2w j : word32) = n2w i) ↔ j = i := by
    simpa [n2w] using add_inj hd (n2w 0) hj hi
  have aux (i : Nat) (hi : i < 4) := (alg j hj).trans (alg i hi).symm
  have next (k : Nat) : (n2w k : word32) + 1 = n2w (k+1) := (BitVec.ofNat_add k 1).symm
  rw [← byte_at32 _ _ hj]
  simp only [word_of_bytes, next]
  rw [get_put hd _ _ _ _ _ (aux 0 (by decide)), get_put hd _ _ _ _ _ (aux 1 (by decide)),
    get_put hd _ _ _ _ _ (aux 2 (by decide)), get_put hd _ _ _ _ _ (aux 3 (by decide))]
  simp only [inj 0 (by decide), inj 1 (by decide), inj 2 (by decide), inj 3 (by decide)]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> simp

end Aux.M17PartD
