import CakeML.Aux.M17PartD.Updates
noncomputable section
open Classical HOL
namespace Aux.M17PartD
open labSem (state)
open asmSem (asm_state)
open wordSem (word_loc Word)
open misc (good_dimindex)
variable {α β γ : Type}

theorem cast_width (w : word α) : (w2w w : word β) = w.setWidth (dimindex β) := by
  apply BitVec.eq_of_toNat_eq
  simp [w2w, n2w, w2n]

theorem split_word (w : word α) :
    word_or (word_lsl (w >>> 8) 8) (w2w (w2w w : word8)) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [word_or, word_lsl, cast_width, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, dimindex_8, hi, decide_true]
  by_cases h : i < 8
  · simp [h]
  · simp [h, show 8 + (i - 8) = i by omega]

theorem sh_add (w : word α) (i j : Nat) : (w >>> i) >>> j = w >>> (i+j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  simp only [BitVec.getLsbD_ushiftRight, Nat.add_assoc]

def path (be : Prop) (a : word α) (k : Nat) := if be then a - n2w k else a + n2w k

theorem path_step (be : Prop) (a : word α) (k : Nat) :
    path be (if be then a - 1 else a + 1) k = path be a (k+1) := by
  rw [Nat.add_comm]
  by_cases e : be <;> simp [path, e, BitVec.sub_sub, BitVec.add_assoc, n2w, BitVec.ofNat_add]

theorem read_path (t : asm_state α) (a w : word α) (n : Nat)
    (top : w >>> (8*n) = 0)
    (bytes : ∀ k, k < n → let x := path t.be a k
      t.mem_domain x ∧ t.mem x = w2w (w >>> (8*k))) :
    asmSem.read_mem_word a n t = (w, t) := by
  induction n generalizing a w with
  | zero =>
    simp at top
    rw [asmSem.read_mem_word, top]
    rfl
  | succ n ih =>
    have step := ih (if t.be then a - 1 else a + 1) (w >>> 8)
      (by rw [sh_add, Nat.add_comm, ← Nat.mul_succ]; exact top)
      (by intro k hk; rw [path_step, sh_add, Nat.add_comm 8, ← Nat.mul_succ]
          exact bytes (k+1) (by omega))
    have b : t.mem_domain a ∧ t.mem a = w2w w := by
      simpa [path, n2w] using bytes 0 (by omega)
    have ok : asmSem.assert (a ∈ t.mem_domain) t = t := by
      have eq : (¬a ∈ t.mem_domain ∨ t.failed) = t.failed :=
        propext ⟨fun z => z.elim (fun no => False.elim (no b.1)) id, Or.inr⟩
      unfold asmSem.assert
      rw [eq]
    rw [asmSem.read_mem_word, step]
    simp only [asmSem.read_mem, b.2, split_word, ok]

theorem write_path (t : asm_state α) (a w : word α) (n : Nat)
    (m : word α → word8)
    (bytes : ∀ k, k < n → let x := path t.be a k
      t.mem_domain x ∧ m x = w2w (w >>> (8*k))) :
    ∃ u, asmSem.write_mem_word a n w t = { t with mem := u } ∧
      ∀ x, u x = if ∃ k, k < n ∧ path t.be a k = x then m x else t.mem x := by
  induction n generalizing a w with
  | zero => exact ⟨t.mem, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨u, step, vals⟩ := ih (if t.be then a - 1 else a + 1) (w >>> 8)
      (by intro k hk; rw [path_step, sh_add, Nat.add_comm 8, ← Nat.mul_succ]
          exact bytes (k+1) (by omega))
    have b : t.mem_domain a ∧ m a = w2w w := by
      simpa [path, n2w] using bytes 0 (by omega)
    refine ⟨UPDATE a (w2w w) u, ?_, ?_⟩
    · rw [asmSem.write_mem_word, word_lsr, step]
      have eq : (¬a ∈ t.mem_domain ∨ t.failed) = t.failed :=
        propext ⟨fun z => z.elim (fun no => False.elim (no b.1)) id, Or.inr⟩
      simp only [asmSem.assert, asmSem.upd_mem, eq]
    · intro x
      unfold UPDATE
      split
      next e =>
        subst x
        rw [if_pos ⟨0, Nat.zero_lt_succ n, by simp [path, n2w]⟩, b.2]
      next ne =>
        rw [vals]
        congr 1
        apply propext
        constructor
        · rintro ⟨k,hk,he⟩
          exact ⟨k+1, by omega, (path_step _ _ _).symm.trans he⟩
        · rintro ⟨_|k,hk,he⟩
          · exact False.elim (ne (by simpa [path,n2w] using he))
          · exact ⟨k, by omega, (path_step _ _ _).trans he⟩

def slot (be : Prop) (n j : Nat) := if be then n-1-j else j

def start (be : Prop) (a : word α) (n : Nat) := if be then a + n2w (n-1) else a

theorem slot_lt {j n : Nat} (be : Prop) (h : j < n) : slot be n j < n := by
  unfold slot
  split <;> omega

theorem slot_slot {j n : Nat} (be : Prop) (h : j < n) : slot be n (slot be n j) = j := by
  by_cases e : be <;> simp [slot,e] <;> omega

theorem path_start {j n : Nat} (be : Prop) (a : word α) (h : j < n) :
    path be (start be a n) j = a + n2w (slot be n j) := by
  by_cases e : be
  · simp only [path, start, slot, if_pos e]
    have eq : n2w (n-1) = (n2w (n-1-j) + n2w j : word α) := by
      rw [n2w, n2w, n2w, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
    rw [eq, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  · simp [path, start, slot, e]

def lane (be : Prop) (n j : Nat) (w : word α) : word8 := w2w (w >>> (8 * slot be n j))

theorem read_block (t : asm_state α) (a w : word α) (n : Nat)
    (top : w >>> (8*n) = 0)
    (bytes : ∀ j, j < n → t.mem_domain (a + n2w j) ∧ t.mem (a + n2w j) = lane t.be n j w) :
    asmSem.read_mem_word (start t.be a n) n t = (w, t) := by
  apply read_path _ _ _ _ top
  intro k hk
  rw [path_start _ _ hk]
  simpa only [lane, slot_slot _ hk] using bytes _ (slot_lt t.be hk)

theorem write_block (t : asm_state α) (a w : word α) (n : Nat) (m : word α → word8)
    (bytes : ∀ j, j < n → t.mem_domain (a + n2w j) ∧ m (a + n2w j) = lane t.be n j w)
    (outside : ∀ x, (∀ j, j < n → x ≠ a + n2w j) → m x = t.mem x) :
    asmSem.write_mem_word (start t.be a n) n w t = { t with mem := m } := by
  obtain ⟨u, he, hu⟩ := write_path t (start t.be a n) w n m (by
    intro k hk
    rw [path_start _ _ hk]
    simpa only [lane, slot_slot _ hk] using bytes _ (slot_lt t.be hk))
  have eq : u = m := by
    funext x
    rw [hu]
    split
    · rfl
    next h =>
      symm
      apply outside
      intro j hj hx
      apply h
      exact ⟨_,slot_lt t.be hj, by rw [path_start _ _ (slot_lt _ hj), slot_slot _ hj, hx]⟩
  rw [he, eq]

end Aux.M17PartD
