import CakeML.Compiler.Backend.Semantics.LabSem
import CakeML.Aux.PartA.Basic

namespace Aux.M20PartB
open HOL wordSem
open Classical

variable {α : Type}

theorem align_val (x : word α) (p : Nat) :
    w2n (align p x) = w2n x - w2n x % 2^p := by
  have h : dimindex α - 1 + 1 = dimindex α := Nat.sub_add_cancel (dimindex_pos α)
  have hx : w2n x < 2 ^ dimindex α := x.isLt
  unfold align word_slice SLICE MOD_2EXP
  rw [h, Nat.mod_eq_of_lt hx]
  exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) hx))

theorem aligned_byte (x : word α) : byte_aligned (byte_align x) := by
  unfold byte_aligned aligned byte_align
  apply BitVec.eq_of_toNat_eq
  change w2n _ = w2n _
  rw [align_val, align_val, Nat.sub_mod_eq_zero_of_mod_eq, Nat.sub_zero]
  rw [Nat.mod_mod]

theorem domain (d : HOL.set (word α)) (x : word α) :
    INTER d byte_aligned (byte_align x) = d (byte_align x) := by
  simp only [INTER, aligned_byte, and_true]

theorem word_domain (h : misc.good_dimindex α) (d : HOL.set (word α)) (x : word α) :
    (w2n x % (dimindex α / 8) = 0 ∧ IN x (INTER d byte_aligned)) =
      (w2n x % (dimindex α / 8) = 0 ∧ IN x d) := by
  apply propext
  refine ⟨fun ⟨hx, hd, _⟩ => ⟨hx, hd⟩, fun ⟨hx, hd⟩ => ⟨hx, hd, ?_⟩⟩
  have hp : 2 ^ LOG2 (dimindex α / 8) = dimindex α / 8 := by
    rcases h with ht | ht
    · rw [ht, LOG2_eq (32 / 8) 2 (by decide) (by decide)]
    · rw [ht, LOG2_eq (64 / 8) 3 (by decide) (by decide)]
  unfold byte_aligned aligned
  apply BitVec.eq_of_toNat_eq
  exact (align_val x _).trans (by rw [hp, hx, Nat.sub_zero])

variable (m : word α → word_loc α) (d : HOL.set (word α)) (be : Prop)

theorem load32 (x : word α) :
    mem_load_32 m (INTER d byte_aligned) be x = mem_load_32 m d be x := by
  simp only [mem_load_32, domain]

theorem store32 (x : word α) (b : word32) :
    mem_store_32 m (INTER d byte_aligned) be x b = mem_store_32 m d be x b := by
  simp only [mem_store_32, domain]

theorem load8 :
    mem_load_byte_aux m (INTER d byte_aligned) be = mem_load_byte_aux m d be := by
  funext x
  simp only [mem_load_byte_aux, domain]

theorem store8 (x : word α) (b : word8) :
    mem_store_byte_aux m (INTER d byte_aligned) be x b = mem_store_byte_aux m d be x b := by
  simp only [mem_store_byte_aux, domain]

theorem write (bs : List word8) (x : word α) :
    write_bytearray x bs m (INTER d byte_aligned) be = write_bytearray x bs m d be := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => rw [write_bytearray, write_bytearray, ih, store8]

end Aux.M20PartB
