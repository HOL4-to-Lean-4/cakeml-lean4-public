import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackAlloc
import CakeML.Prelude.M16Library
import CakeML.Aux.PartA.Spt
import CakeML.Aux.M12PartC.Tree

noncomputable section
open Classical HOL
namespace Aux.M20PartD
open stackSem (bit_length)

theorem shift_zero {α : Type} (w : word α) (n : Nat) :
    word_lsr w n = n2w 0 ↔ w.toNat < 2 ^ n := by
  rw [BitVec.toNat_eq]
  simp [word_lsr, n2w, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]

theorem length_le {α : Type} (w : word α) (n : Nat) :
    bit_length w ≤ n ↔ w.toNat < 2 ^ n := by
  unfold bit_length
  split
  next h => simp [h, Nat.two_pow_pos]
  next h =>
    have hn : w.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
    exact Nat.log2_lt hn

theorem msb_bound {α : Type} (w : word α) :
    word_msb w ↔ 2 ^ (dimindex α - 1) ≤ w.toNat := by
  have hd := dimindex_ne_zero α
  rw [word_msb, fcp_index, if_pos (by omega), ← BitVec.msb_eq_getLsbD_last,
    BitVec.msb_eq_decide, decide_eq_true_eq]

theorem byte_pow {α : Type} (h : misc.good_dimindex α) :
    w2n (bytes_in_word : word α) = 2 ^ backend_common.word_shift (dimindex α) := by
  unfold w2n bytes_in_word n2w
  rw [BitVec.toNat_ofNat]
  rcases h with h | h <;> rw [h] <;> decide

theorem lower_mod (x d n : Nat) (hx : x < 2 ^ d) :
    x % 2 ^ (n + 1) % 2 ^ d =
      x * 2 ^ (d - n - 1) % 2 ^ d / 2 ^ (d - n - 1) := by
  by_cases hn : n + 1 ≤ d
  · have pow : 2 ^ d = 2 ^ (n + 1) * 2 ^ (d - n - 1) := by
      rw [← Nat.pow_add, show n + 1 + (d - n - 1) = d by omega]
    have hl : x % 2 ^ (n + 1) < 2 ^ d :=
      Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
    rw [Nat.mod_eq_of_lt hl, pow, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · have lt := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (show d ≤ n + 1 by omega))
    simp [show d - n - 1 = 0 by omega, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt hx]

open stackSem (map_bitmap filter_bitmap)
open stack_alloc (prog_comp comp next_lab)
open stackLang (prog)

theorem map_extra {α : Type} (bs : List Bool) (t q xs rs : List α)
    (hf : filter_bitmap bs t = some (xs, rs)) (hq : q.length = xs.length) :
    ∃ ys, ∀ extra, map_bitmap bs (q ++ extra) t = some (ys, extra, rs) := by
  induction bs generalizing t q xs with
  | nil =>
    simp [filter_bitmap] at hf
    obtain ⟨rfl, rfl⟩ := hf
    have hnil : q = [] := List.length_eq_zero_iff.mp hq
    subst q
    exact ⟨[], fun _ => rfl⟩
  | cons b bs ih =>
    cases t with
    | nil => cases b <;> simp [filter_bitmap] at hf
    | cons a t =>
      cases b with
      | false =>
        obtain ⟨ys, hy⟩ := ih t q xs hf hq
        exact ⟨a :: ys, fun extra => by simp [map_bitmap, hy]⟩
      | true =>
        simp only [filter_bitmap, Option.map_eq_some_iff] at hf
        obtain ⟨⟨zs, r⟩, hz, he⟩ := hf
        cases he
        cases q with
        | nil => simp at hq
        | cons d q =>
          obtain ⟨ys, hy⟩ := ih t q zs hz (by simpa using hq)
          exact ⟨d :: ys, fun extra => by simp [map_bitmap, hy]⟩

theorem prog_lookup {α : Type} (l : List (Nat × prog × α)) (d : Nat) :
    ALOOKUP (MAP prog_comp l) d =
      (ALOOKUP l d).map (fun x => ((comp d (next_lab x.1 2) x.1).1, x.2)) := by
  induction l with
  | nil => rfl
  | cons hd t ih =>
    obtain ⟨k, p, md⟩ := hd
    by_cases h : k = d
    · subst k
      simp [MAP, prog_comp, ALOOKUP]
    · simpa [MAP, prog_comp, ALOOKUP, h] using ih



open word_gcFunctions (word_gc_move_loop word_gc_move_list decode_length)
open wordSem (word_loc theWord isWord)

theorem loop_zero {α : Type} (conf : data_to_word.config) (pb i pa old : word α)
    (m : word α → word_loc α) (dm : word α → Prop) (c : Prop) :
    word_gc_move_loop 0 conf (pb,i,pa,old,m,dm,c) =
      if pb = pa then (i,pa,m,c) else (i,pa,m,False) := by
  rfl

theorem loop_succ {α : Type} (k : Nat) (conf : data_to_word.config) (pb i pa old : word α)
    (m : word α → word_loc α) (dm : word α → Prop) (c : Prop) :
    word_gc_move_loop (k+1) conf (pb,i,pa,old,m,dm,c) =
      if pb = pa then (i,pa,m,c) else
        let w := m pb
        let ok := c ∧ dm pb ∧ isWord w
        let len := decode_length conf (theWord w)
        if word_bit 2 (theWord w) then
          word_gc_move_loop k conf (pb + (len + 1) * bytes_in_word,i,pa,old,m,dm,ok)
        else
          let (pb2,i1,pa1,m1,c1) := word_gc_move_list conf (pb + bytes_in_word,len,i,pa,old,m,dm)
          let (i2,pa2,m2,c2) := word_gc_move_loop k conf (pb2,i1,pa1,old,m1,dm,ok ∧ c1)
          (i2,pa2,m2,c2) := by
  rfl

theorem loop_ok {α : Type} (k : Nat) (conf : data_to_word.config) (pb i pa old : word α)
    (m : word α → word_loc α) (dm : word α → Prop) (c : Prop) :
    (word_gc_move_loop k conf (pb,i,pa,old,m,dm,c)).2.2.2 → c := by
  induction k generalizing pb i pa m c with
  | zero => rw [loop_zero]; split <;> simp
  | succ k ih =>
    rw [loop_succ]
    split
    · exact id
    · dsimp only
      split
      · intro h
        exact (ih _ _ _ _ _ h).1
      · cases word_gc_move_list conf (pb + bytes_in_word, decode_length conf (theWord (m pb)), i, pa, old, m, dm) with
        | mk pb2 p =>
          obtain ⟨i1,pa1,m1,c1⟩ := p
          have h := ih pb2 i1 pa1 m1 ((c ∧ dm pb ∧ isWord (m pb)) ∧ c1)
          dsimp only
          generalize word_gc_move_loop k conf _ = v at h ⊢
          obtain ⟨_, _, _, _⟩ := v
          exact fun ok => (h ok).1.1

end Aux.M20PartD
