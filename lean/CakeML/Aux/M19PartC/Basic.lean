import CakeML.Aux.PartA.Basic
import CakeML.Aux.PartA.Spt
import CakeML.Aux.M12PartC.Tree
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Semantics.Proofs.SemanticPrimitivesProps

noncomputable section
open Classical HOL
namespace Aux.M19PartC

theorem d64 : dimindex (Fin 64) = 64 := Aux.dimindex_fin _ (by decide)
theorem d8 : dimindex (Fin 8) = 8 := Aux.dimindex_fin _ (by decide)
theorem d1 : dimindex (Fin 1) = 1 := Aux.dimindex_fin _ (by decide)

theorem num_nat (n : Nat) : Num (n : Int) = n := by
  have h := Classical.epsilon_spec (p := fun k : Nat => if 0 ≤ (n : Int) then (n : Int) = k else (n : Int) = -↑k)
    (show ∃ k : Nat, if 0 ≤ (n : Int) then (n : Int) = k else (n : Int) = -↑k from ⟨n, by simp⟩)
  unfold Num
  rw [if_pos (Int.ofNat_nonneg n)] at h
  exact Int.ofNat_inj.mp h.symm

theorem bitsCast {α β : Type} (w : word α) (i : Nat) :
    (w2w w : word β).getLsbD i = (decide (i < dimindex β) && w.getLsbD i) := by
  simp only [w2w, n2w, w2n, BitVec.ofNat_toNat, BitVec.getLsbD_setWidth]

theorem asrSat {m : Nat} (w : BitVec m) (n k : Nat) (h : m ≤ k + 1) (hk : k ≤ n) :
    w.sshiftRight k = w.sshiftRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  congr 1
  split <;> split <;> congr 1 <;> omega

theorem rorMod {m : Nat} (w : BitVec m) (n : Nat) :
    w.rotateRight (n % m) = w.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, Nat.mod_mod]

theorem satL {m : Nat} (w : BitVec m) {n : Nat} (h : m ≤ n) : w <<< n = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_shiftLeft, show i < n by omega]

theorem satR {m : Nat} (w : BitVec m) {n : Nat} (h : m ≤ n) : w >>> n = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
  · rfl
  · exact Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) h)

theorem mask {α : Type} (w : word α) (k : Nat) (h : k ≤ dimindex α) :
    word_and (n2w (2^k-1)) w = n2w (w2n w % 2^k) := by
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) h
  have ht := Nat.two_pow_pos k
  apply BitVec.eq_of_toNat_eq
  simp only [word_and, n2w, w2n, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2^k-1 < 2^dimindex α by omega), Nat.and_comm (2^k-1),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ ht) hp)]

theorem sum32 {α : Type} (h : dimindex α = 32) : dimindex (α ⊕ α) = 64 := by
  unfold dimindex at h ⊢
  split at h
  · rename_i hf
    obtain ⟨l, hl, he⟩ := Aux.FINITE_list hf
    rw [Aux.CARD_eq _ l hl he] at h
    let r : List (α ⊕ α) := l.map Sum.inl ++ l.map Sum.inr
    have hr : ∀ x, (UNIV : set (α ⊕ α)) x ↔ x ∈ r := by
      rintro (x|x) <;> simp [r, ← he, UNIV]
    have hn : r.Nodup := by
      simp only [r, List.nodup_append]
      exact ⟨hl.map Sum.inl (fun _ _ hn e => hn (Sum.inl.inj e)),
        hl.map Sum.inr (fun _ _ hn e => hn (Sum.inr.inj e)), by
          intro a ha b hb
          simp only [List.mem_map] at ha hb
          obtain ⟨x, _, rfl⟩ := ha
          obtain ⟨y, _, rfl⟩ := hb
          simp⟩
    rw [if_pos (Aux.FINITE_of_list r _ hr), Aux.CARD_eq _ r hn hr]
    simp only [r, List.length_append, List.length_map]
    omega
  · contradiction

theorem castSame {α β : Type} (h : dimindex β = dimindex α) (w : word α) (i : Nat) :
    (w2w w : word β).getLsbD i = w.getLsbD i := by
  rw [bitsCast, h]
  by_cases e : i < dimindex α
  · simp [e]
  · rw [BitVec.getLsbD_of_ge w i (by omega)]; simp

theorem bitsExt {α β : Type} (w : word α) (u l i : Nat) :
    (word_extract u l w : word β).getLsbD i =
      (decide (i < dimindex β) && decide (i < dimindex α) && decide (i < u+1-l) &&
        w.getLsbD (i+l)) := by
  simp only [word_extract, word_bits, bitsCast, n2w, w2n, BitVec.getLsbD_ofNat, BITS,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Bool.and_assoc]
  rfl

theorem realTri (x y : real) : x < y ∨ x = y ∨ y < x := by
  by_cases a : x < y
  · exact .inl a
  by_cases b : y < x
  · exact .inr (.inr b)
  right; left
  cases x; cases y
  congr 1
  funext q
  apply propext
  exact ⟨fun h => Classical.byContradiction fun hn => b ⟨q, hn, h⟩,
    fun h => Classical.byContradiction fun hn => a ⟨q, hn, h⟩⟩

theorem realAsymm {x y : real} (h : x < y) : ¬y < x := by
  obtain ⟨q, hx, hy⟩ := h
  rintro ⟨p, hp, hq⟩
  by_cases e : p < q
  · exact hp (y.isCut.2.2.1 p q hy e)
  by_cases f : q < p
  · exact hx (x.isCut.2.2.1 q p hq f)
  have : p = q := by grind
  exact hp (this.symm ▸ hy)

theorem realIrrefl (x : real) : ¬x < x := fun h => realAsymm h h

end Aux.M19PartC
