import CakeML.Compiler.Backend.Proofs.DataToWordGcProofDefs
import CakeML.Aux.M12PartC.Tree
import CakeML.Aux.M17PartS.Basic

namespace Aux.M19PartM
open HOL sptree data_to_word_gcProof data_to_word_memoryProof
open data_to_word (adjust_var)
open wordSem (word_loc Loc)
open dataSem (v)
open Classical

theorem adjust_lookup {α : Type} (s : spt α) (k : Nat) :
    lookup k (adjust_set s) = some () ↔
      ∃ n y, lookup n s = some y ∧ adjust_var n = k := by
  have eq : lookup k (adjust_set s) = some () ↔ domain (adjust_set s) k := by
    rw [Aux.domain_iff]
    exact ⟨fun h => ⟨(), h⟩, fun ⟨(), h⟩ => h⟩
  rw [eq, adjust_set, M12PartC.domain_fromAList]
  simp [MAP, List.mem_map, Function.comp_def, M12PartC.mem_toAList]

theorem join_lookup {α β : Type} [Nonempty α] (s : spt α) (t : spt β) (y : α) (w : β) :
    MEM (y,w) (join_env s (toAList (inter t (adjust_set s)))) ↔
      ∃ n, lookup n s = some y ∧ lookup (adjust_var n) t = some w := by
  rw [join_env, Aux.FILTER_eq, MEM, MAP, List.mem_map]
  constructor
  · rintro ⟨⟨k,u⟩, h, he⟩
    have ht := (M12PartC.mem_toAList _ _ _).mp (List.mem_filter.mp h).1
    rw [Aux.lookup_inter] at ht
    cases hk : lookup k (adjust_set s) with
    | none => rw [hk] at ht; contradiction
    | some a =>
      rw [hk] at ht
      obtain ⟨n,z,hz,rfl⟩ := (adjust_lookup s k).mp hk
      have hd : (adjust_var n - 2) / 2 = n := by unfold adjust_var; omega
      simp only [hd, hz] at he
      cases he
      exact ⟨n, hz, ht⟩
  · rintro ⟨n,hn,ht⟩
    refine ⟨(adjust_var n,w), List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [M12PartC.mem_toAList, Aux.lookup_inter,
        (adjust_lookup s _).mpr ⟨n,y,hn,rfl⟩]
      exact ht
    · simp only [decide_eq_true_eq, Aux.EVEN_iff, adjust_var]
      omega
    · have hd : (adjust_var n - 2) / 2 = n := by unfold adjust_var; omega
      simp only [hd, hn]
      rfl

theorem cut_lookup {α : Type} {r : spt Unit} {s x : spt α} {k : Nat} {y : α}
    (hc : dataSem.cut_env r s = some x) (hy : lookup k x = some y) :
    lookup k s = some y := by
  unfold dataSem.cut_env at hc
  split at hc <;> cases hc
  rw [M17PartS.lookup_mk_wf, Aux.lookup_inter] at hy
  split at hy <;> first | exact hy | contradiction

theorem loc_of_rel {α : Type} (c : data_to_word.config) (l₁ l₂ : Nat)
    (xs : List (gc_shared.heap_address (word_loc α))) (ys : List (word_loc α))
    (hr : LIST_REL (fun u w => word_addr c u = w) xs ys)
    (hm : Loc l₁ l₂ ∈ ys) : l₂ = 0 := by
  induction ys generalizing xs with
  | nil => contradiction
  | cons y ys ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨he,ht⟩ := hr
      rcases List.mem_cons.mp hm with rfl | h
      · cases x with
        | Pointer => contradiction
        | Data u => cases u <;> simp [word_addr] at he <;> exact he.2.symm
      · exact ih xs ht h

theorem mask_bits {α : Type} (x : word α) (b : Bool) (hd : 6 ≤ dimindex α) :
    (word_and (n2w 60) x = n2w (if b then 56 else 24)) =
      (¬word_bit 2 x ∧ word_bit 3 x ∧ word_bit 4 x ∧ x.getLsbD 5 = b) := by
  have bit (i : Nat) (hi : i < 6) : word_bit i x = (x.getLsbD i = true) := by
    simp [word_bit, fcp_index, show i ≤ dimindex α - 1 by omega, show i < dimindex α by omega]
  rw [bit 2 (by decide), bit 3 (by decide), bit 4 (by decide)]
  have eq (i : Nat) (hi : i < dimindex α) :
      (word_and (n2w 60) x).getLsbD i = (n2w (α := α) (if b then 56 else 24)).getLsbD i ↔
      ((60 : Nat).testBit i && x.getLsbD i) = (if b then 56 else 24 : Nat).testBit i := by
    simp only [word_and, n2w, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  apply propext
  constructor
  · intro h
    have f (i : Nat) (hi : i < 6) := (eq i (by omega)).mp (congrArg (·.getLsbD i) h)
    have h2 := f 2 (by decide)
    have h3 := f 3 (by decide)
    have h4 := f 4 (by decide)
    have h5 := f 5 (by decide)
    cases b <;> exact ⟨by rw [show x.getLsbD 2 = false from h2]; decide, h3, h4, h5⟩
  · rintro ⟨h2, h3, h4, h5⟩
    have h2' : x.getLsbD 2 = false := Bool.eq_false_iff.mpr h2
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    apply (eq i hi).mpr
    by_cases h : 6 ≤ i
    · have ht : 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 2 > 0) h
      rw [Nat.testBit_lt_two_pow (by omega : 60 < 2 ^ i),
        Nat.testBit_lt_two_pow (by split <;> omega : (if b then 56 else 24 : Nat) < 2 ^ i)]
      rfl
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b <;> first | rfl | exact h2' | exact h3 | exact h4 | exact h5

end Aux.M19PartM
