import CakeML.Aux.M12PartD.Big9

/-! Functional correctness of the `mc_multiword` routines: undoing the normalisation after long division. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

section
variable {α : Type}

theorem b_div2_0 (d : word α) (hd : w2n d ≠ 0) (n m : Nat) (xs ys Bf Qf rest : List (word α)) (l : Nat) (hB : Bf.length = n) (hn : n ≠ 0)
    (hQ : Qf.length = m) (hD : n + m + rest.length + 1 < dimword α) (hl : 2 * n + m + 3 ≤ l) :
    ∃ l' junk, l ≤ l' + (2 * n + m + 3) ∧ junk.length = n + rest.length ∧
      b_Run mc_div2_step (l, d, n2w m, n2w n, n2w n, n2w 0, xs, ys, Bf ++ Qf ++ rest)
        (l', n2w m, n2w 0, n2w (n2mw (b_val Bf / w2n d) : List (word α)).length, xs, ys, Qf ++ junk) := by
  have hw0 : w2n (n2w 0 : word α) = 0 := b_w2n (by omega)
  obtain ⟨r, qs, a1, a2, a3, a4, a5⟩ := b_simple_div1 d n Bf (Qf ++ rest) (l - 1) (n2w 0) hB (by omega) (by omega) (by omega)
  rw [hw0, Nat.zero_mul, Nat.zero_add] at a3
  have hq : b_val Bf / w2n d = b_val qs := by
    rw [← a3, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a2, Nat.add_zero]
  obtain ⟨l1, r8', pad, f1, f2, f3⟩ := b_fix n qs (Qf ++ rest) (l - 1 - n - 1) (n2w m) a1 (by omega) (by omega)
  obtain ⟨g, gs, rfl, hg⟩ := b_cons (n := n - 1) (ws := qs) (by omega)
  obtain ⟨junk, c1, c2⟩ := b_copy_down Qf [] g gs rest (l1 - 1) (by simp; omega) (by omega)
  simp only [List.length_nil, List.nil_append, Nat.zero_add, hg, hQ, show n - 1 + 1 = n by omega, List.append_assoc] at c1 c2
  rw [← hq] at f3
  replace f3 : mc_fix _ = _ ∧ mc_fix_pre _ := f3
  replace c1 : mc_copy_down _ = _ ∧ mc_copy_down_pre _ := c1
  refine ⟨l1 - 1 - m, junk, by omega, c2, b_done' ?_ ?_⟩
  · simp only [mc_div2_step, List.append_assoc, a4, f3.1, c1.1, ↓reduceIte]
  · simp only [mc_div2_step, List.append_assoc, a4, f3.1, ↓reduceIte]
    exact ⟨⟨⟨a5, by omega⟩, f3.2, by omega⟩, c1.2, by omega⟩

theorem b_div2_1 (d : word α) (hd : w2n d ≠ 0) (n m : Nat) (xs ys Bf Qf rest : List (word α)) (l : Nat) (hB : Bf.length = n)
    (hD : n + 1 < dimword α) (hl : 2 * n + 2 ≤ l) :
    ∃ l' qs, l ≤ l' + (2 * n + 2) ∧ qs.length = n ∧ b_val qs = b_val Bf / w2n d ∧
      b_Run mc_div2_step (l, d, n2w m, n2w n, n2w n, n2w 1, xs, ys, Bf ++ Qf ++ rest)
        (l', n2w n, n2w 1, n2w (n2mw (b_val Bf / w2n d) : List (word α)).length, xs, ys, qs ++ (Qf ++ rest)) := by
  have hw0 : w2n (n2w 0 : word α) = 0 := b_w2n (by omega)
  have h10 := b_10 (α := α)
  obtain ⟨r, qs, a1, a2, a3, a4, a5⟩ := b_simple_div1 d n Bf (Qf ++ rest) (l - 1) (n2w 0) hB (by omega) (by omega) (by omega)
  rw [hw0, Nat.zero_mul, Nat.zero_add] at a3
  have hq : b_val Bf / w2n d = b_val qs := by
    rw [← a3, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a2, Nat.add_zero]
  obtain ⟨l1, r8', pad, f1, f2, f3⟩ := b_fix n qs (Qf ++ rest) (l - 1 - n - 1) (n2w m) a1 (by omega) (by omega)
  rw [← hq] at f3
  replace f3 : mc_fix _ = _ ∧ mc_fix_pre _ := f3
  refine ⟨l1, qs, by omega, a1, hq.symm, b_done' ?_ ?_⟩
  · simp only [mc_div2_step, List.append_assoc, a4, f3.1, ↓reduceIte, h10]
  · simp only [mc_div2_step, List.append_assoc, a4, f3.1, ↓reduceIte, h10]
    exact ⟨⟨a5, by omega⟩, f3.2, by omega⟩

end
end Aux.M12PartD
