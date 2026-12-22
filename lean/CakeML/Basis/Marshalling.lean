-- Translation of CakeML `basis/MarshallingScript.sml` (milestone 7).
import CakeML.Prelude.Words
import CakeML.Prelude.List
import CakeML.Aux.PartA.Basic

noncomputable section
open Classical
namespace Marshalling
open HOL

/- HOL4: Definition n2w2_def:
  n2w2 (i : num) : word8 list = [n2w (i DIV 256); n2w i] -/
def n2w2 (i : Nat) : List word8 := [n2w (i / 256), n2w i]

/- HOL4: Definition n2w8_def:
  n2w8 (i : num) : word8 list =
   [n2w (i DIV 256**7); n2w (i DIV 256**6);
    n2w (i DIV 256**5); n2w (i DIV 256**4);
    n2w (i DIV 256**3); n2w (i DIV 256**2);
    n2w (i DIV 256); n2w i] -/
def n2w8 (i : Nat) : List word8 :=
  [n2w (i / 256 ^ 7), n2w (i / 256 ^ 6), n2w (i / 256 ^ 5), n2w (i / 256 ^ 4),
   n2w (i / 256 ^ 3), n2w (i / 256 ^ 2), n2w (i / 256), n2w i]

/- HOL4: Definition w22n_def:
  w22n ([b1; b0] : word8 list) = w2n b1 * 256 + w2n b0
   (the saved `w22n_def_primitive` gives ARB on lists of any other length) -/
def w22n : List word8 → Nat
  | [b1, b0] => w2n b1 * 256 + w2n b0
  | _ => ARB

/- HOL4: Definition w82n_def:
  w82n ([b7; b6; b5; b4; b3; b2; b1; b0] : word8 list) =
  256 * ( 256 * ( 256 * ( 256 * ( 256 * ( 256 * ( 256 *
  w2n b7 + w2n b6) + w2n b5) + w2n b4) + w2n b3) + w2n b2) + w2n b1) + w2n b0
   (the saved `w82n_def_primitive` gives ARB on lists of any other length) -/
def w82n : List word8 → Nat
  | [b7, b6, b5, b4, b3, b2, b1, b0] =>
    256 * (256 * (256 * (256 * (256 * (256 * (256 *
      w2n b7 + w2n b6) + w2n b5) + w2n b4) + w2n b3) + w2n b2) + w2n b1) + w2n b0
  | _ => ARB

/- HOL4: !i. i < 2**(2*8) ==> w22n (n2w2 i) = i -/
theorem w22n_n2w2 : ∀ i : Nat, i < 2 ^ (2 * 8) → w22n (n2w2 i) = i := by
  intro i hi
  simp only [n2w2, w22n, w2n, n2w, BitVec.toNat_ofNat, Aux.dimindex_8, Nat.reducePow] at *
  omega

/- HOL4: !b. LENGTH b = 2 ==> n2w2 (w22n b) = b -/
theorem n2w2_w22n : ∀ b : List word8, LENGTH b = 2 → n2w2 (w22n b) = b := by
  intro b h
  rcases b with _ | ⟨x0, b⟩
  · simp [LENGTH] at h
  rcases b with _ | ⟨x1, b⟩
  · simp [LENGTH] at h
  cases b <;> simp [LENGTH] at h
  have h0 := x0.isLt
  have h1 := x1.isLt
  simp only [Aux.dimindex_8, Nat.reducePow] at h0 h1
  simp only [n2w2, w22n, List.cons.injEq, and_true]
  repeat' first | apply And.intro | apply BitVec.eq_of_toNat_eq
  all_goals
    simp only [w2n, n2w, BitVec.toNat_ofNat, Aux.dimindex_8, Nat.reducePow]
    omega

/- HOL4: !i. i <= 256**8 - 1 ==> w82n (n2w8 i) = i -/
theorem w82n_n2w8 : ∀ i : Nat, i ≤ 256 ^ 8 - 1 → w82n (n2w8 i) = i := by
  intro i hi
  simp only [n2w8, w82n, w2n, n2w, BitVec.toNat_ofNat, Aux.dimindex_8, Nat.reducePow] at *
  omega

/- HOL4: !b. LENGTH b = 8 ==> n2w8 (w82n b) = b -/
theorem nw8_w8n : ∀ b : List word8, LENGTH b = 8 → n2w8 (w82n b) = b := by
  intro b h
  rcases b with _ | ⟨x0, b⟩
  · simp [LENGTH] at h
  rcases b with _ | ⟨x1, b⟩
  · simp [LENGTH] at h
  rcases b with _ | ⟨x2, b⟩
  · simp [LENGTH] at h
  rcases b with _ | ⟨x3, b⟩
  · simp [LENGTH] at h
  rcases b with _ | ⟨x4, b⟩
  · simp [LENGTH] at h
  rcases b with _ | ⟨x5, b⟩
  · simp [LENGTH] at h
  rcases b with _ | ⟨x6, b⟩
  · simp [LENGTH] at h
  rcases b with _ | ⟨x7, b⟩
  · simp [LENGTH] at h
  cases b <;> simp [LENGTH] at h
  have h0 := x0.isLt
  have h1 := x1.isLt
  have h2 := x2.isLt
  have h3 := x3.isLt
  have h4 := x4.isLt
  have h5 := x5.isLt
  have h6 := x6.isLt
  have h7 := x7.isLt
  simp only [Aux.dimindex_8, Nat.reducePow] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [n2w8, w82n, List.cons.injEq, and_true]
  repeat' first | apply And.intro | apply BitVec.eq_of_toNat_eq
  all_goals
    simp only [w2n, n2w, BitVec.toNat_ofNat, Aux.dimindex_8, Nat.reducePow]
    omega

/- HOL4: !n. LENGTH(n2w2 n) = 2 -/
theorem LENGTH_n2w2 : ∀ n : Nat, LENGTH (n2w2 n) = 2 := by
  intro n
  rfl

/- HOL4: !n. LENGTH(n2w8 n) = 8 -/
theorem LENGTH_n2w8 : ∀ n : Nat, LENGTH (n2w8 n) = 8 := by
  intro n
  rfl

end Marshalling
