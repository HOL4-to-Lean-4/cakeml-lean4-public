import CakeML.Aux.M12PartD.Big3

/-! Functional correctness of the `mc_multiword` routines: signed addition and multiplication. -/

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL mc_multiword

section
variable {α : Type}

/-! header words -/

theorem b_toNat {n : Nat} (h : n < dimword α) : (BitVec.ofNat (dimindex α) n).toNat = n := b_w2n (α := α) h

theorem b_hd_shr {k b : Nat} (hb : b ≤ 1) (h : 2 * k + b < dimword α) : (n2w (2 * k + b) : word α) >>> 1 = n2w k := by
  apply b_ext
  show (BitVec.ofNat (dimindex α) (2 * k + b) >>> 1).toNat = _
  rw [BitVec.toNat_ushiftRight, b_toNat h, Nat.shiftRight_eq_div_pow, b_w2n (by omega)]
  omega

theorem b_hd_and {k b : Nat} (hb : b ≤ 1) (h : 2 * k + b < dimword α) : (n2w (2 * k + b) : word α) &&& n2w 1 = n2w b := by
  have hD := b_D (α := α)
  apply b_ext
  show (BitVec.ofNat (dimindex α) (2 * k + b) &&& BitVec.ofNat (dimindex α) 1).toNat = _
  rw [BitVec.toNat_and, b_toNat h, b_toNat (by omega), Nat.and_one_is_mod, b_w2n (by omega)]
  omega

theorem b_hd_shl {k b : Nat} (h : 2 * k + b < dimword α) : (n2w k : word α) <<< 1 + n2w b = n2w (2 * k + b) := by
  rw [← b_add]
  congr 1
  apply b_ext
  show (BitVec.ofNat (dimindex α) k <<< 1).toNat = _
  rw [BitVec.toNat_shiftLeft, b_toNat (by omega), b_w2n (by omega), Nat.shiftLeft_eq]
  rw [Nat.pow_one, Nat.mul_comm]
  exact Nat.mod_eq_of_lt (show 2 * k < dimword α by omega)

theorem b_xmod (a b : Nat) : (a ^^^ b) % 2 = if a % 2 = b % 2 then 0 else 1 := by
  have h := Nat.xor_mod_two_pow (a := a) (b := b) (n := 1)
  rw [Nat.pow_one] at h
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one a with e | e <;> rcases Nat.mod_two_eq_zero_or_one b with e' | e' <;> rw [e, e'] <;> decide

theorem b_xor1 (k b : Nat) (hb : b ≤ 1) : (2 * k + b) ^^^ 1 = 2 * k + (1 - b) := by
  have h1 : ((2 * k + b) ^^^ 1) % 2 = 1 - b := by
    rw [b_xmod]; split <;> omega
  have h2 := Nat.xor_div_two (a := 2 * k + b) (b := 1)
  have h3 : 1 / 2 = 0 := rfl
  rw [h3, Nat.xor_zero] at h2
  omega

theorem b_hd_xor {k b : Nat} (hb : b ≤ 1) (h : 2 * k + 1 < dimword α) :
    (n2w (2 * k + b) : word α) ^^^ n2w 1 = n2w (2 * k + (1 - b)) := by
  have hD := b_D (α := α)
  apply b_ext
  show (BitVec.ofNat (dimindex α) (2 * k + b) ^^^ BitVec.ofNat (dimindex α) 1).toNat = _
  rw [BitVec.toNat_xor, b_toNat (by omega), b_toNat (by omega), b_xor1 k b hb, b_w2n (by omega)]

/-- the sign bit of a product -/
def b_sg (s t : Nat) : Nat := if s = t then 0 else 1

theorem b_sg_le (s t : Nat) : b_sg s t ≤ 1 := by unfold b_sg; split <;> omega

theorem b_hd_xor2 {k b j c : Nat} (hb : b ≤ 1) (hc : c ≤ 1) (h : 2 * k + 1 < dimword α) (h' : 2 * j + 1 < dimword α) :
    ((n2w (2 * k + b) : word α) ^^^ n2w (2 * j + c)) &&& n2w 1 = n2w (b_sg b c) := by
  have hD := b_D (α := α)
  apply b_ext
  show ((BitVec.ofNat (dimindex α) (2 * k + b) ^^^ BitVec.ofNat (dimindex α) (2 * j + c)) &&& BitVec.ofNat (dimindex α) 1).toNat = _
  have := b_sg_le b c
  rw [BitVec.toNat_and, BitVec.toNat_xor, b_toNat (by omega), b_toNat (by omega), b_toNat (by omega), Nat.and_one_is_mod,
    b_w2n (by omega), b_xmod]
  unfold b_sg
  split <;> split <;> omega

/-! signed numbers -/

/-- the integer with sign bit `s` and absolute value `m` -/
def b_iv (s m : Nat) : Int := if s = 0 then (m : Int) else -(m : Int)

theorem b_i2mw {s m : Nat} (hs : s ≤ 1) (h : s = 1 → m ≠ 0) :
    (i2mw (b_iv s m) : Prop × List (word α)).2 = n2mw m ∧
    mc_header (i2mw (b_iv s m) : Prop × List (word α)) = n2w (2 * (n2mw m : List (word α)).length + s) := by
  have ha : (b_iv s m).natAbs = m := by unfold b_iv; split <;> omega
  refine ⟨by unfold i2mw; rw [ha], ?_⟩
  unfold i2mw
  rw [ha]
  unfold mc_header
  simp only
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with e | e
  · subst e
    rw [if_neg (by unfold b_iv; rw [if_pos rfl]; omega), b_add, Nat.mul_comm]
  · have := h e
    subst e
    rw [if_pos (by unfold b_iv; rw [if_neg (by omega)]; omega), b_add, Nat.mul_comm]

theorem b_n2mw0 : (n2mw 0 : List (word α)) = [] := by rw [n2mw, if_pos rfl]

theorem b_i2mw0 : (i2mw 0 : Prop × List (word α)).2 = [] ∧
    mc_header (i2mw 0 : Prop × List (word α)) = n2w 0 := by
  have := b_i2mw (α := α) (s := 0) (m := 0) (by omega) (by omega)
  rw [b_n2mw0] at this
  exact this

theorem b_len_pos {n : Nat} (h : n ≠ 0) : (n2mw n : List (word α)).length ≠ 0 := by
  rw [n2mw, if_neg h]; simp

theorem b_len_mono {m n : Nat} (h : m ≤ n) : (n2mw m : List (word α)).length ≤ (n2mw n : List (word α)).length := by
  rcases Nat.lt_or_ge (n2mw n : List (word α)).length (n2mw m : List (word α)).length with h1 | h1
  · have := b_len_lt (b_canon_n2mw (α := α) m) h1
    rw [b_val_n2mw, b_val_n2mw] at this
    omega
  · exact h1

/-! signed addition -/

theorem b_iadd3 (r0 : word α) (xs ys : List (word α)) :
    mc_iadd3 (r0, xs, ys) = (if r0 = n2w 0 then (xs, ys) else (ys, xs)) := by
  by_cases h : r0 = n2w 0
  · rw [if_pos h]
    exact (show mc_iadd3 (r0, xs, ys) = _ ∧ mc_iadd3_pre (r0, xs, ys) from
      b_done' (by simp only [if_pos h]) (by simp only [if_pos h])).1
  · rw [if_neg h]
    exact (show mc_iadd3 (r0, xs, ys) = _ ∧ mc_iadd3_pre (r0, xs, ys) from
      b_done' (by simp only [if_neg h]) (by simp only [if_neg h])).1

theorem b_iadd1a {r1 r2 : word α} (xs ys : List (word α)) (h : word_lo r1 r2) :
    mc_iadd1 (r1, r2, xs, ys) = (r1, r2, n2w 1, ys, xs) :=
  (show mc_iadd1 (r1, r2, xs, ys) = _ ∧ mc_iadd1_pre (r1, r2, xs, ys) from
    b_done' (by simp only [if_pos h]) (by simp only [if_pos h])).1

theorem b_iadd1b {r1 r2 : word α} (xs ys : List (word α)) (h : ¬ word_lo r1 r2) :
    mc_iadd1 (r1, r2, xs, ys) = (r2, r1, n2w 0, xs, ys) :=
  (show mc_iadd1 (r1, r2, xs, ys) = _ ∧ mc_iadd1_pre (r1, r2, xs, ys) from
    b_done' (by simp only [if_neg h]) (by simp only [if_neg h])).1

theorem b_iadd2a (r1 r2 r12 : word α) (xs ys : List (word α)) :
    mc_iadd2 (r1, r2, n2w 1, r12, xs, ys) = (r1, r2, n2w 1, r12 ^^^ n2w 1, ys, xs) :=
  (show mc_iadd2 (r1, r2, n2w 1, r12, xs, ys) = _ ∧ mc_iadd2_pre (r1, r2, n2w 1, r12, xs, ys) from
    b_done' (by simp only [if_true]) (by simp only [if_true])).1

theorem b_iadd2b {r10 : word α} (r1 r2 r12 : word α) (xs ys : List (word α)) (h : r10 ≠ n2w 1) :
    mc_iadd2 (r1, r2, r10, r12, xs, ys) = (r2, r1, n2w 0, r12, xs, ys) :=
  (show mc_iadd2 (r1, r2, r10, r12, xs, ys) = _ ∧ mc_iadd2_pre (r1, r2, r10, r12, xs, ys) from
    b_done' (by simp only [if_neg h]) (by simp only [if_neg h])).1

theorem b_len_le {R rest zs : List (word α)} (h : (R ++ rest).length = zs.length) : R.length ≤ zs.length := by
  rw [List.length_append] at h; omega

/-! multiplication -/

theorem b_mul_pass (x : word α) : ∀ (n : Nat) (ys1 ys2 zs1 zs2 zs3 : List (word α)) (z0 : word α) (l : Nat) (k : word α),
    ys2.length = n → zs2.length = n → ys1.length + n + 1 < dimword α → zs1.length + n + 1 < dimword α → n ≤ l →
    ∃ (r1' : word α) (rs : List (word α)), rs.length = n + 1 ∧
      b_val rs = b_val zs2 + w2n x * b_val ys2 + w2n k ∧
      (mc_mul_pass (l, k, x, n2w (ys1.length + n), n2w zs1.length, n2w ys1.length, ys1 ++ ys2, zs1 ++ zs2 ++ z0 :: zs3) =
        (l - n, r1', n2w (ys1.length + n), n2w (zs1.length + n + 1), ys1 ++ ys2, zs1 ++ rs ++ zs3) ∧
      mc_mul_pass_pre (l, k, x, n2w (ys1.length + n), n2w zs1.length, n2w ys1.length, ys1 ++ ys2, zs1 ++ zs2 ++ z0 :: zs3))
  | 0, ys1, ys2, zs1, zs2, zs3, z0, l, k, hy, hz, hD1, hD2, hl => by
    obtain rfl := List.length_eq_zero_iff.1 hy
    obtain rfl := List.length_eq_zero_iff.1 hz
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have h3 : HOL.LUPDATE k zs1.length (zs1 ++ [] ++ z0 :: zs3) = zs1 ++ [k] ++ zs3 := by
      rw [b_LUP (xs := zs1) (x := z0) (ys := zs3) (by simp) rfl]; simp
    refine ⟨k, [k], rfl, by simp [b_val], b_done' ?_ ?_⟩
    · simp only [Nat.add_zero, if_true, hw, h3, b_add, Nat.sub_zero]
    · simp only [Nat.add_zero, if_true, hw]
      simp
  | n + 1, ys1, ys2, zs1, zs2, zs3, z0, l, k, hy, hz, hD1, hD2, hl => by
    obtain ⟨y, ys2, rfl, hy'⟩ := b_cons hy
    obtain ⟨z, zs2, rfl, hz'⟩ := b_cons hz
    obtain ⟨lo, hi, e1, e2⟩ := b_smuladd x k y z
    have h0 : (n2w (ys1.length + (n + 1)) : word α) ≠ n2w ys1.length := b_ne (by omega) (by omega) (by omega)
    have hw : w2n (n2w zs1.length : word α) = zs1.length := b_w2n (by omega)
    have hw' : w2n (n2w ys1.length : word α) = ys1.length := b_w2n (by omega)
    have h1 : HOL.EL zs1.length (zs1 ++ z :: zs2 ++ z0 :: zs3) = z := b_EL (xs := zs1) (ys := zs2 ++ z0 :: zs3) (by simp) rfl
    have h2 : HOL.EL ys1.length (ys1 ++ y :: ys2) = y := b_EL (xs := ys1) (ys := ys2) (by simp) rfl
    have h3 : HOL.LUPDATE lo zs1.length (zs1 ++ z :: zs2 ++ z0 :: zs3) = zs1 ++ lo :: (zs2 ++ z0 :: zs3) :=
      b_LUP (x := z) (by simp) rfl
    obtain ⟨r1', rs, k1, k2, k3⟩ := b_mul_pass x n (ys1 ++ [y]) ys2 (zs1 ++ [lo]) zs2 zs3 z0 (l - 1) hi hy' hz'
      (by simp; omega) (by simp; omega) (by omega)
    refine ⟨r1', lo :: rs, by simp [k1], ?_, b_step' (x' := (l - 1, hi, x, n2w ((ys1 ++ [y]).length + n), n2w (zs1 ++ [lo]).length,
      n2w (ys1 ++ [y]).length, ys1 ++ [y] ++ ys2, zs1 ++ [lo] ++ zs2 ++ z0 :: zs3)) ?_ ?_ ?_⟩
    · simp only [b_val]; rw [k2]; grind
    · simp only [if_neg h0, hw, hw', h1, h2, e1, h3, b_add]
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append, List.nil_append,
        show ys1.length + (n + 1) = ys1.length + 1 + n by omega]
    · simp only [if_neg h0, hw, hw', h1, h2, e1, List.length_append, List.length_cons]
      exact ⟨⟨⟨by omega, by omega⟩, trivial⟩, by omega⟩
    · simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at k3
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append]
      rw [show l - (n + 1) = l - 1 - n by omega, show zs1.length + (n + 1) + 1 = zs1.length + 1 + n + 1 by omega,
        show ys1.length + (n + 1) = ys1.length + 1 + n by omega]
      exact k3

theorem b_mc_mul (ys : List (word α)) : ∀ (n : Nat) (xs1 xs2 zs1 zs2 zs3 rest : List (word α)) (l : Nat),
    xs2.length = n → zs2.length = ys.length → zs3.length = n → xs1.length + n + 1 < dimword α →
    zs1.length + ys.length + n + 1 < dimword α → n * (ys.length + 2) ≤ l →
    ∃ (rs : List (word α)), rs.length = ys.length + n ∧
      b_val rs = b_val zs2 + b_val xs2 * b_val ys ∧
      (mc_mul (l, n2w n, n2w ys.length, n2w zs1.length, n2w xs1.length, xs1 ++ xs2, ys, zs1 ++ zs2 ++ zs3 ++ rest) =
        (l - n * (ys.length + 2), n2w (zs1.length + n + ys.length), xs1 ++ xs2, ys, zs1 ++ rs ++ rest) ∧
      mc_mul_pre (l, n2w n, n2w ys.length, n2w zs1.length, n2w xs1.length, xs1 ++ xs2, ys, zs1 ++ zs2 ++ zs3 ++ rest))
  | 0, xs1, xs2, zs1, zs2, zs3, rest, l, hx, hz, hz3, hD1, hD2, hl => by
    obtain rfl := List.length_eq_zero_iff.1 hx
    obtain rfl := List.length_eq_zero_iff.1 hz3
    refine ⟨zs2, by omega, by simp [b_val], b_done' ?_ ?_⟩
    · simp [b_add]
    · simp
  | n + 1, xs1, xs2, zs1, zs2, zs3, rest, l, hx, hz, hz3, hD1, hD2, hl => by
    obtain ⟨x, xs2, rfl, hx'⟩ := b_cons hx
    obtain ⟨z0, zs3, rfl, hz3'⟩ := b_cons hz3
    rw [Nat.add_mul] at hl
    have h0 : (n2w (n + 1) : word α) ≠ n2w 0 := b_ne (by omega) (by omega) (by omega)
    have hw : w2n (n2w xs1.length : word α) = xs1.length := b_w2n (by omega)
    have h1 : HOL.EL xs1.length (xs1 ++ x :: xs2) = x := b_EL (xs := xs1) (ys := xs2) rfl rfl
    obtain ⟨r1', rs, k1, k2, k3⟩ := b_mul_pass x ys.length [] ys zs1 zs2 (zs3 ++ rest) z0 (l - 1) (n2w 0) rfl hz
      (by simp; omega) (by omega) (by omega)
    obtain ⟨w, rs', rfl, k1'⟩ := b_cons k1
    have hw0 : w2n (n2w 0 : word α) = 0 := b_w2n (by omega)
    obtain ⟨rs2, j1, j2, j3⟩ := b_mc_mul ys n (xs1 ++ [x]) xs2 (zs1 ++ [w]) rs' zs3 rest (l - 1 - ys.length - 1) hx' k1' hz3'
      (by simp; omega) (by simp; omega) (by omega)
    simp only [List.length_nil, List.nil_append, Nat.zero_add] at k3
    have ez : zs1 ++ zs2 ++ z0 :: zs3 ++ rest = zs1 ++ zs2 ++ z0 :: (zs3 ++ rest) := by simp
    have s1 : (n2w (zs1.length + ys.length + 1) : word α) - n2w ys.length = n2w (zs1.length + 1) := b_sub' (by omega)
    refine ⟨w :: rs2, by simp [j1]; omega, ?_, b_step' (x' := (l - 1 - ys.length - 1, n2w n, n2w ys.length, n2w (zs1 ++ [w]).length,
      n2w (xs1 ++ [x]).length, xs1 ++ [x] ++ xs2, ys, zs1 ++ [w] ++ rs' ++ zs3 ++ rest)) ?_ ?_ ?_⟩
    · simp only [b_val] at k2 ⊢; rw [j2]; rw [hw0] at k2; grind
    · simp only [if_neg h0, hw, h1, b_sub, b_add, ez, k3.1, s1]
      simp
    · simp only [if_neg h0, hw, h1, b_sub, b_add, ez, k3.1, List.length_append, List.length_cons]
      exact ⟨⟨by omega, k3.2, by omega⟩, by omega⟩
    · simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at j3
      simp only [List.append_assoc, List.length_append, List.length_singleton, List.cons_append]
      rw [show l - (n + 1) * (ys.length + 2) = l - 1 - ys.length - 1 - n * (ys.length + 2) by rw [Nat.add_mul]; omega,
        show zs1.length + (n + 1) + ys.length = zs1.length + 1 + n + ys.length by omega]
      exact j3

theorem b_imul1 {s t : Nat} (hs : s ≤ 1) (ht : t ≤ 1) :
    mc_imul1 ((n2w s : word α), n2w t) = (n2w s, n2w t, n2w (b_sg s t)) := by
  have hD := b_D (α := α)
  by_cases h : s = t
  · have e : (n2w s : word α) = n2w t := by rw [h]
    rw [show b_sg s t = 0 from if_pos h]
    exact (show mc_imul1 ((n2w s : word α), n2w t) = _ ∧ mc_imul1_pre ((n2w s : word α), n2w t) from
      b_done' (by simp only [if_pos e]) (by simp only [if_pos e])).1
  · have e : (n2w s : word α) ≠ n2w t := b_ne (by omega) (by omega) h
    rw [show b_sg s t = 1 from if_neg h]
    exact (show mc_imul1 ((n2w s : word α), n2w t) = _ ∧ mc_imul1_pre ((n2w s : word α), n2w t) from
      b_done' (by simp only [if_neg e]) (by simp only [if_neg e])).1

theorem b_iv_mul {s t : Nat} (hs : s ≤ 1) (ht : t ≤ 1) (m n : Nat) : b_iv s m * b_iv t n = b_iv (b_sg s t) (m * n) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with rfl | rfl <;>
      simp [b_iv, b_sg, Int.mul_neg, Int.neg_mul, Int.neg_neg]

theorem b_iv0 (s : Nat) : b_iv s 0 = 0 := by unfold b_iv; split <;> rfl

theorem b_imul (s t m n : Nat) (zs : List (word α)) (l : Nat) (hs : s ≤ 1) (ht : t ≤ 1) (hsm : s = 1 → m ≠ 0) (htn : t = 1 → n ≠ 0)
    (hz : (n2mw m : List (word α)).length + (n2mw n : List (word α)).length < zs.length)
    (hD : 2 * zs.length + 1 < dimword α)
    (hl : (n2mw m : List (word α)).length * ((n2mw n : List (word α)).length + 2) + (n2mw m : List (word α)).length + 2 * (n2mw n : List (word α)).length + 3 ≤ l) :
    ∃ l' rest, l ≤ l' + ((n2mw m : List (word α)).length * ((n2mw n : List (word α)).length + 2) + (n2mw m : List (word α)).length + 2 * (n2mw n : List (word α)).length + 3) ∧
      ((i2mw (b_iv s m * b_iv t n)).2 ++ rest).length = zs.length ∧
      mc_imul (l, n2w (2 * (n2mw m : List (word α)).length + s), n2w (2 * (n2mw n : List (word α)).length + t), n2mw m, n2mw n, zs) =
        (l', mc_header (i2mw (b_iv s m * b_iv t n) : Prop × List (word α)), n2mw m, n2mw n, (i2mw (b_iv s m * b_iv t n)).2 ++ rest) ∧
      mc_imul_pre (l, n2w (2 * (n2mw m : List (word α)).length + s), n2w (2 * (n2mw n : List (word α)).length + t), n2mw m, n2mw n, zs) := by
  by_cases hm0 : m = 0
  · have hs0 : s = 0 := by omega
    subst hm0; subst hs0
    obtain ⟨i1, i2⟩ := b_i2mw0 (α := α)
    rw [b_iv0, Int.zero_mul, i1, i2, b_n2mw0]
    refine ⟨l, zs, by omega, rfl, b_done' ?_ ?_⟩
    · simp
    · simp
  by_cases hn0 : n = 0
  · have ht0 : t = 0 := by omega
    subst hn0; subst ht0
    obtain ⟨i1, i2⟩ := b_i2mw0 (α := α)
    rw [b_iv0, Int.mul_zero, i1, i2, b_n2mw0]
    refine ⟨l, zs, by omega, rfl, b_done' ?_ ?_⟩
    · by_cases h : (n2w (2 * (n2mw m : List (word α)).length + s) : word α) = n2w 0
      · simp only [if_pos h, List.nil_append]
      · simp only [if_neg h, List.length_nil, Nat.mul_zero, Nat.add_zero, if_true, List.nil_append]
    · by_cases h : (n2w (2 * (n2mw m : List (word α)).length + s) : word α) = n2w 0
      · simp only [if_pos h]
      · simp only [if_neg h, List.length_nil, Nat.mul_zero, Nat.add_zero, if_true]
  have hx0 := b_len_pos (α := α) hm0
  have hy0 := b_len_pos (α := α) hn0
  have hsg := b_sg_le s t
  have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn0
  obtain ⟨i1, i2⟩ := b_i2mw (α := α) (s := b_sg s t) (m := m * n) hsg (fun _ => hmn)
  rw [b_iv_mul hs ht, i1, i2]
  have vX := b_val_n2mw (α := α) m
  have vY := b_val_n2mw (α := α) n
  revert vX vY hz hl hx0 hy0
  generalize (n2mw m : List (word α)) = X
  generalize (n2mw n : List (word α)) = Y
  intro hz hl hx0 hy0 vX vY
  have a1 := b_hd_and (α := α) (k := X.length) hs (by omega)
  have a2 := b_hd_and (α := α) (k := Y.length) ht (by omega)
  have a3 := b_hd_shr (α := α) (k := X.length) hs (by omega)
  have a4 := b_hd_shr (α := α) (k := Y.length) ht (by omega)
  have z1 : (n2w (2 * X.length + s) : word α) ≠ n2w 0 := b_ne (by omega) (by omega) (by omega)
  have z2 : (n2w (2 * Y.length + t) : word α) ≠ n2w 0 := b_ne (by omega) (by omega) (by omega)
  obtain ⟨zs1, zs2, zs3, ez, hz1, hz2⟩ := b_split zs Y.length X.length (by omega)
  have f1 : mc_mul_zero (l - 1, n2w 0, n2w Y.length, zs1 ++ (zs2 ++ zs3)) = _ ∧ mc_mul_zero_pre _ :=
    b_mul_zero Y.length zs1 (zs2 ++ zs3) (l - 1) hz1 (by omega) (by omega)
  obtain ⟨rs, g1, g2, g3⟩ := b_mc_mul Y X.length [] X [] (List.replicate Y.length (n2w 0)) zs2 zs3 (l - 1 - Y.length - 1) rfl
    (by simp) hz2 (by simp; omega) (by simp; omega) (by omega)
  rw [b_val_zeros, Nat.zero_add, vX, vY] at g2
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at g3
  obtain ⟨l', r8', pad, k1, k2, k3⟩ := b_fix (X.length + Y.length) rs zs3 (l - 1 - Y.length - 1 - X.length * (Y.length + 2) - 1) (n2w 0)
    (by omega) (by omega) (by omega)
  rw [g2] at k2 k3
  replace k3 : mc_fix (_, n2w 0, n2w (X.length + Y.length), rs ++ zs3) = _ ∧ mc_fix_pre _ := k3
  have hlen : (n2mw (m * n) ++ (pad ++ zs3) : List (word α)).length = zs.length := by
    rw [← List.append_assoc, ← k2, ez]; simp only [List.length_append]; omega
  have := b_len_le hlen
  have a5 := b_hd_shl (α := α) (k := (n2mw (m * n) : List (word α)).length) (b := b_sg s t) (by omega)
  have ez' : zs = zs1 ++ (zs2 ++ zs3) := by rw [ez, List.append_assoc]
  have g3a : List.replicate Y.length (n2w 0) ++ (zs2 ++ zs3) = List.replicate Y.length (n2w 0 : word α) ++ zs2 ++ zs3 := by
    rw [List.append_assoc]
  refine ⟨l', pad ++ zs3, by omega, hlen, ?_⟩
  rw [← List.append_assoc (n2mw (m * n)), ← k2, ez']
  refine b_done' ?_ ?_
  · simp only [if_neg z1, if_neg z2, a1, a2, a3, a4, f1.1, b_imul1 hs ht, g3a, g3.1, k3.1, a5]
  · simp only [if_neg z1, if_neg z2, a1, a2, a3, a4, f1.1, b_imul1 hs ht, g3a, g3.1]
    exact ⟨⟨⟨f1.2, by omega⟩, g3.2, by omega⟩, k3.2, by omega⟩

end
end Aux.M12PartD
