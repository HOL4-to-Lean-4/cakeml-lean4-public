import CakeML.Aux.M20PartJ.Structure
open Classical HOL asm backend_common stackLang stack_remove misc
noncomputable section
namespace Aux.M20PartJ
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
variable {α : Type}

abbrev width (α : Type) := dimindex α / 8
abbrev sh (α : Type) := word_shift (dimindex α)
abbrev bw {α : Type} : word α := bytes_in_word

def atWord (x : word α) (i : Nat) := x + bw * n2w i
def mid (x z : word α) := x + (((z - x) >>> (sh α + 1)) <<< sh α)
def choicePtr (x y z : word α) :=
  if word_ls (atWord x 255) y ∧ word_ls y (z - bw * n2w 255) then y else mid x z
def cap (α : Type) (m : Nat) : word α :=
  if m * width α < dimword α then bw * n2w m else -n2w 1
def clipped (x u : word α) (m : Nat) :=
  if word_lo (cap α m) (u - x) then cap α m + x else u
def rounded (x v : word α) := (((v - x) >>> (sh α + 1)) <<< (sh α + 1)) + x

theorem sizes (g : good_dimindex α) :
    (width α = 4 ∨ width α = 8) ∧ 2 ^ sh α = width α ∧
    100000 < dimword α ∧ sh α + 1 < dimindex α := by
  unfold width sh dimword word_shift
  rcases g with h|h <;> rw [h] <;> decide

theorem bytes_nat (g : good_dimindex α) : (bw : word α).toNat = width α := by
  obtain ⟨h,_,e,_⟩ := sizes g
  exact Nat.mod_eq_of_lt (show width α < dimword α by omega)

theorem mul_nat (n : Nat) (h : width α * n < dimword α) :
    ((bw : word α) * n2w n).toNat = width α * n := by
  change (BitVec.ofNat (dimindex α) (width α) * BitVec.ofNat _ n).toNat = _
  rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem plus_nat (x : word α) (n : Nat) (h : x.toNat + width α * n < dimword α) :
    (atWord x n).toNat = x.toNat + width α * n := by
  unfold atWord
  have e := mul_nat (α := α) n (by omega)
  rw [BitVec.toNat_add_of_lt, e]
  rw [e]
  exact h

theorem diff_nat (x y : word α) (h : y.toNat ≤ x.toNat) : (x-y).toNat = x.toNat-y.toNat :=
  BitVec.toNat_sub_of_le h

theorem log_width (g : good_dimindex α) : LOG2 (width α) = sh α := by
  have h := (sizes g).2.1
  have hp : 0 < width α := by rw [← h]; exact Nat.pow_pos (by decide)
  unfold LOG2 LOG
  rw [if_pos (show 1 < 2 ∧ 0 < width α from ⟨by decide,hp⟩)]
  let k := Classical.epsilon (fun k => 2 ^ k ≤ width α ∧ width α < 2 ^ (k + 1))
  have hk : 2 ^ k ≤ width α ∧ width α < 2 ^ (k + 1) :=
    Classical.epsilon_spec (p := fun k => 2 ^ k ≤ width α ∧ width α < 2 ^ (k + 1))
      ⟨sh α, (Nat.le_of_eq h), by rw [Nat.pow_succ,h]; omega⟩
  change k = _
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun he => (Nat.not_lt_of_ge hk.1) (h ▸ Nat.pow_lt_pow_right (by decide : 1 < 2) he)
  · exact Nat.le_of_not_gt fun he => (Nat.not_lt_of_ge
      (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) he) (Nat.le_of_eq h))) hk.2

theorem aligned_mod (g : good_dimindex α) (x : word α) (a : byte_aligned x) :
    x.toNat % width α = 0 := by
  have pos := Aux.dimindex_pos α
  have lt := x.isLt
  change BitVec.ofNat (dimindex α)
    (x.toNat % 2 ^ (dimindex α - 1 + 1) - x.toNat % 2 ^ LOG2 (width α)) = x at a
  rw [Nat.sub_add_cancel pos, Nat.mod_eq_of_lt lt, log_width g, (sizes g).2.1] at a
  have e := congrArg BitVec.toNat a
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) lt)] at e
  have hm := Nat.mod_le x.toNat (width α)
  clear a
  omega

theorem align_restore (g : good_dimindex α) (x : word α) (a : byte_aligned x) :
    (x >>> sh α) <<< sh α = x := by
  have h := aligned_mod g x a
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, (sizes g).2.1, Nat.mul_comm,
    show width α * (x.toNat / width α) = x.toNat by have := Nat.mod_add_div x.toNat (width α); omega,
    Nat.mod_eq_of_lt x.isLt]

theorem cap_nat (g : good_dimindex α) (m : Nat) :
    (cap α m).toNat = min (width α * m) (dimword α - 1) := by
  have hl := (sizes g).2.2.1
  unfold dimword at *
  unfold cap
  unfold dimword
  rw [Nat.mul_comm m]
  split
  · rename_i h
    rw [mul_nat _ h]; omega
  · change (-(BitVec.ofNat (dimindex α) 1)).toNat = _
    rw [BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1 < 2 ^ dimindex α by omega),
      Nat.mod_eq_of_lt (show 2 ^ dimindex α - 1 < 2 ^ dimindex α by omega)]
    omega

theorem move_nat (_g : good_dimindex α) (x : word α) (i j : Nat) (hj : j ≤ i) :
    ((x >>> i) <<< j).toNat = x.toNat / 2^i * 2^j := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hj)) (Nat.div_mul_le_self _ _)) x.isLt)

theorem chosen_bounds (g : good_dimindex α) (x y z : word α)
    (gap : x.toNat + width α * 1024 ≤ z.toNat) :
    x.toNat + width α * 255 ≤ (choicePtr x y z).toNat ∧
    (choicePtr x y z).toNat + width α * 255 ≤ z.toNat := by
  obtain ⟨hw,hp,_,_⟩ := sizes g
  have lt : z.toNat < dimword α := z.isLt
  unfold choicePtr
  split
  · rename_i h
    unfold word_ls w2n at h
    have he := mul_nat (α := α) 255 (by omega)
    rw [plus_nat _ _ (by omega), diff_nat _ _ (by rw [he]; omega), he] at h
    omega
  · unfold mid
    have h := move_nat g (z - x) (sh α + 1) (sh α) (by omega)
    rw [Nat.pow_succ, hp, diff_nat _ _ (by omega)] at h
    have hm : x.toNat + (((z - x) >>> (sh α + 1)) <<< sh α).toNat < dimword α := by
      rw [h]
      rcases hw with hw|hw <;> rw [hw] at gap ⊢ <;> omega
    rw [BitVec.toNat_add_of_lt hm, h]
    rcases hw with hw|hw <;> rw [hw] at gap ⊢ <;> omega

theorem clipped_bounds (g : good_dimindex α) (x u z : word α) (m : Nat)
    (hm : 255 ≤ m) (hlo : x.toNat + width α * 255 ≤ u.toNat)
    (hhi : u.toNat + width α * 255 ≤ z.toNat) :
    x.toNat + width α * 255 ≤ (clipped x u m).toNat ∧
    (clipped x u m).toNat + width α * 255 ≤ z.toNat ∧
    (clipped x u m).toNat - x.toNat ≤ width α * m := by
  have bound := Nat.mul_le_mul_left (width α) hm
  have hu : u.toNat < dimword α := u.isLt
  have hc := cap_nat g m
  unfold clipped word_lo w2n
  rw [diff_nat _ _ (by omega)]
  split
  · rw [BitVec.toNat_add_of_lt (by change _ < dimword α; omega)]
    omega
  · omega

structure Layout (x z e : word α) (m h n : Nat) : Prop where
  lt : word_lo x z
  total : (z-x).toNat / width α = (h+h) + (48 + (n+1))
  endHeap : atWord x (h+h) = e
  base : width α * 255 ≤ (atWord e 48).toNat
  upper : (atWord e 48).toNat + width α * (n+1) < dimword α
  top : atWord (atWord e 48) n = z - bw
  stackSpace : (z - bw - atWord e 48).toNat / width α = n
  heapSpace : (atWord e 48 - x).toNat / width α - 48 = h+h
  half : (e-x) >>> 1 = n2w h * bw
  heapBound : h+h ≤ m
  heapLimit : x.toNat + (h+h) * width α < dimword α
  stackLimit : z.toNat / width α - e.toNat / width α - 48 = n+1
  halfLimit : (e.toNat / width α - x.toNat / width α) / 2 = h

theorem layout_of_end (g : good_dimindex α) (x z e : word α) (m h : Nat)
    (ax : byte_aligned x) (az : byte_aligned z)
    (ee : e.toNat = x.toNat + width α * (h+h))
    (hl : x.toNat + width α * 254 ≤ e.toNat)
    (hu : e.toNat + width α * 255 ≤ z.toNat)
    (hb : h+h ≤ m) : ∃ n, Layout x z e m h n := by
  have hx := aligned_mod g x ax
  have hz := aligned_mod g z az
  have lt : z.toNat < dimword α := z.isLt
  have hw := (sizes g).1
  let n := z.toNat / width α - e.toNat / width α - 49
  have hb' : e.toNat + width α * 48 < dimword α := by omega
  have eb := plus_nat e 48 hb'
  have ez : (atWord e 48).toNat + width α * (n+1) = z.toNat := by
    rw [eb]
    unfold n
    rcases hw with hw|hw <;> rw [hw] at hx hz ee hu ⊢ <;> omega
  have en : (z-bw).toNat = z.toNat - width α := by
    rw [diff_nat, bytes_nat g]
    rw [bytes_nat g]; omega
  have en' : (atWord e 48).toNat + width α * n = (z-bw).toNat := by
    rw [Nat.mul_succ] at ez
    omega
  refine ⟨n, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hb, ?_, ?_, ?_⟩⟩
  · exact show x.toNat < z.toNat by omega
  · rw [diff_nat _ _ (by omega)]
    unfold n
    rcases hw with hw|hw <;> rw [hw] at hx hz ee hu ⊢ <;> omega
  · apply BitVec.eq_of_toNat_eq
    rw [plus_nat _ _ (by omega), ee]
  · omega
  · omega
  · apply BitVec.eq_of_toNat_eq
    rw [plus_nat _ _ (by omega), en']
  · rw [diff_nat _ _ (by omega), ← en', Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (show 0 < width α by omega)]
  · rw [diff_nat _ _ (by omega), eb, ee]
    rcases hw with hw|hw <;> rw [hw] <;> omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, diff_nat _ _ (by omega),
      BitVec.mul_comm, mul_nat h (by rw [Nat.mul_add] at ee; omega), ee, Nat.mul_add]
    omega
  · rw [Nat.mul_comm]; omega
  · unfold n
    rcases hw with hw|hw <;> rw [hw] at hu ⊢ <;> omega
  · rcases hw with hw|hw <;> rw [hw] at ee ⊢ <;> omega

theorem layout (g : good_dimindex α) (x y z : word α) (m : Nat)
    (ax : byte_aligned x) (az : byte_aligned z)
    (hls : word_ls x z)
    (hgap : word_ls (word_mul (n2w 1024) bytes_in_word) (word_sub z x))
    (hm : 255 ≤ m) : ∃ h n, Layout x z (rounded x (clipped x (choicePtr x y z) m)) m h n := by
  obtain ⟨hw,hp,hl,_⟩ := sizes g
  have gap : x.toNat + width α * 1024 ≤ z.toNat := by
    change (n2w 1024 * (bw : word α)).toNat ≤ (z - x).toNat at hgap
    rw [BitVec.mul_comm, mul_nat _ (by omega), diff_nat _ _ hls] at hgap
    omega
  obtain ⟨a,b⟩ := chosen_bounds g x y z gap
  obtain ⟨lo,hi,bd⟩ := clipped_bounds g x _ z m hm a b
  generalize clipped x (choicePtr x y z) m = v at *
  let h := (v.toNat - x.toNat) / (width α * 2)
  have he : (rounded x v).toNat = x.toNat + width α * (h+h) := by
    have ht := move_nat g (v - x) (sh α + 1) (sh α + 1) (Nat.le_refl _)
    rw [Nat.pow_succ, hp, diff_nat _ _ (by omega)] at ht
    have lt : v.toNat < dimword α := v.isLt
    unfold rounded h
    rw [BitVec.add_comm, BitVec.toNat_add_of_lt, ht]
    · rw [Nat.mul_comm _ (width α * 2), Nat.mul_assoc, Nat.two_mul]
    · rw [ht]; change _ < dimword α
      rcases hw with hw|hw <;> rw [hw] at lo ⊢ <;> omega
  refine ⟨h, layout_of_end g _ _ _ m h ax az he ?_ ?_ ?_⟩
  all_goals unfold h at *
  all_goals rcases hw with hw|hw <;> rw [hw] at he lo hi bd ⊢ <;> omega

theorem chosen_good (g : good_dimindex α) (x y z : word α) (m : Nat)
    (ha : word_ls (word_add x (word_mul (n2w max_stack_alloc) bytes_in_word)) y)
    (hb : word_ls y (word_sub z (word_mul (n2w max_stack_alloc) bytes_in_word)))
    (hc : w2n (word_add (word_mul (word_2comp (n2w 1)) x) y) ≤ m * w2n (bytes_in_word : word α))
    (hd : w2n (bytes_in_word : word α) * m < dimword α) :
    atWord (rounded x (clipped x (choicePtr x y z) m)) 48 =
    word_add (word_add
      (word_lsl (word_lsr (word_add y (word_mul (word_2comp (n2w 1)) x)) (sh α+1)) (sh α+1)) x)
      (word_mul bytes_in_word (n2w (LENGTH store_list))) := by
  have h := bytes_nat g
  change w2n (bytes_in_word : word α) = width α at h
  rw [sub_eq, h, Nat.mul_comm] at hc
  rw [h] at hd
  unfold word_mul at ha hb
  rw [BitVec.mul_comm] at ha hb
  have he : ¬ word_lo (cap α m) (y-x) := by
    unfold word_lo w2n
    rw [cap_nat g]
    rw [Nat.min_eq_left (show width α * m ≤ dimword α - 1 by omega)]
    exact Nat.not_lt_of_ge hc
  unfold choicePtr
  rw [if_pos (show word_ls (atWord x 255) y ∧ word_ls y (z - bw * n2w 255) from ⟨ha,hb⟩)]
  unfold clipped
  rw [if_neg he]
  have e : word_add y (word_mul (word_2comp (n2w 1)) x) = y-x :=
    (BitVec.add_comm _ _).trans (sub_eq x y)
  rw [e]
  rfl

theorem width_data (aw : arch_width) (hw : arch_width_bits aw = dimindex α) :
    arch_bytes aw = width α ∧ arch_shift aw = sh α := by
  unfold width sh
  rw [← hw]
  cases aw <;> decide

end Aux.M20PartJ
