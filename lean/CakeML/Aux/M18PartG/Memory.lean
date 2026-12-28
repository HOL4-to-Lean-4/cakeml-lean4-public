import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProofDefs
import CakeML.Aux.PartA.Basic

namespace Aux.M18PartG
open HOL gc_shared data_to_word_memoryProof

variable {α β : Type}

theorem split_cons_tail {x : heap_element α β} {xs p q : List (heap_element α β)}
    {n : Nat} (hn : n ≠ 0) (h : heap_split n (x :: xs) = some (p, q)) :
    el_length x ≤ n ∧ ∃ ps, p = x :: ps ∧ heap_split (n - el_length x) xs = some (ps, q) := by
  rw [heap_split, if_neg hn] at h
  split at h
  · contradiction
  next ge =>
    refine ⟨Nat.le_of_not_lt ge, ?_⟩
    split at h
    · contradiction
    next ps qs eq =>
      cases h
      exact ⟨ps, rfl, eq⟩

theorem replace_ref_suffix {x y : heap_element α (tag × β)}
    (hy : isRef y) (a b : List (heap_element α (tag × β))) :
    EVERY isRef (a ++ x :: b) → EVERY isRef (a ++ y :: b) := by
  induction a with
  | nil => exact fun h => ⟨hy, h.2⟩
  | cons _ _ ih => exact fun h => ⟨h.1, ih h.2⟩

-- A split at or before the start of the references keeps the same prefix.
theorem replace_ref_split {x y : heap_element α (tag × β)}
    (hx : isRef x) (hy : isRef y) (a b : List (heap_element α (tag × β)))
    {r n : Nat} {u v p q : List (heap_element α (tag × β))}
    (hr : heap_split r (a ++ x :: b) = some (u, v)) (hu : EVERY (fun z => ¬ isRef z) u)
    (hn : n ≤ r) (hp : heap_split n (a ++ x :: b) = some (p, q)) :
    ∃ q', heap_split n (a ++ y :: b) = some (p, q') ∧ (EVERY isRef q → EVERY isRef q') := by
  induction a generalizing r n u p with
  | nil =>
    have hzero : r = 0 := by
      apply Classical.byContradiction
      intro h
      obtain ⟨_, ps, rfl, _⟩ := split_cons_tail h hr
      exact hu.1 hx
    have : n = 0 := by omega
    subst n
    simp [heap_split] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨y :: b, by simp [heap_split], fun h => ⟨hy, h.2⟩⟩
  | cons z zs ih =>
    by_cases h : n = 0
    · subst n
      simp [heap_split] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact ⟨(z :: zs) ++ y :: b, by simp [heap_split], replace_ref_suffix hy (z :: zs) b⟩
    obtain ⟨_, us, rfl, hr'⟩ := split_cons_tail (by omega : r ≠ 0) hr
    obtain ⟨hz, ps, rfl, hp'⟩ := split_cons_tail h hp
    obtain ⟨q', hs, hq⟩ := ih hr' hu.2 (Nat.sub_le_sub_right hn _) hp'
    exact ⟨q', by simp [heap_split, h, Nat.not_lt.mpr hz, hs], hq⟩

theorem replace_ref_state {x y : heap_element α (tag × β)}
    (hx : isRef x) (hy : isRef y) (a b : List (heap_element α (tag × β)))
    {r n : Nat} (le : n ≤ r) {g : gc_combined.gen_state}
    (hg : gen_state_ok n r (a ++ x :: b) g)
    (hs : ∃ u v, heap_split r (a ++ x :: b) = some (u, v) ∧
      EVERY (fun z => ¬ isRef z) u ∧ EVERY isRef v) :
    gen_state_ok n r (a ++ y :: b) g ∧
    ∃ u v, heap_split r (a ++ y :: b) = some (u, v) ∧
      EVERY (fun z => ¬ isRef z) u ∧ EVERY isRef v := by
  obtain ⟨u, v, hr, hu, hv⟩ := hs
  obtain ⟨v', hs', hv'⟩ := replace_ref_split hx hy a b hr hu (Nat.le_refl _) hr
  refine ⟨?_, u, v', hs', hu, hv' hv⟩
  cases g with
  | GenState _ starts =>
    rw [gen_state_ok] at hg ⊢
    refine ⟨hg.1, ?_⟩
    induction starts with
    | nil => trivial
    | cons s ss ih =>
      obtain ⟨⟨hle, hss⟩, hgo⟩ := hg
      rw [EVERY] at hgo ⊢
      obtain ⟨⟨p, q, hp, ok⟩, rest⟩ := hgo
      obtain ⟨q', hp', _⟩ := replace_ref_split hx hy a b hr hu (Nat.le_trans hle le) hp
      exact ⟨⟨p, q', hp', ok⟩, ih ⟨hss, rest⟩⟩

open dataSem (v)
open wordSem (word_loc Word)
open backend_common (is_exn_tag)
open data_to_word (config)
open bvlSem (ref)
open Classical

theorem addr_bit (c : config) (n : Nat) (w : word α) (hd : 0 < dimindex α) :
    word_bit 0 (get_addr c n (Word w)) := by
  simp [word_bit, fcp_index, hd, get_addr, get_lowerbits, word_or, n2w,
    BitVec.getLsbD_or, BitVec.getLsbD_ofNat]

theorem block_form {c : config} {stamp t : Nat} {xs : List v} {refs : spt (ref v)}
    {x : heap_address (word_loc α)} {f tf : fmap Nat Nat}
    {heap : List (heap_element (word_loc α) (tag × List (word_loc α)))} {w : word α}
    (hd : 0 < dimindex α) (h : v_inv c (.Block stamp t xs) refs (x, f, tf, heap))
    (hw : word_addr c x = Word w) :
    if xs = [] ∧ ¬is_exn_tag t then w = word_and (BlockNil t) (word_1comp (n2w 1))
    else word_bit 0 w := by
  rw [v_inv] at h
  cases h 0 with
  | rule8 =>
    rename_i hi
    rw [if_pos ⟨hi.1, hi.2.1⟩]
    rw [word_addr] at hw
    exact (word_loc.Word.inj hw).symm
  | rule9 =>
    rename_i hi
    rw [if_neg (fun hh => hh.2 hi.1)]
    rw [word_addr] at hw
    rw [← word_loc.Word.inj hw]
    exact addr_bit _ _ _ hd
  | rule10 =>
    have hi : xs ≠ [] := by assumption
    rw [if_neg (fun hh => hi hh.1)]
    rw [word_addr] at hw
    rw [← word_loc.Word.inj hw]
    exact addr_bit _ _ _ hd

theorem test_ge_sub_mod (x i j : Nat) :
    (x - x % 2 ^ i).testBit j = (decide (i ≤ j) && x.testBit j) := by
  have e : x - x % 2 ^ i = x / 2 ^ i * 2 ^ i := by
    rw [Nat.mul_comm]
    have := Nat.mod_add_div x (2 ^ i)
    omega
  rw [e, Nat.testBit_mul_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  by_cases h : i ≤ j
  · simp [h, Nat.add_sub_of_le h]
  · simp [h]

theorem slice_bit (w : word α) (l h j : Nat) (hl : l ≤ h) (hj : j < dimindex α) :
    (word_slice_alt h l w).getLsbD j =
      (decide (l ≤ j) && (decide (j < h) && w.getLsbD j)) := by
  unfold word_slice_alt MOD_2EXP n2w
  rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and,
    ← Nat.mod_mod_of_dvd (w2n w) (Nat.pow_dvd_pow 2 hl), test_ge_sub_mod,
    Nat.testBit_mod_two_pow]
  rfl

theorem high_slice_bit (w : word α) (l j : Nat) (hj : j < dimindex α) :
    (word_slice_alt (dimindex α) l w).getLsbD j = (decide (l ≤ j) && w.getLsbD j) := by
  by_cases h : l ≤ dimindex α
  · rw [slice_bit w l _ j h hj, decide_eq_true hj, Bool.true_and]
  have hw : w2n w < 2 ^ dimindex α := w.isLt
  have hl := Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_ge h))
  simp [word_slice_alt, MOD_2EXP, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hl, n2w,
    show ¬ l ≤ j by omega]

theorem byte_shift_bit (b : word8) (i j : Nat) (hj : j < dimindex α) :
    ((w2w b : word α) <<< i).getLsbD j =
      if i ≤ j ∧ j < i + 8 then b.getLsbD (j - i) else false := by
  rw [BitVec.getLsbD_shiftLeft, w2w, n2w, BitVec.getLsbD_ofNat]
  by_cases h : j < i
  · simp [h, Nat.not_le_of_lt h]
  have hd : j - i < dimindex α := by omega
  simp only [decide_eq_true hj, decide_eq_false h, decide_eq_true hd, Bool.not_false,
    Bool.true_and]
  split
  · rfl
  · have hb : w2n b < 2 ^ dimindex (Fin 8) := b.isLt
    rw [_root_.Aux.dimindex_8] at hb
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))

theorem set_bit (a : word α) (b : word8) (w : word α) (be : Prop) (j : Nat)
    (hj : j < dimindex α) :
    (set_byte a b w be).getLsbD j =
      if byte_index a be ≤ j ∧ j < byte_index a be + 8
      then b.getLsbD (j - byte_index a be) else w.getLsbD j := by
  simp only [set_byte, BitVec.getLsbD_or, high_slice_bit _ _ _ hj,
    byte_shift_bit _ _ _ hj, slice_bit _ _ _ _ (Nat.zero_le _) hj]
  by_cases h : j < byte_index a be
  · simp [h, Nat.not_le_of_lt h, show ¬ byte_index a be + 8 ≤ j by omega]
  by_cases h' : j < byte_index a be + 8
  · simp [h, h', Nat.le_of_not_lt h, Nat.not_le_of_lt h']
  · simp [h, h', Nat.le_of_not_lt h']

theorem xor_set (a : word α) (x y : word8) (u v : word α) (be : Prop) :
    word_xor (set_byte a x u be) (set_byte a y v be) =
    set_byte a (word_xor x y) (word_xor u v) be := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [word_xor, BitVec.getLsbD_xor, set_bit _ _ _ _ j hj]
  split <;> rfl

open semanticPrimitives (xor_bytes)

theorem xor_cons {x y : word8} {xs ys zs : List word8}
    (h : xor_bytes (x :: xs) (y :: ys) = some zs) :
    ∃ rest, xor_bytes xs ys = some rest ∧ zs = word_xor x y :: rest := by
  rw [xor_bytes] at h
  split at h
  · contradiction
  next rest eq => exact ⟨rest, eq, (Option.some.inj h).symm⟩

theorem xor_length_le {xs ys zs : List word8} (h : xor_bytes xs ys = some zs) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys zs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨_, ht, _⟩ := xor_cons h
      exact Nat.succ_le_succ (ih ht)

theorem xor_drop (k : Nat) {xs ys zs : List word8} (h : xor_bytes xs ys = some zs) :
    xor_bytes (DROP k xs) (DROP k ys) = some (DROP k zs) := by
  induction k generalizing xs ys zs with
  | zero => simpa [DROP] using h
  | succ k ih =>
    cases xs with
    | nil =>
      rw [xor_bytes] at h
      cases h
      simp [DROP, xor_bytes]
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨rest, ht, rfl⟩ := xor_cons h
        simpa only [DROP, List.drop_succ_cons] using ih ht

theorem xor_pack (be : Prop) (k : Nat) (a : word α) {xs ys zs : List word8}
    (h : xor_bytes xs ys = some zs) :
    word_xor (bytes_to_word k a xs (n2w 0) be) (bytes_to_word k a ys (n2w 0) be) =
      bytes_to_word k a zs (n2w 0) be := by
  induction k generalizing xs ys zs a with
  | zero => exact BitVec.zero_xor
  | succ k ih =>
    cases xs with
    | nil =>
      rw [xor_bytes] at h
      cases h
      exact BitVec.zero_xor
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨rest, ht, rfl⟩ := xor_cons h
        rw [bytes_to_word, bytes_to_word, bytes_to_word, xor_set, ih _ ht]

theorem xor_write (be : Prop) {as bs : List (word α)} {xs ys zs : List word8}
    (h : xor_bytes xs ys = some zs) (ha : EVERY (fun w => w = n2w 0) as)
    (hb : EVERY (fun w => w = n2w 0) bs)
    (space : xs.length ≤ dimindex α / 8 * as.length) (le : as.length ≤ bs.length) :
    xor_words (write_bytes xs as be) (write_bytes ys bs be) =
      some (write_bytes zs bs be) := by
  induction as generalizing bs xs ys zs with
  | nil =>
    simp at space
    subst xs
    rw [xor_bytes] at h
    cases h
    rfl
  | cons a as ih =>
    cases bs with
    | nil => simp at le
    | cons b bs =>
      rw [EVERY] at ha hb
      obtain ⟨rfl, ha'⟩ := ha
      obtain ⟨rfl, hb'⟩ := hb
      simp only [List.length_cons, Nat.succ_le_succ_iff] at le
      rw [List.length_cons, Nat.mul_succ] at space
      have tail := ih (xor_drop (dimindex α / 8) h) ha' hb'
        (by simp only [DROP, List.length_drop]; omega) le
      rw [write_bytes, write_bytes, write_bytes, xor_words, tail]
      simp only [xor_pack be _ _ h]

end Aux.M18PartG
