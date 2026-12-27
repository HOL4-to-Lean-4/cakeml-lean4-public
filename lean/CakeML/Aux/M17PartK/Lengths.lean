import CakeML.Aux.M17PartK.Padding
import CakeML.Compiler.Backend.Semantics.LabProps

namespace Aux.M17PartK
open HOL labLang labSem lab_to_target

variable (f : line → Nat)
  (hf : ∀ l, sec_length [l] 0 = f l)
  (P : List line → Prop)
  (hp : ∀ ls, P ls = (∀ n, (n < LENGTH ls ∧ ∀ m, m ≤ n → is_Label (EL m ls)) →
    ∀ m, m ≤ n → f (EL m ls) = 0))

include hf in
theorem section_size (ls : List line) (p : Nat) :
    sec_length ls p = SUM (MAP f ls) + p := by
  induction ls generalizing p with
  | nil => simp [SUM, MAP, sec_length]
  | cons l ls ih =>
    have h := hf l
    cases l <;> simp [sec_length, MAP, SUM, ih, ← h, Nat.add_comm, Nat.add_assoc]

include hf in
theorem update_end (xs acc : List line) (p : Nat) :
    (lines_upd_lab_len p xs acc).2 + SUM (MAP f acc) =
      p + SUM (MAP f (lines_upd_lab_len p xs acc).1) := by
  induction xs generalizing p acc with
  | nil => rw [lines_upd_lab_len]; exact congrArg (p + ·) (sum_map_reverse f acc).symm
  | cons x xs ih =>
    have hh (y : line) (n : Nat) (h : f y = n) :
        (lines_upd_lab_len (p+n) xs (y :: acc)).2 + SUM (MAP f acc) =
          p + SUM (MAP f (lines_upd_lab_len (p+n) xs (y :: acc)).1) := by
      have e := ih (y :: acc) (p+n)
      simp only [MAP, List.map_cons, SUM, h] at e ⊢
      omega
    cases x <;> rw [lines_upd_lab_len] <;> apply hh <;> rw [← hf] <;> simp [sec_length]

include hf in
theorem add_size (nop : List word8) (xs : List line) (h : ¬ EVERY is_Label xs) :
    SUM (MAP f (add_nop nop xs)) = SUM (MAP f xs) + 1 := by
  induction xs with
  | nil => exact False.elim (h True.intro)
  | cons l xs ih =>
    cases l with
    | Label =>
      have e := ih (fun hx => h ⟨True.intro, hx⟩)
      simp only [MAP, add_nop, List.map_cons, SUM] at e ⊢
      rw [e, Nat.add_assoc]
    | _ =>
      simp only [MAP, add_nop, List.map_cons, SUM, ← hf, sec_length, Nat.zero_add]
      omega

include hp in
theorem prefix_cons (l : line) (ls : List line) :
    P (l :: ls) = (is_Label l → f l = 0 ∧ P ls) := by
  rw [hp, hp]
  apply propext
  constructor
  · intro h hl
    refine ⟨h 0 ⟨by simp [LENGTH], ?_⟩ 0 (by omega), ?_⟩
    · intro m hm
      obtain rfl : m = 0 := by omega
      exact hl
    · rintro n ⟨hn, hk⟩ m hm
      refine h (n+1) ⟨Nat.succ_lt_succ hn, ?_⟩ (m+1) (Nat.succ_le_succ hm)
      rintro (_ | i) hi
      · exact hl
      · exact hk i (Nat.le_of_succ_le_succ hi)
  · rintro h n ⟨hn, hk⟩ m hm
    obtain ⟨h0, ht⟩ := h (hk 0 (Nat.zero_le _))
    cases m with
    | zero => exact h0
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        exact ht n ⟨Nat.lt_of_succ_lt_succ hn, fun i hi => hk _ (Nat.succ_le_succ hi)⟩ m
          (Nat.le_of_succ_le_succ hm)

theorem add_retains_instruction (nop : List word8) (xs : List line)
    (h : ¬ EVERY is_Label xs) : ¬ EVERY is_Label (add_nop nop xs) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    cases x <;> simp [add_nop, EVERY, is_Label] at h ⊢
    exact ih h

include hf hp in
theorem pad_size (nop : List word8) (xs acc : List line)
    (h : ∀ i j n, Label i j n ∈ xs → n ≤ 1)
    (hz : EVERY is_Label acc → P xs) :
    SUM (MAP f (pad_section nop xs acc)) = SUM (MAP f xs) + SUM (MAP f acc) := by
  induction xs generalizing acc with
  | nil => simpa [pad_section, SUM, MAP] using sum_map_reverse f acc
  | cons l ls ih =>
    have ht := fun i j n (hm : Label i j n ∈ ls) => h i j n (List.mem_cons_of_mem _ hm)
    cases l with
    | Label i j n =>
      have hpre (ha : EVERY is_Label acc) : n = 0 ∧ P ls := by
        have e := hz ha
        rw [prefix_cons f P hp] at e
        simpa [← hf, sec_length] using e True.intro
      rw [pad_section]
      by_cases hn : n = 0
      · rw [if_pos hn, ih _ ht (by simp only [EVERY]; exact fun ha => (hpre ha.2).2)]
        simp [MAP, SUM, ← hf, sec_length, hn]
      · have ha : ¬ EVERY is_Label acc := fun he => hn (hpre he).1
        have h1 : n = 1 := by have := h i j n (by simp); omega
        have hna := add_retains_instruction nop acc ha
        rw [if_neg hn, ih _ ht (by simp only [EVERY]; exact fun he => False.elim (hna he.2))]
        have e := add_size f hf nop acc ha
        simp only [MAP, List.map_cons, SUM, ← hf, sec_length, Nat.zero_add] at e ⊢
        omega
    | _ =>
      rw [pad_section, ih _ ht (by simp [EVERY, is_Label])]
      simp [MAP, SUM, ← hf, sec_length, Nat.add_assoc, Nat.add_left_comm]

theorem push_line (L : Nat → List line → Prop) (R : Nat → line → Prop)
    (nil : ∀ p, L p [])
    (cons : ∀ p x xs, L p (x :: xs) = (R p x ∧ L (p + labProps.line_length x) xs))
    (size : ∀ p x, R p x → labProps.line_length x = f x)
    (p : Nat) (xs : List line) (y : line) (hx : L p (REVERSE xs))
    (hy : R (p + SUM (MAP f xs)) y) : L p (REVERSE (y :: xs)) := by
  have append (ls : List line) (q : Nat) (hl : L q ls)
      (hr : R (q + SUM (MAP f ls)) y) : L q (ls ++ [y]) := by
    induction ls generalizing q with
    | nil =>
      rw [List.nil_append, cons]
      exact ⟨by simpa [MAP, SUM] using hr, nil _⟩
    | cons l ls ih =>
      rw [cons] at hl
      rw [List.cons_append, cons, size _ _ hl.1]
      rw [size _ _ hl.1] at hl
      refine ⟨hl.1, ih _ hl.2 ?_⟩
      simpa [MAP, SUM, Nat.add_assoc] using hr
  rw [REVERSE, List.reverse_cons]
  exact append (REVERSE xs) p hx (by rw [sum_map_reverse]; exact hy)

end Aux.M17PartK
