/-
  Auxiliary lemmas (part A) about `HOL.spt` (sptree): lookup, insert, domain, ...
-/
import CakeML.Aux.PartA.Basic
open Classical
set_option linter.unusedSimpArgs false

namespace Aux
open HOL sptree

theorem key_cases (k : Nat) : k = 0 ∨ (∃ m, k = 2 * m + 1) ∨ (∃ m, k = 2 * m + 2) := by
  by_cases h0 : k = 0
  · exact Or.inl h0
  · by_cases h2 : k % 2 = 0
    · exact Or.inr (Or.inr ⟨(k - 1) / 2, by omega⟩)
    · exact Or.inr (Or.inl ⟨(k - 1) / 2, by omega⟩)

theorem k_odd_inj (a b : Nat) : (2 * a + 1 = 2 * b + 1) ↔ a = b := ⟨fun h => by omega, fun h => by omega⟩
theorem k_even_inj (a b : Nat) : (2 * a + 2 = 2 * b + 2) ↔ a = b := ⟨fun h => by omega, fun h => by omega⟩
theorem k_odd_even (a b : Nat) : (2 * a + 1 = 2 * b + 2) ↔ False := ⟨fun h => by omega, False.elim⟩
theorem k_even_odd (a b : Nat) : (2 * a + 2 = 2 * b + 1) ↔ False := ⟨fun h => by omega, False.elim⟩
theorem k_zero_odd (b : Nat) : (0 = 2 * b + 1) ↔ False := ⟨fun h => by omega, False.elim⟩
theorem k_zero_even (b : Nat) : (0 = 2 * b + 2) ↔ False := ⟨fun h => by omega, False.elim⟩
theorem k_odd_zero (b : Nat) : (2 * b + 1 = 0) ↔ False := ⟨fun h => by omega, False.elim⟩
theorem k_even_zero (b : Nat) : (2 * b + 2 = 0) ↔ False := ⟨fun h => by omega, False.elim⟩

theorem image_even_even (s : set Nat) (j : Nat) : IMAGE (fun n => 2 * n + 2) s (2 * j + 2) ↔ s j := by
  constructor
  · rintro ⟨x, hx, hs⟩; simp only at hx; have : j = x := by omega
    subst this; exact hs
  · intro h; exact ⟨j, rfl, h⟩
theorem image_even_odd (s : set Nat) (j : Nat) : IMAGE (fun n => 2 * n + 2) s (2 * j + 1) ↔ False := by
  constructor
  · rintro ⟨x, hx, _⟩; simp only at hx; omega
  · exact False.elim
theorem image_even_zero (s : set Nat) : IMAGE (fun n => 2 * n + 2) s 0 ↔ False := by
  constructor
  · rintro ⟨x, hx, _⟩; simp only at hx; omega
  · exact False.elim
theorem image_odd_odd (s : set Nat) (j : Nat) : IMAGE (fun n => 2 * n + 1) s (2 * j + 1) ↔ s j := by
  constructor
  · rintro ⟨x, hx, hs⟩; simp only at hx; have : j = x := by omega
    subst this; exact hs
  · intro h; exact ⟨j, rfl, h⟩
theorem image_odd_even (s : set Nat) (j : Nat) : IMAGE (fun n => 2 * n + 1) s (2 * j + 2) ↔ False := by
  constructor
  · rintro ⟨x, hx, _⟩; simp only at hx; omega
  · exact False.elim
theorem image_odd_zero (s : set Nat) : IMAGE (fun n => 2 * n + 1) s 0 ↔ False := by
  constructor
  · rintro ⟨x, hx, _⟩; simp only at hx; omega
  · exact False.elim

section
variable {α : Type}

theorem lookup_LN (k : Nat) : lookup k (LN : spt α) = none := by simp [lookup]
theorem lookup_LS_zero (a : α) : lookup 0 (LS a) = some a := by simp [lookup]
theorem lookup_LS_odd (j : Nat) (a : α) : lookup (2 * j + 1) (LS a) = none := by simp [lookup]
theorem lookup_LS_even (j : Nat) (a : α) : lookup (2 * j + 2) (LS a) = none := by simp [lookup]
theorem lookup_BN_zero (t1 t2 : spt α) : lookup 0 (BN t1 t2) = none := by simp [lookup]
theorem lookup_BN_odd (j : Nat) (t1 t2 : spt α) : lookup (2 * j + 1) (BN t1 t2) = lookup j t2 := by
  have h2 : ¬ EVEN (2 * j + 1) := by rw [EVEN_iff]; omega
  have h3 : (2 * j + 1 - 1) / 2 = j := by omega
  simp only [lookup, h2, h3, ↓reduceIte, k_odd_zero]
theorem lookup_BN_even (j : Nat) (t1 t2 : spt α) : lookup (2 * j + 2) (BN t1 t2) = lookup j t1 := by
  have h2 : EVEN (2 * j + 2) := by rw [EVEN_iff]; omega
  have h3 : (2 * j + 2 - 1) / 2 = j := by omega
  simp only [lookup, h2, h3, ↓reduceIte, k_even_zero]
theorem lookup_BS_zero (t1 : spt α) (a : α) (t2 : spt α) : lookup 0 (BS t1 a t2) = some a := by simp [lookup]
theorem lookup_BS_odd (j : Nat) (t1 : spt α) (a : α) (t2 : spt α) :
    lookup (2 * j + 1) (BS t1 a t2) = lookup j t2 := by
  have h2 : ¬ EVEN (2 * j + 1) := by rw [EVEN_iff]; omega
  have h3 : (2 * j + 1 - 1) / 2 = j := by omega
  simp only [lookup, h2, h3, ↓reduceIte, k_odd_zero]
theorem lookup_BS_even (j : Nat) (t1 : spt α) (a : α) (t2 : spt α) :
    lookup (2 * j + 2) (BS t1 a t2) = lookup j t1 := by
  have h2 : EVEN (2 * j + 2) := by rw [EVEN_iff]; omega
  have h3 : (2 * j + 2 - 1) / 2 = j := by omega
  simp only [lookup, h2, h3, ↓reduceIte, k_even_zero]

theorem insert_zero (a : α) (t : spt α) : insert 0 a t =
    match t with
    | LN => LS a
    | LS _ => LS a
    | BN t1 t2 => BS t1 a t2
    | BS t1 _ t2 => BS t1 a t2 := by
  rw [insert.eq_def]; cases t <;> simp

theorem insert_odd (m : Nat) (a : α) (t : spt α) : insert (2 * m + 1) a t =
    match t with
    | LN => BN LN (insert m a LN)
    | LS a' => BS LN a' (insert m a LN)
    | BN t1 t2 => BN t1 (insert m a t2)
    | BS t1 a' t2 => BS t1 a' (insert m a t2) := by
  rw [insert.eq_def]
  have h1 : (2 * m + 1 = 0) = False := eq_false (by omega)
  have h2 : EVEN (2 * m + 1) = False := eq_false (by rw [EVEN_iff]; omega)
  have h3 : (2 * m + 1 - 1) / 2 = m := by omega
  rw [h3]; cases t <;> simp only [h1, h2, ↓reduceIte]

theorem insert_even (m : Nat) (a : α) (t : spt α) : insert (2 * m + 2) a t =
    match t with
    | LN => BN (insert m a LN) LN
    | LS a' => BS (insert m a LN) a' LN
    | BN t1 t2 => BN (insert m a t1) t2
    | BS t1 a' t2 => BS (insert m a t1) a' t2 := by
  rw [insert.eq_def]
  have h1 : (2 * m + 2 = 0) = False := eq_false (by omega)
  have h2 : EVEN (2 * m + 2) = True := eq_true (by rw [EVEN_iff]; omega)
  have h3 : (2 * m + 2 - 1) / 2 = m := by omega
  rw [h3]; cases t <;> simp only [h1, h2, ↓reduceIte]

theorem lookup_insert (a : α) (k' : Nat) (t : spt α) (k : Nat) :
    lookup k (insert k' a t) = if k = k' then some a else lookup k t := by
  rcases key_cases k' with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
  rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
  cases t <;>
  simp only [insert_zero, insert_odd, insert_even, lookup_LN, lookup_LS_zero, lookup_LS_odd,
    lookup_LS_even, lookup_BN_zero, lookup_BN_odd, lookup_BN_even, lookup_BS_zero, lookup_BS_odd,
    lookup_BS_even, k_odd_inj, k_even_inj, k_odd_even, k_even_odd, k_zero_odd, k_zero_even,
    k_odd_zero, k_even_zero, ↓reduceIte] <;>
  (try rw [lookup_insert a m]) <;>
  simp [lookup_LN]
termination_by k'
decreasing_by all_goals omega

theorem lookup_insert_same (a : α) (k : Nat) (t : spt α) : lookup k (insert k a t) = some a := by
  simp [lookup_insert]

theorem lookup_insert_ne (a : α) (k k' : Nat) (t : spt α) (h : k ≠ k') :
    lookup k (insert k' a t) = lookup k t := by
  simp [lookup_insert, h]

theorem domain_iff (t : spt α) (k : Nat) : domain t k ↔ ∃ v, lookup k t = some v := by
  induction t generalizing k with
  | LN => simp [domain, lookup_LN, EMPTY]
  | LS a => cases k <;> simp [domain, lookup, INSERT, EMPTY]
  | BN t1 t2 ih1 ih2 =>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [domain, UNION, image_even_even, image_even_odd, image_even_zero, image_odd_odd,
      image_odd_even, image_odd_zero, lookup_BN_zero, lookup_BN_odd, lookup_BN_even, ih1, ih2] <;> simp
  | BS t1 a t2 ih1 ih2 =>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [domain, UNION, INSERT, EMPTY, image_even_even, image_even_odd, image_even_zero, image_odd_odd,
      image_odd_even, image_odd_zero, lookup_BS_zero, lookup_BS_odd, lookup_BS_even, ih1, ih2,
      k_odd_zero, k_even_zero] <;> simp

theorem mem_domain (t : spt α) (k : Nat) : k ∈ domain t ↔ ∃ v, lookup k t = some v := domain_iff t k

theorem forall_key (P : Nat → Prop) : (∀ k, P k) ↔ P 0 ∧ (∀ j, P (2 * j + 1)) ∧ (∀ j, P (2 * j + 2)) := by
  constructor
  · intro h; exact ⟨h 0, fun j => h _, fun j => h _⟩
  · rintro ⟨h0, h1, h2⟩ k
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact h0
    · exact h1 j
    · exact h2 j

theorem match_some_none (o : Option α) : (match o with | some v => some v | none => none) = o := by
  cases o <;> rfl

theorem match_none_none {β : Type} (o : Option β) : (match o with | some _ => (none : Option α) | none => none) = none := by
  cases o <;> rfl

theorem lookup_mk_BN (k : Nat) (a b : spt α) : lookup k (mk_BN a b) = lookup k (BN a b) := by
  cases a <;> cases b <;> simp only [mk_BN]
  rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [lookup_LN, lookup_BN_zero, lookup_BN_odd, lookup_BN_even]

theorem lookup_mk_BS (k : Nat) (a : spt α) (x : α) (b : spt α) : lookup k (mk_BS a x b) = lookup k (BS a x b) := by
  cases a <;> cases b <;> simp only [mk_BS]
  rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even, lookup_BS_zero, lookup_BS_odd,
      lookup_BS_even]

theorem mk_BN_eq_LN (a b : spt α) : mk_BN a b = LN ↔ a = LN ∧ b = LN := by
  cases a <;> cases b <;> simp [mk_BN]

theorem mk_BS_ne_LN (a : spt α) (x : α) (b : spt α) : mk_BS a x b ≠ LN := by
  cases a <;> cases b <;> simp [mk_BS]

theorem lookup_union (t1 t2 : spt α) (k : Nat) :
    lookup k (union t1 t2) = match lookup k t1 with | some v => some v | none => lookup k t2 := by
  induction t1 generalizing t2 k with
  | LN => simp [union, lookup_LN]
  | LS a =>
    cases t2 <;> simp only [union] <;>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even, lookup_BN_zero, lookup_BN_odd,
      lookup_BN_even, lookup_BS_zero, lookup_BS_odd, lookup_BS_even]
  | BN a b iha ihb =>
    cases t2 <;> simp only [union] <;>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even, lookup_BN_zero, lookup_BN_odd,
      lookup_BN_even, lookup_BS_zero, lookup_BS_odd, lookup_BS_even, iha, ihb, match_some_none]
  | BS a x b iha ihb =>
    cases t2 <;> simp only [union] <;>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even, lookup_BN_zero, lookup_BN_odd,
      lookup_BN_even, lookup_BS_zero, lookup_BS_odd, lookup_BS_even, iha, ihb, match_some_none]

theorem lookup_inter {β : Type} (t1 : spt α) (t2 : spt β) (k : Nat) :
    lookup k (inter t1 t2) = match lookup k t2 with | some _ => lookup k t1 | none => none := by
  induction t1 generalizing t2 k with
  | LN => cases h : lookup k t2 <;> simp [inter, lookup_LN]
  | LS a =>
    cases t2 <;> simp only [inter] <;>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even, lookup_BN_zero, lookup_BN_odd,
      lookup_BN_even, lookup_BS_zero, lookup_BS_odd, lookup_BS_even, match_none_none]
  | BN a b iha ihb =>
    cases t2 <;> simp only [inter, lookup_mk_BN] <;>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even, lookup_BN_zero, lookup_BN_odd,
      lookup_BN_even, lookup_BS_zero, lookup_BS_odd, lookup_BS_even, iha, ihb]
  | BS a x b iha ihb =>
    cases t2 <;> simp only [inter, lookup_mk_BN, lookup_mk_BS] <;>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even, lookup_BN_zero, lookup_BN_odd,
      lookup_BN_even, lookup_BS_zero, lookup_BS_odd, lookup_BS_even, iha, ihb]

theorem inter_eq_LN {β : Type} (t1 : spt α) (t2 : spt β) :
    inter t1 t2 = LN ↔ ∀ k, lookup k t1 = none ∨ lookup k t2 = none := by
  induction t1 generalizing t2 with
  | LN => simp [inter, lookup_LN]
  | LS a =>
    cases t2 <;> simp only [inter] <;> rw [forall_key] <;>
    simp [lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even, lookup_BN_zero, lookup_BN_odd,
      lookup_BN_even, lookup_BS_zero, lookup_BS_odd, lookup_BS_even]
  | BN a b iha ihb =>
    cases t2 <;> simp only [inter, mk_BN_eq_LN] <;> rw [forall_key] <;>
    simp [lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even, lookup_BN_zero, lookup_BN_odd,
      lookup_BN_even, lookup_BS_zero, lookup_BS_odd, lookup_BS_even, iha, ihb] <;> exact and_comm
  | BS a x b iha ihb =>
    cases t2 <;> simp only [inter, mk_BN_eq_LN] <;> rw [forall_key] <;>
    simp [lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even, lookup_BN_zero, lookup_BN_odd,
      lookup_BN_even, lookup_BS_zero, lookup_BS_odd, lookup_BS_even, iha, ihb, mk_BS_ne_LN] <;> exact and_comm

theorem delete_zero (t : spt α) : delete 0 t =
    match t with
    | LN => LN
    | LS _ => LN
    | BN t1 t2 => BN t1 t2
    | BS t1 _ t2 => BN t1 t2 := by
  cases t <;> simp [delete]

theorem delete_odd (m : Nat) (t : spt α) : delete (2 * m + 1) t =
    match t with
    | LN => LN
    | LS a => LS a
    | BN t1 t2 => mk_BN t1 (delete m t2)
    | BS t1 a t2 => mk_BS t1 a (delete m t2) := by
  have h1 : (2 * m + 1 = 0) = False := eq_false (by omega)
  have h2 : EVEN (2 * m + 1) = False := eq_false (by rw [EVEN_iff]; omega)
  have h3 : (2 * m + 1 - 1) / 2 = m := by omega
  cases t <;> simp only [delete, h1, h2, h3, ↓reduceIte]

theorem delete_even (m : Nat) (t : spt α) : delete (2 * m + 2) t =
    match t with
    | LN => LN
    | LS a => LS a
    | BN t1 t2 => mk_BN (delete m t1) t2
    | BS t1 a t2 => mk_BS (delete m t1) a t2 := by
  have h1 : (2 * m + 2 = 0) = False := eq_false (by omega)
  have h2 : EVEN (2 * m + 2) = True := eq_true (by rw [EVEN_iff]; omega)
  have h3 : (2 * m + 2 - 1) / 2 = m := by omega
  cases t <;> simp only [delete, h1, h2, h3, ↓reduceIte]

theorem lookup_delete (t : spt α) (k' k : Nat) :
    lookup k (delete k' t) = if k = k' then none else lookup k t := by
  induction t generalizing k' k with
  | LN => simp [delete, lookup_LN]
  | LS a =>
    rcases key_cases k' with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [delete_zero, delete_odd, delete_even, lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even,
      k_odd_zero, k_even_zero, k_zero_odd, k_zero_even]
  | BN a b iha ihb =>
    rcases key_cases k' with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [delete_zero, delete_odd, delete_even, lookup_mk_BN, lookup_BN_zero, lookup_BN_odd,
      lookup_BN_even, iha, ihb, k_odd_inj, k_even_inj, k_odd_even, k_even_odd, k_zero_odd, k_zero_even,
      k_odd_zero, k_even_zero, ↓reduceIte] <;> simp
  | BS a x b iha ihb =>
    rcases key_cases k' with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [delete_zero, delete_odd, delete_even, lookup_mk_BS, lookup_BS_zero, lookup_BS_odd,
      lookup_BS_even, lookup_BN_zero, lookup_BN_odd, lookup_BN_even, iha, ihb, k_odd_inj, k_even_inj,
      k_odd_even, k_even_odd, k_zero_odd, k_zero_even, k_odd_zero, k_even_zero, ↓reduceIte] <;> simp

theorem size_insert (a : α) (k : Nat) (t : spt α) :
    size (insert k a t) = if lookup k t = none then size t + 1 else size t := by
  rcases key_cases k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
  cases t <;>
  simp only [insert_zero, insert_odd, insert_even, size, lookup_LN, lookup_LS_zero, lookup_LS_odd,
    lookup_LS_even, lookup_BN_zero, lookup_BN_odd, lookup_BN_even, lookup_BS_zero, lookup_BS_odd,
    lookup_BS_even, ↓reduceIte] <;>
  (try rw [size_insert a m]) <;>
  (try simp only [lookup_LN, size, ↓reduceIte]) <;>
  (try simp) <;>
  (try (split <;> (try simp_all) <;> omega))
termination_by k
decreasing_by all_goals omega

theorem lookup_fromAList (l : List (Nat × α)) (k : Nat) : lookup k (fromAList l) = ALOOKUP l k := by
  induction l with
  | nil => simp [fromAList, ALOOKUP, lookup_LN]
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    simp only [fromAList, ALOOKUP, lookup_insert, ih]
    by_cases h : k = x
    · subst h; simp
    · simp [h, Ne.symm h]

theorem lookup_map {β : Type} (f : α → β) (t : spt α) (k : Nat) : lookup k (map f t) = (lookup k t).map f := by
  induction t generalizing k with
  | LN => simp [map, lookup_LN]
  | LS a => rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [map, lookup_LS_zero, lookup_LS_odd, lookup_LS_even]
  | BN a b iha ihb => rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [map, lookup_BN_zero, lookup_BN_odd, lookup_BN_even, iha, ihb]
  | BS a x b iha ihb => rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [map, lookup_BS_zero, lookup_BS_odd, lookup_BS_even, iha, ihb]

theorem mem_toListA (acc : List α) (t : spt α) (v : α) :
    v ∈ toListA acc t ↔ v ∈ acc ∨ ∃ k, lookup k t = some v := by
  induction t generalizing acc with
  | LN => simp [toListA, lookup_LN]
  | LS a =>
    simp only [toListA, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact Or.inr ⟨0, lookup_LS_zero _⟩
      · exact Or.inl h
    · rintro (h | ⟨k, hk⟩)
      · exact Or.inr h
      · rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
          simp [lookup_LS_zero, lookup_LS_odd, lookup_LS_even] at hk
        exact Or.inl hk.symm
  | BN a b iha ihb =>
    rw [toListA, iha, ihb]
    constructor
    · rintro ((h | ⟨k, hk⟩) | ⟨k, hk⟩)
      · exact Or.inl h
      · exact Or.inr ⟨2 * k + 1, by rw [lookup_BN_odd]; exact hk⟩
      · exact Or.inr ⟨2 * k + 2, by rw [lookup_BN_even]; exact hk⟩
    · rintro (h | ⟨k, hk⟩)
      · exact Or.inl (Or.inl h)
      · rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · simp [lookup_BN_zero] at hk
        · rw [lookup_BN_odd] at hk; exact Or.inl (Or.inr ⟨j, hk⟩)
        · rw [lookup_BN_even] at hk; exact Or.inr ⟨j, hk⟩
  | BS a x b iha ihb =>
    rw [toListA, iha, List.mem_cons, ihb]
    constructor
    · rintro ((rfl | h | ⟨k, hk⟩) | ⟨k, hk⟩)
      · exact Or.inr ⟨0, lookup_BS_zero _ _ _⟩
      · exact Or.inl h
      · exact Or.inr ⟨2 * k + 1, by rw [lookup_BS_odd]; exact hk⟩
      · exact Or.inr ⟨2 * k + 2, by rw [lookup_BS_even]; exact hk⟩
    · rintro (h | ⟨k, hk⟩)
      · exact Or.inl (Or.inr (Or.inl h))
      · rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · simp [lookup_BS_zero] at hk; exact Or.inl (Or.inl hk.symm)
        · rw [lookup_BS_odd] at hk; exact Or.inl (Or.inr (Or.inr ⟨j, hk⟩))
        · rw [lookup_BS_even] at hk; exact Or.inr ⟨j, hk⟩

theorem mem_toList (t : spt α) (v : α) : v ∈ toList t ↔ ∃ k, lookup k t = some v := by
  simp [toList, mem_toListA]

theorem keys_list (t : spt α) : ∃ L : List Nat, ∀ k, k ∈ L ↔ ∃ v, lookup k t = some v := by
  induction t with
  | LN => exact ⟨[], fun k => by simp [lookup_LN]⟩
  | LS a =>
    refine ⟨[0], fun k => ?_⟩
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [lookup_LS_zero, lookup_LS_odd, lookup_LS_even]
  | BN a b iha ihb =>
    obtain ⟨L1, h1⟩ := iha
    obtain ⟨L2, h2⟩ := ihb
    refine ⟨L1.map (fun n => 2 * n + 2) ++ L2.map (fun n => 2 * n + 1), fun k => ?_⟩
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [List.mem_append, List.mem_map, lookup_BN_zero, lookup_BN_odd, lookup_BN_even,
        k_odd_inj, k_even_inj, k_odd_even, k_even_odd, k_even_zero, k_odd_zero, ← h1, ← h2] <;> simp
  | BS a x b iha ihb =>
    obtain ⟨L1, h1⟩ := iha
    obtain ⟨L2, h2⟩ := ihb
    refine ⟨0 :: (L1.map (fun n => 2 * n + 2) ++ L2.map (fun n => 2 * n + 1)), fun k => ?_⟩
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [List.mem_cons, List.mem_append, List.mem_map, lookup_BS_zero, lookup_BS_odd, lookup_BS_even,
        k_odd_inj, k_even_inj, k_odd_even, k_even_odd, k_even_zero, k_odd_zero, ← h1, ← h2] <;> simp

theorem lookup_fromList_aux (l : List α) : ∀ (i : Nat) (t : spt α) (k : Nat),
    lookup k (l.foldl (fun (p : Nat × spt α) a => (p.1 + 1, insert p.1 a p.2)) (i, t)).2 =
      (if i ≤ k ∧ k < i + l.length then l[k - i]? else lookup k t) ∧
    (l.foldl (fun (p : Nat × spt α) a => (p.1 + 1, insert p.1 a p.2)) (i, t)).1 = i + l.length := by
  induction l with
  | nil =>
    intro i t k
    refine ⟨?_, by simp⟩
    simp only [List.foldl_nil]
    rw [if_neg (by simp only [List.length_nil]; omega)]
  | cons a l ih =>
    intro i t k
    simp only [List.foldl_cons]
    rw [(ih (i + 1) (insert i a t) k).1, (ih (i + 1) (insert i a t) k).2, lookup_insert]
    refine ⟨?_, by simp; omega⟩
    by_cases h1 : k = i
    · subst h1; rw [if_neg (by omega), if_pos rfl, if_pos (by simp)]; simp
    · by_cases h2 : i + 1 ≤ k ∧ k < i + 1 + l.length
      · rw [if_pos h2, if_pos ⟨by omega, by simp; omega⟩]
        have : k - i = (k - (i + 1)) + 1 := by omega
        rw [this]; simp
      · rw [if_neg h2, if_neg h1, if_neg (by simp; omega)]

theorem lookup_fromList (l : List α) (k : Nat) : lookup k (fromList l) = l[k]? := by
  rw [fromList, (lookup_fromList_aux l 0 LN k).1]
  by_cases h : k < l.length
  · simp [h]
  · rw [if_neg (by omega), lookup_LN]; simp; omega

end

end Aux
