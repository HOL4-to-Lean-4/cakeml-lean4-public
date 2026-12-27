import CakeML.Compiler.Backend.Semantics.LabProps
import CakeML.Compiler.Backend.StackToLab

namespace Aux.M20PartK

open Classical HOL labLang labSem labProps backend_common

theorem prefix_suffix {α : Type} {a b : List α} (h : isPREFIX a b) :
    ∃ t, b = a ++ t := by
  induction a generalizing b with
  | nil => exact ⟨b, rfl⟩
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨rfl, ht⟩ := (show x = y ∧ isPREFIX xs ys from h)
      obtain ⟨t, rfl⟩ := ih ht
      exact ⟨t, rfl⟩

theorem fetch_skip (n : Nat) (md : metadata) (ls : List line) (pc : Nat) (rest : List sec) :
    asm_fetch_aux (pc + LENGTH (FILTER (fun x => ¬is_Label x) ls)) (Section n ls md :: rest) =
      asm_fetch_aux pc rest := by
  induction ls with
  | nil => simp [LENGTH, FILTER, asm_fetch_aux]
  | cons x xs ih =>
    by_cases h : is_Label x
    · simp [FILTER, h, asm_fetch_aux, ih]
    · simp only [FILTER, h, not_false_eq_true, if_true, LENGTH, List.length_cons]
      rw [asm_fetch_aux, if_neg h, if_neg (by omega)]
      rw [← Nat.add_assoc, Nat.add_sub_cancel]
      exact ih

theorem skip_lines (a b n : Nat) (md : metadata) (xs ys : List line) (rest : List sec)
    (hn : ¬(n = a ∧ b = 0)) (hx : b = 0 ∨ (a,b) ∉ extract_labels xs) :
    loc_to_pc a b (Section n (xs ++ ys) md :: rest) =
      (loc_to_pc a b (Section n ys md :: rest)).map
        (fun pc => pc + LENGTH (FILTER (fun x => ¬is_Label x) xs)) := by
  induction xs with
  | nil => simp [FILTER, LENGTH]
  | cons x xs ih =>
    have htail : b = 0 ∨ (a,b) ∉ extract_labels xs := by
      cases x <;> simp [extract_labels] at hx <;> grind
    have hmiss : ¬((∃ k, x = Label a b k) ∧ ¬b = 0) := by
      rintro ⟨⟨k, rfl⟩, hb⟩
      simp [hb, extract_labels] at hx
    rw [List.cons_append, loc_to_pc, if_neg hn]
    simp only [if_neg hmiss, ih htail, FILTER]
    cases loc_to_pc a b (Section n ys md :: rest) <;>
      by_cases h : is_Label x <;> simp [h, LENGTH, Nat.add_assoc]

theorem skip_section (a b n : Nat) (md : metadata) (xs : List line) (rest : List sec)
    (hn : n ≠ a) (hx : b = 0 ∨ (a,b) ∉ extract_labels xs) :
    loc_to_pc a b (Section n xs md :: rest) =
      (loc_to_pc a b rest).map (fun pc => pc + LENGTH (FILTER (fun x => ¬is_Label x) xs)) := by
  have h := skip_lines a b n md xs [] rest (by simp [hn]) hx
  simpa only [List.append_nil, loc_to_pc, if_neg (show ¬(n = a ∧ b = 0) by simp [hn])] using h

theorem labels_every (n : Nat) (ls : List line) :
    EVERY (sec_label_ok n) ls ↔
    EVERY (fun (a,b) => a = n ∧ b ≠ 0) (extract_labels ls) := by
  induction ls with
  | nil => simp [EVERY, extract_labels]
  | cons l ls ih => cases l <;> simp [EVERY, sec_label_ok, extract_labels, ih]

theorem every_mem {α : Type} {p : α → Prop} {xs : List α} :
    EVERY p xs ↔ ∀ x ∈ xs, p x := by
  induction xs <;> simp [EVERY, *]

theorem append_pair {α : Type} (xs ys : misc.app_list α) :
    misc.append (.Append xs ys) = misc.append xs ++ misc.append ys := by
  have aux (l : misc.app_list α) (rest : List α) :
      misc.append_aux l rest = misc.append l ++ rest := by
    induction l generalizing rest with
    | Nil => rfl
    | List => simp [misc.append, misc.append_aux]
    | Append l r il ir =>
      change misc.append_aux l (misc.append_aux r rest) =
        misc.append_aux l (misc.append_aux r []) ++ rest
      rw [il, ir, il (misc.append_aux r []), List.append_assoc]
      rfl
  exact aux xs (misc.append ys)

theorem append_list {α : Type} (xs : List α) : misc.append (.List xs) = xs := by
  simp [misc.append, misc.append_aux]

theorem extract_append (xs ys : List line) :
    extract_labels (xs ++ ys) = extract_labels xs ++ extract_labels ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [extract_labels, ih]

theorem filter_append {α : Type} (p : α → Prop) (xs ys : List α) :
    FILTER p (xs ++ ys) = FILTER p xs ++ FILTER p ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [FILTER, h, ih]

theorem distinct_before {α : Type} {xs ys : List α} {x : α}
    (h : ALL_DISTINCT (xs ++ x :: ys)) : x ∉ xs := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    rw [List.cons_append, ALL_DISTINCT] at h
    have hn : y ≠ x := fun he => h.1 (List.mem_append_right _ (by simp [he]))
    simp [Ne.symm hn, ih h.2]

theorem entry (n : Nat) (ls : List line) (md : metadata) (rest : List sec) :
    loc_to_pc n 0 (Section n ls md :: rest) = some 0 := by
  cases ls <;> simp [loc_to_pc]

end Aux.M20PartK
