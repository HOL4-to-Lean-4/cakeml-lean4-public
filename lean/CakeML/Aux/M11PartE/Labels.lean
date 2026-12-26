import CakeML.Aux.M11PartE.Basic
import CakeML.Compiler.Backend.Semantics.BviProps

open Classical HOL bvi_tmc bviProps
noncomputable section

namespace Aux.M11PartE

theorem union_map_subset {α β : Type} (f : α → HOL.set β) (xs : List α) (all : HOL.set β) :
    SUBSET (BIGUNION (LIST_TO_SET (xs.map f))) all ↔
      ∀ x ∈ xs, SUBSET (f x) all := by
  constructor
  · intro h x hx k hk
    exact h k ⟨f x, List.mem_map.mpr ⟨x, hx, rfl⟩, hk⟩
  · rintro h k ⟨s, hs, hk⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    exact h x hx k hk

theorem labels_list_append (xs ys : List bvi.exp) :
    get_code_labels_list (xs ++ ys) = UNION (get_code_labels_list xs) (get_code_labels_list ys) := by
  funext n
  induction xs with
  | nil => simp [get_code_labels_list, UNION, EMPTY]
  | cons x xs ih => simp [get_code_labels_list, UNION, ih, or_assoc]

theorem labels_vars (vs : List Nat) : get_code_labels_list (vs.map bvi.exp.Var) = EMPTY := by
  induction vs with
  | nil => simp [get_code_labels_list]
  | cons i vs ih =>
    funext n
    simp [get_code_labels_list, get_code_labels, ih, UNION, EMPTY]

theorem labels_list_set (xs : List bvi.exp) :
    BIGUNION (LIST_TO_SET (xs.map get_code_labels)) = get_code_labels_list xs := by
  funext n
  apply propext
  induction xs with
  | nil => simp [BIGUNION, LIST_TO_SET, get_code_labels_list, EMPTY]
  | cons x xs ih =>
    simp only [List.map_cons, get_code_labels_list, UNION, BIGUNION, LIST_TO_SET,
      List.mem_cons] at ih ⊢
    constructor
    · rintro ⟨s, hs | hs, hn⟩
      · exact Or.inl (hs ▸ hn)
      · exact Or.inr (ih.mp ⟨s, hs, hn⟩)
    · intro hn
      rcases hn with hn | hn
      · exact ⟨_, Or.inl rfl, hn⟩
      · obtain ⟨s, hs, hn⟩ := ih.mpr hn
        exact ⟨s, Or.inr hs, hn⟩

theorem worker_aux_labels : ∀ (cb : call_block) (loc ptr idx : Nat),
    get_code_labels (cb_to_bvi_worker_aux cb loc ptr idx) = INSERT loc EMPTY := by
  intro cb loc ptr idx
  cases cb with
  | RCall ts args =>
    funext n
    simp [cb_to_bvi_worker_aux, optimise_call, get_code_labels, get_code_labels_list,
      labels_list_append, labels_vars, closLang.assign_get_code_label, UNION, INSERT, EMPTY]
  | CallBlock tag left child right =>
    have ih := worker_aux_labels (shift_cb 2 child) loc 1 right.length
    rw [cb_to_bvi_worker_aux]
    funext n
    simp [get_code_labels, get_code_labels_list, mut_cons, update_cons,
      labels_list_append, labels_vars, ih, closLang.assign_get_code_label, UNION, INSERT, EMPTY]
termination_by cb => cb_size cb
decreasing_by simp [bvi_tmc.Aux.cb_size_shift, cb_size]

theorem worker_labels (cb : call_block) (loc ptr idx : Nat) :
    get_code_labels (cb_to_bvi_worker cb loc ptr idx) = INSERT loc EMPTY := by
  cases cb with
  | RCall ts args =>
    funext n
    simp [cb_to_bvi_worker, optimise_call, get_code_labels, get_code_labels_list,
      labels_list_append, labels_vars, closLang.assign_get_code_label, UNION, INSERT, EMPTY]
  | CallBlock tag left child right =>
    rw [cb_to_bvi_worker]
    funext n
    simp [get_code_labels, get_code_labels_list, mut_cons, update_cons,
      labels_list_append, labels_vars, worker_aux_labels,
      closLang.assign_get_code_label, UNION, INSERT, EMPTY]

theorem wrapper_labels (tag : Nat) (left : List Nat) (child : call_block)
    (right : List Nat) (loc : Nat) :
    get_code_labels (cb_to_bvi_wrapper tag left child right loc) = INSERT loc EMPTY := by
  funext n
  simp [cb_to_bvi_wrapper, get_code_labels, get_code_labels_list, mut_cons, finalise_cons,
    labels_list_append, labels_vars, worker_aux_labels,
    closLang.assign_get_code_label, UNION, INSERT, EMPTY]

end Aux.M11PartE
