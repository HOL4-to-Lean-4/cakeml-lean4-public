import CakeML.Aux.M13PartA.Hoist

open Classical
noncomputable section
namespace Aux.M13PartA
open HOL wordLang word_simp wordConvs

theorem labels_smart (p q : prog) :
    extract_labels (SmartSeq p q) = extract_labels p ++ extract_labels q := by
  unfold SmartSeq
  split
  · rename_i h; subst h; simp [extract_labels]
  · rfl

theorem labels_drop (cs : HOL.num_map Int) (ls : List Nat) :
    extract_labels (drop_consts cs ls) = [] := by
  induction ls with
  | nil => rfl
  | cons n ns ih =>
    simp only [drop_consts]
    split
    · exact ih
    · simp [labels_smart, ih, extract_labels]

theorem not_created_smart (P : prog → Prop) (p q : prog) :
    not_created_subprogs P (SmartSeq p q) ↔ not_created_subprogs P p ∧ not_created_subprogs P q := by
  unfold SmartSeq
  split
  · rename_i h; subst h; simp [not_created_subprogs]
  · simp [not_created_subprogs]

theorem not_created_drop (P : prog → Prop) (cs : HOL.num_map Int) (ls : List Nat) :
    not_created_subprogs P (drop_consts cs ls) := by
  induction ls with
  | nil => simp [drop_consts, not_created_subprogs]
  | cons n ns ih =>
    simp only [drop_consts]
    split
    · exact ih
    · simp [not_created_smart, ih, not_created_subprogs]

theorem cfp_labels (bits : Nat) (p : prog) (cs : HOL.num_map Int) :
    labels_rel (extract_labels p) (extract_labels (const_fp_loop bits p cs).1) := by
  fun_induction const_fp_loop bits p cs <;>
    simp_all only [extract_labels, labels_smart, labels_drop, List.nil_append]
  all_goals first
    | exact labels_rel_refl _
    | assumption
    | (apply lr_app <;> first | assumption | exact labels_rel_refl _)
    | exact lr_trans (lr_left _ _) (by assumption)
    | exact lr_trans (lr_right _ _) (by assumption)

theorem cfp_not_created (P : prog → Prop) (bits : Nat) (p : prog) (cs : HOL.num_map Int) :
    not_created_subprogs P p → not_created_subprogs P (const_fp_loop bits p cs).1 := by
  fun_induction const_fp_loop bits p cs <;>
    simp_all [not_created_subprogs, not_created_smart, not_created_drop]

end Aux.M13PartA
