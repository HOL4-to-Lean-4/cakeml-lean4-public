import CakeML.Aux.M11PartG.SmartOp

open Classical
noncomputable section
namespace Aux.M11PartG
open HOL bvl bvlSem misc bvl_const bvlProps

theorem labels_iff (xs : List exp) (k : Nat) :
    bvlProps.Aux.labels xs k ↔ ∃ x, x ∈ xs ∧ get_code_labels x k := by
  induction xs with
  | nil => simp [bvlProps.Aux.labels, EMPTY]
  | cons x xs ih => simp [bvlProps.Aux.labels, UNION, ih]

theorem big_iff (xs : List exp) (k : Nat) :
    BIGUNION (LIST_TO_SET (xs.map get_code_labels)) k ↔ ∃ x, x ∈ xs ∧ get_code_labels x k := by
  simp only [BIGUNION, LIST_TO_SET, List.mem_map]
  constructor
  · rintro ⟨s, ⟨x, hx, rfl⟩, hk⟩; exact ⟨x, hx, hk⟩
  · rintro ⟨x, hx, hk⟩; exact ⟨_, ⟨x, hx, rfl⟩, hk⟩

theorem labels_big (xs : List exp) :
    BIGUNION (LIST_TO_SET (xs.map get_code_labels)) = bvlProps.Aux.labels xs := by
  funext k; exact propext ((big_iff xs k).trans (labels_iff xs k).symm)

theorem labels_op (op : closLang.op) (xs : List exp) :
    get_code_labels (.Op op xs) =
      UNION (closLang.assign_get_code_label op) (bvlProps.Aux.labels xs) := by
  rw [get_code_labels]

theorem labels_const (n : Int) : get_code_labels (C n) = EMPTY := by
  funext k; simp [labels_op, bvlProps.Aux.labels, closLang.assign_get_code_label, UNION, EMPTY]

theorem labels_Bool (b : Prop) : get_code_labels (bvl.Bool b) = EMPTY := by
  funext k
  simp [bvl.Bool, labels_op, bvlProps.Aux.labels, closLang.assign_get_code_label, UNION, EMPTY]

theorem labels_lit (n : Int) : get_code_labels (.Op (.IntOp (.Const n)) []) = EMPTY :=
  labels_const n

theorem assign_int (o : closLang.int_op) : closLang.assign_get_code_label (.IntOp o) = EMPTY := rfl

/-- Closes an equation between label sets of concrete expressions. -/
macro "same_labels" : tactic => `(tactic|
  (funext k
   simp only [labels_lit, labels_op, labels_Bool, bvlProps.Aux.labels, assign_int, UNION, EMPTY,
     closLang.assign_get_code_label, or_false, false_or]
   try grind))

theorem smart_op2_labels (op : closLang.op) (x1 x2 : exp) : get_code_labels (SmartOp2 (op,x1,x2)) =
    UNION (UNION (closLang.assign_get_code_label op) (get_code_labels x1)) (get_code_labels x2) := by
  by_cases h1 : op = .IntOp .Add
  · subst op
    simp only [SmartOp2, reduceCtorEq, closLang.op.IntOp.injEq, if_false, if_true]
    split
    · rename_i h; cases dest_simple_inv h
      split
      · rename_i h; cases case_op_inv h
        repeat' split
        all_goals (subst_vars; same_labels)
      · split
        · rename_i h; cases dest_simple_inv h; same_labels
        · split <;> same_labels
    · split
      · rename_i h h'; cases case_op_inv h; cases case_op_inv h'
        split
        · rename_i h; obtain ⟨rfl,rfl⟩ := h; split <;> same_labels
        · split
          · rename_i h; obtain ⟨rfl,rfl⟩ := h; same_labels
          · split
            · rename_i h; obtain ⟨rfl,rfl⟩ := h; split <;> same_labels
            · same_labels
      · same_labels
  by_cases h2 : op = .IntOp .Sub
  · subst op
    simp only [SmartOp2, reduceCtorEq, closLang.op.IntOp.injEq, if_false, if_true]
    split
    · rename_i h; cases dest_simple_inv h
      split
      · rename_i h; cases case_op_inv h
        repeat' split
        all_goals (subst_vars; same_labels)
      · split
        · rename_i h; cases dest_simple_inv h; same_labels
        · same_labels
    · split
      · rename_i h h'; cases case_op_inv h; cases case_op_inv h'
        split
        · rename_i h; obtain ⟨rfl,rfl⟩ := h; same_labels
        · split
          · rename_i h; obtain ⟨rfl,rfl⟩ := h; same_labels
          · split
            · rename_i h; obtain ⟨rfl,rfl⟩ := h; split <;> same_labels
            · same_labels
      · same_labels
  by_cases h3 : op = .IntOp .Mult
  · subst op
    simp only [SmartOp2, reduceCtorEq, closLang.op.IntOp.injEq, if_false, if_true]
    split
    · rename_i h; cases dest_simple_inv h
      split
      · rename_i h; cases case_op_inv h
        split
        all_goals (subst_vars; same_labels)
      · split
        · rename_i h; cases dest_simple_inv h; same_labels
        · split
          · same_labels
          · split
            · show get_code_labels (.Op (.IntOp .Sub) [x1, .Op (.IntOp (.Const 0)) []]) = _
              same_labels
            · same_labels
    · split
      · rename_i h h'; cases case_op_inv h; cases case_op_inv h'
        split
        · rename_i h; obtain ⟨rfl,rfl⟩ := h; same_labels
        · same_labels
      · same_labels
  simp only [SmartOp2, if_neg h1, if_neg h2, if_neg h3]
  split
  · split
    · rename_i hi hj
      cases dest_simple_inv hi; cases dest_simple_inv hj
      split
      · split <;> same_labels
      · split <;> same_labels
      all_goals same_labels
    · same_labels
  · split
    · subst op
      split
      · rename_i hi hj; cases dest_simple_inv hi; cases dest_simple_inv hj; same_labels
      · rename_i hi _; cases dest_simple_inv hi; same_labels
      · rename_i hi _; cases dest_simple_inv hi; same_labels
      · same_labels
    · split
      · subst op
        split
        · rename_i hi; cases dest_simple_inv hi
          split <;> same_labels
        · same_labels
      · same_labels

theorem flip_labels (op : closLang.op) (x1 x2 : exp) :
    get_code_labels (SmartOp2 (SmartOp_flip op x1 x2)) =
      UNION (UNION (closLang.assign_get_code_label op) (get_code_labels x1)) (get_code_labels x2) := by
  unfold SmartOp_flip
  split
  · rename_i i h
    cases dest_simple_inv h
    split
    · rename_i ho
      rcases ho with rfl | rfl <;> rw [smart_op2_labels] <;> same_labels
    · split
      · subst op
        rw [smart_op2_labels]; same_labels
      · rw [smart_op2_labels]
  · rw [smart_op2_labels]

theorem smart_op1_labels (op : closLang.op) (x : exp) :
    get_code_labels (SmartOp1 op x) = get_code_labels (.Op op [x]) := by
  unfold SmartOp1
  split
  · rfl
  · rename_i i h
    rw [dest_EqualInt_pmatch] at h
    split at h
    · split
      · rfl
      · rename_i h; cases dest_simple_inv h
        have a := labels_const
        simp only [C] at a
        funext k
        simp [labels_Bool, labels_op, bvlProps.Aux.labels, UNION, EMPTY,
          closLang.assign_get_code_label]
    · cases h

theorem smart_op_labels (op : closLang.op) (xs : List exp) :
    get_code_labels (SmartOp op xs) =
      UNION (closLang.assign_get_code_label op) (bvlProps.Aux.labels xs) := by
  unfold SmartOp
  split
  · rw [flip_labels]; funext k; simp [bvlProps.Aux.labels, UNION, EMPTY, or_assoc]
  · rw [smart_op1_labels, labels_op]
  · rw [labels_op]

theorem extract_labels {α : Type} {x : exp} {ys : List α} {a : exp} (h : extract x ys = some a) :
    get_code_labels a = EMPTY := by
  rw [extract_pmatch] at h
  split at h <;> cases h
  · rw [get_code_labels]
  · exact labels_const _
  · funext k; simp [labels_op, bvlProps.Aux.labels, closLang.assign_get_code_label, UNION, EMPTY]

theorem extract_list_labels {xs : List exp} {a : exp} (h : some a ∈ extract_list xs) :
    get_code_labels a = EMPTY := by
  induction xs with
  | nil => simp [extract_list] at h
  | cons x xs ih =>
    simp only [extract_list, List.mem_cons] at h
    rcases h with h | h
    · exact extract_labels h.symm
    · exact ih h

theorem delete_labels (x : exp) (k : Nat) (h : get_code_labels (delete_var x) k) :
    get_code_labels x k := by
  rw [delete_var_pmatch] at h
  split at h
  · have a := labels_const 0
    simp only [C] at a
    rw [a] at h; cases h
  · exact h

/-- Labels of the expressions of a compile-time environment. -/
def envLabels (env : List (Option exp)) (k : Nat) : Prop := ∃ a, some a ∈ env ∧ get_code_labels a k

theorem lookup_mem {α : Type} {xs : List α} {n : Nat} {x : α} (h : LLOOKUP xs n = some x) :
    x ∈ xs := by
  induction xs generalizing n with
  | nil => simp [LLOOKUP, oEL] at h
  | cons y ys ih =>
    cases n with
    | zero => simp [LLOOKUP, oEL] at h; simp [h]
    | succ n => exact List.mem_cons_of_mem _ (ih h)

mutual
theorem compile_sing_labels (env : List (Option exp)) (e : exp) (k : Nat)
    (h : get_code_labels (compile_sing env e) k) : get_code_labels e k ∨ envLabels env k := by
  match e with
  | .Var v =>
    rw [compile_sing] at h
    split at h
    · exact Or.inl h
    · exact Or.inl h
    · rw [get_code_labels] at h; cases h
    · rename_i x _ hl
      exact Or.inr ⟨_, lookup_mem hl, h⟩
  | .If x1 x2 x3 =>
    have h1 := compile_sing_labels env x1 k
    have h2 := compile_sing_labels env x2 k
    have h3 := compile_sing_labels env x3 k
    rw [compile_sing] at h
    rw [get_code_labels]
    simp only [UNION]
    split at h
    · rcases h2 h with h | h <;> simp [h]
    · split at h
      · rcases h3 h with h | h <;> simp [h]
      · rw [get_code_labels] at h
        rcases h with (h | h) | h
        · rcases h1 h with h | h <;> simp [h]
        · rcases h2 h with h | h <;> simp [h]
        · rcases h3 h with h | h <;> simp [h]
  | .Let xs x2 =>
    have h1 := compile_list_labels env xs k
    have h2 := compile_sing_labels (extract_list (compile_list env xs) ++ env) x2 k
    rw [compile_sing] at h
    rw [get_code_labels] at h ⊢
    rcases h with h | h
    · rw [labels_iff] at h
      obtain ⟨x, hx, hk⟩ := h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rcases h1 ((labels_iff _ _).mpr ⟨y, hy, delete_labels _ _ hk⟩) with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases h2 h with h | ⟨a, ha, hk⟩
      · exact Or.inl (Or.inr h)
      · rcases List.mem_append.mp ha with ha | ha
        · rw [extract_list_labels ha] at hk; cases hk
        · exact Or.inr ⟨a, ha, hk⟩
  | .Handle x1 x2 =>
    have h1 := compile_sing_labels env x1 k
    have h2 := compile_sing_labels (none :: env) x2 k
    rw [compile_sing] at h
    rw [get_code_labels] at h ⊢
    rcases h with h | h
    · rcases h1 h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases h2 h with h | ⟨a, ha, hk⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨a, by simpa using ha, hk⟩
  | .Raise x =>
    rw [compile_sing] at h
    rw [get_code_labels] at h ⊢
    exact compile_sing_labels env x k h
  | .Tick x =>
    rw [compile_sing] at h
    rw [get_code_labels] at h ⊢
    exact compile_sing_labels env x k h
  | .Op op xs =>
    have h1 := compile_list_labels env xs k
    rw [compile_sing, smart_op_labels] at h
    rw [labels_op]
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · rcases h1 h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  | .Force loc v =>
    rw [compile_sing] at h
    left
    split at h <;> (rw [get_code_labels] at h ⊢; exact h)
  | .Call t dest xs =>
    have h1 := compile_list_labels env xs k
    rw [compile_sing] at h
    unfold get_code_labels at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · rcases h1 h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
theorem compile_list_labels (env : List (Option exp)) (es : List exp) (k : Nat)
    (h : bvlProps.Aux.labels (compile_list env es) k) :
    bvlProps.Aux.labels es k ∨ envLabels env k := by
  match es with
  | [] => rw [compile_list] at h; exact Or.inl h
  | x :: xs =>
    have h1 := compile_sing_labels env x k
    have h2 := compile_list_labels env xs k
    rw [compile_list] at h
    rw [bvlProps.Aux.labels] at h ⊢
    rcases h with h | h
    · rcases h1 h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases h2 h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
end

end Aux.M11PartG
