import CakeML.Aux.M11PartF.NoMutcons
import CakeML.Compiler.Backend.Semantics.BviProps
import CakeML.Compiler.Backend.Semantics.BvlProps
import CakeML.Prelude.RichListSublist

/-! Code labels and code locations of the output of `bvl_to_bvi`. -/

open Classical
noncomputable section
namespace Aux.M11PartF
open bvl_to_bvi backend_common

abbrev LI := bviProps.get_code_labels
abbrev LL := bvlProps.get_code_labels

/-! ### labels, element-wise -/

theorem LI_list (es v) : bviProps.get_code_labels_list es v ↔ ∃ e ∈ es, LI e v := by
  induction es with
  | nil => simp [bviProps.get_code_labels_list, HOL.EMPTY]
  | cons e es ih => simp [bviProps.get_code_labels_list, HOL.UNION, ih]

theorem LL_list (es v) : bvlProps.Aux.labels es v ↔ ∃ e ∈ es, LL e v := by
  induction es with
  | nil => simp [bvlProps.Aux.labels, HOL.EMPTY]
  | cons e es ih => simp [bvlProps.Aux.labels, HOL.UNION, ih]

theorem LI_var (n v) : LI (.Var n) v ↔ False := by simp [bviProps.get_code_labels, HOL.EMPTY]
theorem LI_if (a b c v) : LI (.If a b c) v ↔ LI a v ∨ LI b v ∨ LI c v := by
  simp [bviProps.get_code_labels, HOL.UNION]
theorem LI_let (xs e v) : LI (.Let xs e) v ↔ (∃ x ∈ xs, LI x v) ∨ LI e v := by
  simp [bviProps.get_code_labels, HOL.UNION, LI_list]
theorem LI_raise (e v) : LI (.Raise e) v ↔ LI e v := by simp [bviProps.get_code_labels]
theorem LI_tick (e v) : LI (.Tick e) v ↔ LI e v := by simp [bviProps.get_code_labels]
theorem LI_force (l n v) : LI (.Force l n) v ↔ v = l := by
  simp [bviProps.get_code_labels, HOL.INSERT, HOL.EMPTY]
theorem LI_call (t d xs h v) : LI (.Call t d xs h) v ↔
    d = some v ∨ (∃ e, h = some e ∧ LI e v) ∨ ∃ x ∈ xs, LI x v := by
  cases d <;> cases h <;>
    simp [bviProps.get_code_labels, HOL.UNION, HOL.INSERT, HOL.EMPTY, LI_list, eq_comm]
theorem LI_op (o xs v) : LI (.Op o xs) v ↔ closLang.assign_get_code_label o v ∨ ∃ x ∈ xs, LI x v := by
  simp [bviProps.get_code_labels, HOL.UNION, LI_list]
theorem LI_return (xs v) : LI (.Return xs) v ↔ ∃ x ∈ xs, LI x v := by
  simp [bviProps.get_code_labels, LI_list]
theorem LI_letcall (r t d xs e v) : LI (.LetCall r t d xs e) v ↔ v = d ∨ LI e v ∨ ∃ x ∈ xs, LI x v := by
  simp [bviProps.get_code_labels, HOL.UNION, HOL.INSERT, HOL.EMPTY, LI_list]

theorem LL_var (n v) : LL (.Var n) v ↔ False := by simp [bvlProps.get_code_labels, HOL.EMPTY]
theorem LL_if (a b c v) : LL (.If a b c) v ↔ LL a v ∨ LL b v ∨ LL c v := by
  simp [bvlProps.get_code_labels, HOL.UNION, or_assoc]
theorem LL_let (xs e v) : LL (.Let xs e) v ↔ (∃ x ∈ xs, LL x v) ∨ LL e v := by
  simp [bvlProps.get_code_labels, HOL.UNION, LL_list]
theorem LL_raise (e v) : LL (.Raise e) v ↔ LL e v := by simp [bvlProps.get_code_labels]
theorem LL_tick (e v) : LL (.Tick e) v ↔ LL e v := by simp [bvlProps.get_code_labels]
theorem LL_handle (a b v) : LL (.Handle a b) v ↔ LL a v ∨ LL b v := by
  simp [bvlProps.get_code_labels, HOL.UNION]
theorem LL_force (l n v) : LL (.Force l n) v ↔ v = l := by
  simp [bvlProps.get_code_labels, HOL.INSERT, HOL.EMPTY]
theorem LL_call (t d xs v) : LL (.Call t d xs) v ↔ d = some v ∨ ∃ x ∈ xs, LL x v := by
  cases d <;>
    simp [bvlProps.get_code_labels, HOL.UNION, HOL.INSERT, HOL.EMPTY, LL_list, eq_comm]
theorem LL_op (o xs v) : LL (.Op o xs) v ↔ closLang.assign_get_code_label o v ∨ ∃ x ∈ xs, LL x v := by
  simp [bvlProps.get_code_labels, HOL.UNION, LL_list]

/-! ### bvi_let -/

theorem LI_delete_var {x v} (h : LI (bvi_let.delete_var x) v) : LI x v := by
  cases x <;> simp only [bvi_let.delete_var] at h <;> try exact h
  simp [LI_op, closLang.assign_get_code_label, HOL.EMPTY] at h

mutual
theorem LI_sing : ∀ (e : bvi.exp) env d v, LI (bvi_let.compile_sing env d e) v → LI e v
  | .Var n => by
    intro env d v h; rw [bvi_let.compile_sing] at h
    split at h <;> simp [LI_var] at h
  | .Force l n => by
    intro env d v h; rw [bvi_let.compile_sing] at h
    split at h <;> simpa [LI_force] using h
  | .If a b c => by
    have i1 := LI_sing a; have i2 := LI_sing b; have i3 := LI_sing c
    intro env d v h; rw [bvi_let.compile_sing, LI_if] at h; rw [LI_if]
    exact h.imp (i1 _ _ _) (Or.imp (i2 _ _ _) (i3 _ _ _))
  | .Raise a => by
    have i1 := LI_sing a
    intro env d v h; rw [bvi_let.compile_sing, LI_raise] at h; rw [LI_raise]; exact i1 _ _ _ h
  | .Tick a => by
    have i1 := LI_sing a
    intro env d v h; rw [bvi_let.compile_sing, LI_tick] at h; rw [LI_tick]; exact i1 _ _ _ h
  | .Op o xs => by
    have i1 := LI_lst xs
    intro env d v h; rw [bvi_let.compile_sing, compile_list_map, LI_op] at h; rw [LI_op]
    refine h.imp id ?_
    rintro ⟨x, hx, h⟩; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ⟨y, hy, i1 y hy _ _ _ h⟩
  | .Return xs => by
    have i1 := LI_lst xs
    intro env d v h; rw [bvi_let.compile_sing, compile_list_map, LI_return] at h; rw [LI_return]
    obtain ⟨x, hx, h⟩ := h; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ⟨y, hy, i1 y hy _ _ _ h⟩
  | .LetCall r t dd xs e => by
    have i1 := LI_lst xs; have i2 := LI_sing e
    intro env d v h; rw [bvi_let.compile_sing, compile_list_map, LI_letcall] at h; rw [LI_letcall]
    refine h.imp id (Or.imp (i2 _ _ _) ?_)
    rintro ⟨x, hx, h⟩; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ⟨y, hy, i1 y hy _ _ _ h⟩
  | .Call t dd xs none => by
    have i1 := LI_lst xs
    intro env d v h; rw [bvi_let.compile_sing, compile_list_map, LI_call] at h; rw [LI_call]
    refine h.imp id (Or.imp (by rintro ⟨e, he, _⟩; cases he) ?_)
    rintro ⟨x, hx, h⟩; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ⟨y, hy, i1 y hy _ _ _ h⟩
  | .Call t dd xs (some e) => by
    have i1 := LI_lst xs; have i2 := LI_sing e
    intro env d v h; rw [bvi_let.compile_sing, compile_list_map, LI_call] at h; rw [LI_call]
    refine h.imp id (Or.imp ?_ ?_)
    · rintro ⟨a, ha, h⟩
      simp only [Option.some.injEq] at ha
      rw [← ha] at h
      exact ⟨e, rfl, i2 _ _ _ h⟩
    · rintro ⟨x, hx, h⟩; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ⟨y, hy, i1 y hy _ _ _ h⟩
  | .Let xs e => by
    have i1 := LI_lst xs; have i2 := LI_sing e
    intro env d v h; rw [bvi_let.compile_sing] at h; rw [LI_let]
    simp only [compile_list_map] at h
    split at h
    · exact .inr (i2 _ _ _ h)
    · next hl =>
      have hne : xs ≠ [] := by intro h; subst h; exact hl rfl
      split at h
      · rw [LI_let] at h
        rcases h with ⟨x, hx, h⟩ | h
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact .inl ⟨y, mem_FRONT hy, i1 y (mem_FRONT hy) _ _ _ h⟩
        · exact .inl ⟨_, LAST_mem hne, i1 _ (LAST_mem hne) _ _ _ h⟩
      · rw [LI_let] at h
        rcases h with ⟨x, hx, h⟩ | h
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
          exact .inl ⟨z, hz, i1 z hz _ _ _ (LI_delete_var h)⟩
        · exact .inr (i2 _ _ _ h)
theorem LI_lst : ∀ (es : List bvi.exp), ∀ e ∈ es, ∀ env d v, LI (bvi_let.compile_sing env d e) v → LI e v
  | [] => by simp
  | a :: es => by
    have i1 := LI_sing a; have i2 := LI_lst es
    intro e he
    rcases List.mem_cons.1 he with h | h
    · rw [h]; exact i1
    · exact i2 e h
end

theorem LI_compile_exp {e v} (h : LI (bvi_let.compile_exp e) v) : LI e v := by
  rw [compile_exp_sing] at h; exact LI_sing e _ _ _ h

/-! ### bvl_to_bvi -/

theorem nm_eq (k) : nm k = 80 + 4 * k := rfl
theorem nm_comm (k) : bvl_num_stubs + k * bvl_to_bvi_namespaces = nm k := by
  rw [Nat.mul_comm]

theorem stubs_fst (x y) : (stubs x y).map Prod.fst = [68, 69, 70, 71, 72, 73, 74] := rfl

theorem mem_stubs (x y v) : v ∈ (stubs x y).map Prod.fst ↔ 68 ≤ v ∧ v ≤ 74 := by
  rw [stubs_fst]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

theorem LI_compile_int (i v) : LI (compile_int i) v ↔ False := by
  unfold compile_int
  split <;> simp [LI_op, closLang.assign_get_code_label, HOL.EMPTY]

theorem LI_compile_op {op c v} (h : LI (compile_op op c) v) :
    (∃ x ∈ c, LI x v) ∨ (∃ k, closLang.assign_get_code_label op k ∧ v = nm k) ∨ (68 ≤ v ∧ v ≤ 74) := by
  have hloc : AllocGlobal_location = 68 ∧ ListLength_location = 70 ∧ FromListByte_location = 71 ∧
    ToListByte_location = 72 ∧ SumListLength_location = 73 ∧ ConcatByte_location = 74 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hloc
  have hif : ∀ (b : Bool), (∃ x ∈ (if b = true then [bvi.exp.Op (.IntOp (.Const 0)) []] else c), LI x v) →
      ∃ x ∈ c, LI x v := by
    intro b hb
    split at hb
    · simp [LI_op, closLang.assign_get_code_label, HOL.EMPTY] at hb
    · exact hb
  unfold compile_op at h
  split at h
  case h_6 =>
    rw [LI_let] at h
    rcases h with h | h
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, LI_let, LI_op,
          closLang.assign_get_code_label, HOL.EMPTY, false_or, false_and, exists_false] at h
        exact .inl h
      · exact .inl h
    · simp [LI_op, LI_call, LI_var, closLang.assign_get_code_label, HOL.EMPTY, l2] at h
      right; right; omega
  case h_10 l =>
    rw [LI_op] at h
    rcases h with h | h
    · right; left
      simp only [closLang.assign_get_code_label, HOL.INSERT, HOL.EMPTY, or_false] at h
      exact ⟨l, by simp [closLang.assign_get_code_label, HOL.INSERT], h⟩
    · exact .inl h
  case h_1 =>
    split at h
    · exact ((LI_compile_int _ _).1 h).elim
    · simp only [LI_let, LI_compile_int, or_false, List.mem_singleton, exists_eq_left, LI_op,
        closLang.assign_get_code_label, HOL.EMPTY, false_or] at h
      exact .inl h
  case h_2 =>
    split at h
    · simp [LI_op, closLang.assign_get_code_label, HOL.EMPTY] at h
    · rw [LI_let] at h
      rcases h with h | h
      · exact .inl h
      · simp [LI_op, LI_var, closLang.assign_get_code_label, HOL.EMPTY] at h
  case h_4 =>
    simp only [LI_call, Option.some.injEq, reduceCtorEq, false_and, exists_false, false_or, l1] at h
    rcases h with h | h
    · right; right; omega
    · exact .inl h
  case h_5 | h_7 | h_8 | h_9 =>
    rw [LI_let] at h
    rcases h with h | h
    · exact .inl (hif _ h)
    · simp [LI_op, LI_call, LI_var, closLang.assign_get_code_label, HOL.EMPTY, l2, l3, l4, l5, l6] at h
      right; right; omega
  case h_13 | h_14 | h_15 =>
    rw [LI_let] at h
    rcases h with h | h
    · exact .inl h
    · simp [LI_op, closLang.assign_get_code_label, HOL.EMPTY] at h
  all_goals
    rw [LI_op] at h
    rcases h with h | h
    · first
        | (simp [closLang.assign_get_code_label, HOL.EMPTY] at h; done)
        | (exfalso
           unfold closLang.assign_get_code_label at h
           split at h
           · simp_all
           · exact h)
    · exact .inl h

theorem destLet_labels {e v} : ((∃ x ∈ (destLet e).1, LL x v) ∨ LL (destLet e).2 v) → LL e v := by
  cases e <;> simp [destLet, LL_var, LL_let]

/-- the labels allowed in code compiled with the name counter going from `n` to `m`
    from source code with the labels `S` -/
def Good (S : Nat → Prop) (n m v : Nat) : Prop :=
  (∃ k, S k ∧ v = nm k) ∨ (∃ k, v = nm k + 1 ∧ n ≤ k ∧ k < m) ∨ (68 ≤ v ∧ v ≤ 74)

theorem Good.mono {S S' : Nat → Prop} {n m n' m' v} (h : Good S n m v) (hs : ∀ k, S k → S' k)
    (h1 : n' ≤ n) (h2 : m ≤ m') : Good S' n' m' v := by
  rcases h with ⟨k, h, e⟩ | ⟨k, e, a, b⟩ | h
  · exact .inl ⟨k, hs k h, e⟩
  · exact .inr (.inl ⟨k, e, by omega, by omega⟩)
  · exact .inr (.inr h)

theorem Good.new {S : Nat → Prop} {n m} (h : n ≤ m) : Good S n (m + 1) (nm m + 1) :=
  .inr (.inl ⟨m, rfl, h, by omega⟩)

mutual
theorem CE.lab {n e c l n1} : CE n e c l n1 → ∀ v, (LI c v ∨ ∃ p ∈ l, LI p.2.2 v) → Good (LL e) n n1 v
  | .var _ _ => by intro v h; simp [LI_var] at h
  | .force n loc w => by
    intro v h
    simp only [LI_force, List.not_mem_nil, false_and, exists_false, or_false] at h
    exact .inl ⟨loc, (LL_force _ _ _).2 rfl, h⟩
  | .if_ h1 h2 h3 => by
    have i1 := h1.lab; have i2 := h2.lab; have i3 := h3.lab
    have l1 := h1.le; have l2 := h2.le; have l3 := h3.le
    clear h1 h2 h3
    intro v h
    simp only [LI_if, List.mem_append, or_and_right, exists_or] at h
    rcases h with (h | h | h) | ((h | h) | h)
    · exact (i1 v (.inl h)).mono (fun k hk => (LL_if _ _ _ _).2 (.inl hk)) (by omega) (by omega)
    · exact (i2 v (.inl h)).mono (fun k hk => (LL_if _ _ _ _).2 (.inr (.inl hk))) (by omega) (by omega)
    · exact (i3 v (.inl h)).mono (fun k hk => (LL_if _ _ _ _).2 (.inr (.inr hk))) (by omega) (by omega)
    · exact (i1 v (.inr h)).mono (fun k hk => (LL_if _ _ _ _).2 (.inl hk)) (by omega) (by omega)
    · exact (i2 v (.inr h)).mono (fun k hk => (LL_if _ _ _ _).2 (.inr (.inl hk))) (by omega) (by omega)
    · exact (i3 v (.inr h)).mono (fun k hk => (LL_if _ _ _ _).2 (.inr (.inr hk))) (by omega) (by omega)
  | .let0 (e := e) h1 h2 => by
    have i1 := h1.lab; have i2 := h2.lab
    have l1 := h1.le; have l2 := h2.le
    clear h1 h2
    have s1 : ∀ k, (∃ x ∈ (destLet e).1, LL x k) → LL (.Let [] e) k :=
      fun k hk => (LL_let _ _ _).2 (.inr (destLet_labels (.inl hk)))
    have s2 : ∀ k, LL (destLet e).2 k → LL (.Let [] e) k :=
      fun k hk => (LL_let _ _ _).2 (.inr (destLet_labels (.inr hk)))
    intro v h
    simp only [LI_call, Option.some.injEq, reduceCtorEq, false_and, exists_false, false_or, List.mem_append,
      List.mem_singleton, or_and_right, exists_or, exists_eq_left] at h
    rcases h with (h | h) | ((h | h) | h)
    · rw [← h]; exact Good.new (by omega)
    · exact (i1 v (.inl h)).mono s1 (by omega) (by omega)
    · exact (i1 v (.inr h)).mono s1 (by omega) (by omega)
    · exact (i2 v (.inr h)).mono s2 (by omega) (by omega)
    · exact (i2 v (.inl (LI_compile_exp h))).mono s2 (by omega) (by omega)
  | .let1 _ h1 h2 => by
    have i1 := h1.lab; have i2 := h2.lab
    have l1 := h1.le; have l2 := h2.le
    clear h1 h2
    intro v h
    simp only [LI_let, List.mem_append, or_and_right, exists_or] at h
    rcases h with (h | h) | (h | h)
    · exact (i1 v (.inl h)).mono (fun k hk => (LL_let _ _ _).2 (.inl hk)) (by omega) (by omega)
    · exact (i2 v (.inl h)).mono (fun k hk => (LL_let _ _ _).2 (.inr hk)) (by omega) (by omega)
    · exact (i1 v (.inr h)).mono (fun k hk => (LL_let _ _ _).2 (.inl hk)) (by omega) (by omega)
    · exact (i2 v (.inr h)).mono (fun k hk => (LL_let _ _ _).2 (.inr hk)) (by omega) (by omega)
  | .raise h => by
    have i := h.lab
    intro v h; rw [LI_raise] at h
    exact (i v h).mono (fun k hk => (LL_raise _ _).2 hk) (Nat.le_refl _) (Nat.le_refl _)
  | .tick h => by
    have i := h.lab
    intro v h; rw [LI_tick] at h
    exact (i v h).mono (fun k hk => (LL_tick _ _).2 hk) (Nat.le_refl _) (Nat.le_refl _)
  | .op (op := o) (xs := xs) h => by
    have i := h.lab
    intro v h
    have s : ∀ k, (∃ e ∈ xs, LL e k) → LL (.Op o xs) k := fun k hk => (LL_op _ _ _).2 (.inr hk)
    rcases h with h | h
    · rcases LI_compile_op h with h | ⟨k, hk, h⟩ | h
      · exact (i v (.inl h)).mono s (Nat.le_refl _) (Nat.le_refl _)
      · exact .inl ⟨k, (LL_op _ _ _).2 (.inl hk), h⟩
      · exact .inr (.inr h)
    · exact (i v (.inr h)).mono s (Nat.le_refl _) (Nat.le_refl _)
  | .call (ticks := t) (dest := dd) (xs := xs) h => by
    have i := h.lab
    intro v h
    have s : ∀ k, (∃ e ∈ xs, LL e k) → LL (.Call t dd xs) k := fun k hk => (LL_call _ _ _ _).2 (.inr hk)
    simp only [LI_call, reduceCtorEq, false_and, exists_false, false_or, Option.map_eq_some_iff] at h
    rcases h with (⟨k, hk, h⟩ | h) | h
    · exact .inl ⟨k, (LL_call _ _ _ _).2 (.inl hk), h.symm⟩
    · exact (i v (.inl h)).mono s (Nat.le_refl _) (Nat.le_refl _)
    · exact (i v (.inr h)).mono s (Nat.le_refl _) (Nat.le_refl _)
  | .handle (x1 := x1) (x2 := x2) h1 h2 h3 => by
    have i1 := h1.lab; have i2 := h2.lab; have i3 := h3.lab
    have l1 := h1.le; have l2 := h2.le; have l3 := h3.le
    clear h1 h2 h3
    have s1 : ∀ k, (∃ x ∈ (destLet x1).1, LL x k) → LL (.Handle x1 x2) k :=
      fun k hk => (LL_handle _ _ _).2 (.inl (destLet_labels (.inl hk)))
    have s2 : ∀ k, LL (destLet x1).2 k → LL (.Handle x1 x2) k :=
      fun k hk => (LL_handle _ _ _).2 (.inl (destLet_labels (.inr hk)))
    have s3 : ∀ k, LL x2 k → LL (.Handle x1 x2) k := fun k hk => (LL_handle _ _ _).2 (.inr hk)
    intro v h
    simp only [LI_call, Option.some.injEq, exists_eq_left', List.mem_append,
      List.mem_singleton, or_and_right, exists_or, exists_eq_left] at h
    rcases h with (h | h | h) | (((h | h) | h) | h)
    · rw [← h]; exact Good.new (by omega)
    · exact (i3 v (.inl h)).mono s3 (by omega) (by omega)
    · exact (i1 v (.inl h)).mono s1 (by omega) (by omega)
    · exact (i1 v (.inr h)).mono s1 (by omega) (by omega)
    · exact (i2 v (.inr h)).mono s2 (by omega) (by omega)
    · exact (i3 v (.inr h)).mono s3 (by omega) (by omega)
    · exact (i2 v (.inl (LI_compile_exp h))).mono s2 (by omega) (by omega)
theorem CL.lab {n es c l n1} : CL n es c l n1 →
    ∀ v, ((∃ x ∈ c, LI x v) ∨ ∃ p ∈ l, LI p.2.2 v) → Good (fun k => ∃ e ∈ es, LL e k) n n1 v
  | .nil _ => by intro v h; simp at h
  | .cons h1 h2 => by
    have i1 := h1.lab; have i2 := h2.lab
    have l1 := h1.le; have l2 := h2.le
    clear h1 h2
    intro v h
    simp only [List.mem_cons, List.mem_append, or_and_right, exists_or, exists_eq_left] at h
    rcases h with (h | h) | (h | h)
    · exact (i1 v (.inl h)).mono (fun k hk => ⟨_, List.mem_cons_self .., hk⟩) (by omega) (by omega)
    · exact (i2 v (.inl h)).mono (fun k ⟨e, he, hk⟩ => ⟨e, List.mem_cons_of_mem _ he, hk⟩) (by omega) (by omega)
    · exact (i1 v (.inr h)).mono (fun k hk => ⟨_, List.mem_cons_self .., hk⟩) (by omega) (by omega)
    · exact (i2 v (.inr h)).mono (fun k ⟨e, he, hk⟩ => ⟨e, List.mem_cons_of_mem _ he, hk⟩) (by omega) (by omega)
end

theorem single_lab {α : Type} {n name arity e c l n1} {md : α} (hc : CE n e c l n1) :
    ∀ p ∈ (nm name, arity, bvi_let.compile_exp c, md) :: add_metadata md l,
      ∀ v, LI p.2.2.1 v → Good (LL e) n n1 v := by
  intro p hp v hv
  rcases List.mem_cons.1 hp with hp | hp
  · rw [hp] at hv; exact hc.lab v (.inl (LI_compile_exp hv))
  · obtain ⟨q, hq, hp⟩ := mem_add_metadata.1 hp
    rw [hp] at hv; exact hc.lab v (.inr ⟨q, hq, hv⟩)

theorem CP.lab {α : Type} {n ps code n1} : CP (α := α) n ps code n1 →
    ∀ p ∈ code, ∀ v, LI p.2.2.1 v → Good (fun k => ∃ q ∈ ps, LL q.2.2.1 k) n n1 v
  | .nil _ => by simp
  | .cons h1 h2 => by
    have i1 := fun name arity (md : α) => single_lab (name := name) (arity := arity) (md := md) h1
    have i2 := h2.lab
    have l1 := h1.le; have l2 := h2.le
    clear h1 h2
    intro p hp v hv
    rw [← List.cons_append] at hp
    rcases List.mem_append.1 hp with hp | hp
    · exact (i1 _ _ _ p hp v hv).mono (fun k hk => ⟨_, List.mem_cons_self .., hk⟩) (by omega) (by omega)
    · exact (i2 p hp v hv).mono (fun k ⟨e, he, hk⟩ => ⟨e, List.mem_cons_of_mem _ he, hk⟩) (by omega) (by omega)

theorem LI_stubs (s n) : ∀ p ∈ stubs s n, ∀ v, LI p.2.2.1 v → v = s ∨ (68 ≤ v ∧ v ≤ 74) := by
  have hloc : AllocGlobal_location = 68 ∧ ListLength_location = 70 ∧ FromListByte_location = 71 ∧
    ToListByte_location = 72 ∧ SumListLength_location = 73 ∧ ConcatByte_location = 74 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hloc
  simp only [stubs, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl) v h <;>
    simp [AllocGlobal_code, InitGlobals_code, ListLength_code, FromListByte_code, ToListByte_code,
      SumListLength_code, ConcatByte_code, LI_op, LI_call, LI_let, LI_if, LI_var,
      closLang.assign_get_code_label, HOL.EMPTY, l1, l2, l3, l4, l5, l6] at h <;> omega

/-! ### names -/

theorem CP.names {α : Type} {n ps code n1} : CP (α := α) n ps code n1 →
    ∀ v, v ∈ code.map Prod.fst ↔
      (∃ k ∈ ps.map Prod.fst, v = nm k) ∨ (∃ k, v = nm k + 1 ∧ n ≤ k ∧ k < n1)
  | .nil _ => by intro v; simp
  | .cons (n1 := m1) h1 h2 => by
    have i1 := h1.names; have i2 := h2.names
    have l1 := h1.le; have l2 := h2.le
    clear h1 h2
    intro v
    simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append, add_metadata_fst, i1, i2,
      mem_names]
    constructor
    · rintro (h | ⟨k, h, a, b⟩ | ⟨k, hk, h⟩ | ⟨k, h, a, b⟩)
      · exact .inl ⟨_, .inl rfl, h⟩
      · exact .inr ⟨k, h.symm, by omega, by omega⟩
      · exact .inl ⟨k, .inr hk, h⟩
      · exact .inr ⟨k, h, by omega, by omega⟩
    · rintro (⟨k, rfl | hk, h⟩ | ⟨k, h, a, b⟩)
      · exact .inl h
      · exact .inr (.inr (.inl ⟨k, hk, h⟩))
      · by_cases hb : k < m1
        · exact .inr (.inl ⟨k, h.symm, a, hb⟩)
        · exact .inr (.inr (.inr ⟨k, h, Nat.le_of_not_lt hb, b⟩))

theorem names_nodup (n m) : (names n m).Nodup := by
  unfold names
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine (List.nodup_iff_pairwise_ne.1 List.nodup_range').imp ?_
  intro a b h; simp only [nm_eq]; omega

theorem CP.nodup {α : Type} {n ps code n1} : CP (α := α) n ps code n1 →
    (ps.map Prod.fst).Nodup → (code.map Prod.fst).Nodup
  | .nil _ => by simp
  | .cons (name := name) h1 h2 => by
    have i1 := h1.names; have i2 := h2.names; have i3 := h2.nodup
    clear h1 h2
    intro hn
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, List.map_append, add_metadata_fst, i1, List.nodup_cons, List.nodup_append,
      List.mem_append, i2, mem_names]
    refine ⟨?_, names_nodup _ _, i3 hn.2, ?_⟩
    · rintro (⟨k, h, _⟩ | ⟨k, hk, h⟩ | ⟨k, h, _⟩)
      · simp only [nm_eq] at h; omega
      · have : k = name := by simp only [nm_eq] at h; omega
        rw [this] at hk; exact hn.1 hk
      · simp only [nm_eq] at h; omega
    · rintro a ⟨k, ha, _, h1⟩ b (⟨j, _, hb⟩ | ⟨j, hb, h2, _⟩) <;> simp only [nm_eq] at ha hb <;> omega

theorem CP.filter0 {α : Type} {n ps code n1} : CP (α := α) n ps code n1 →
    (code.map Prod.fst).filter (fun v => decide ((v - 80) % 4 = 0)) = (ps.map Prod.fst).map nm
  | .nil _ => by simp
  | .cons h1 h2 => by
    have i1 := h1.names; have i2 := h2.filter0
    clear h1 h2
    simp only [List.map_cons, List.map_append, add_metadata_fst, i1, List.filter_append]
    rw [List.filter_cons_of_pos (by simp only [nm_eq, decide_eq_true_eq]; omega), List.filter_append, i2,
      List.filter_eq_nil_iff.2, List.nil_append]
    intro a ha
    obtain ⟨k, ha, _⟩ := mem_names.1 ha
    simp only [nm_eq] at ha
    simp only [decide_eq_true_eq]; omega

/-! ### compile_list_imp -/

theorem sublist_append {α : Type} (l2 l3 : List α) : ∀ l1 : List α, HOL.IS_SUBLIST (l1 ++ (l2 ++ l3)) l2
  | [] => by
    cases l2 with
    | nil => cases l3 <;> simp [HOL.IS_SUBLIST]
    | cons a l => exact .inl ⟨rfl, (_root_.Aux.isPREFIX_iff _ _).2 (List.prefix_append _ _)⟩
  | x :: l1 => by
    have ih := sublist_append l2 l3 l1
    cases l2 with
    | nil => simp [HOL.IS_SUBLIST]
    | cons a l => exact .inr ih

theorem sublist_append_left {α : Type} (l3 : List α) : ∀ (l1 l2 : List α), HOL.IS_SUBLIST l2 l3 → HOL.IS_SUBLIST (l1 ++ l2) l3
  | [], _, h => h
  | x :: l1, l2, h => by
    have ih := sublist_append_left l3 l1 l2 h
    cases l3 with
    | nil => simp [HOL.IS_SUBLIST]
    | cons a l => exact .inr ih

theorem alookup_skip {α β : Type} {l1 l2 : List (α × β)} {x : α} (h : x ∉ l1.map Prod.fst) :
    HOL.ALOOKUP (l1 ++ l2) x = HOL.ALOOKUP l2 x := by
  induction l1 with
  | nil => rfl
  | cons p l1 ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨a, b⟩ := p
    simp only [List.cons_append, HOL.ALOOKUP]
    rw [if_neg (Ne.symm h.1)]; exact ih h.2

theorem list_imp {α : Type} : ∀ (prog : List (Nat × Nat × bvl.exp × α)) n code n' name arity exp md,
    compile_list n prog = (code, n') → HOL.ALOOKUP prog name = some (arity, exp, md) →
    ∃ n0 c aux n1, compile_exps n0 [exp] = ([c], aux, n1) ∧
      HOL.ALOOKUP (misc.append code) (nm name) = some (arity, bvi_let.compile_exp c, md) ∧
      HOL.IS_SUBLIST ((misc.append code).map (fun (n, a, b, _) => (n, a, b))) (misc.append aux)
  | [], _, _, _, _, _, _, _, _, h => by simp [HOL.ALOOKUP] at h
  | (name1, arity1, e1, md1) :: ps, n, code, n', name, arity, exp, md, hc, h => by
    rcases h1 : compile_exps n [e1] with ⟨c, aux, m⟩
    rcases h2 : compile_list m ps with ⟨d, m2⟩
    obtain ⟨y, hy, hr⟩ := (compile_exps_rel h1).sing
    subst hy
    simp only [compile_list, compile_single, h1, h2, Prod.mk.injEq] at hc
    obtain ⟨hc, _⟩ := hc
    rw [← hc]
    simp only [misc.append_SmartAppend, append_list, List.headD_cons]
    by_cases hn : name1 = name
    · subst hn
      simp only [HOL.ALOOKUP, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨n, y, aux, m, h1, by simp [HOL.ALOOKUP, nm], ?_⟩
      have hm : ∀ l : AuxCode, (add_metadata md1 l).map (fun (n, a, b, _) => (n, a, b)) = l := by
        intro l; simp [add_metadata, HOL.MAP, Function.comp_def]
      simp only [List.map_append, hm, List.append_assoc]
      exact sublist_append _ _ _
    · simp only [HOL.ALOOKUP, if_neg hn] at h
      obtain ⟨n0, c, aux', n1, e1, e2, e3⟩ := list_imp ps m d m2 name arity exp md h2 h
      refine ⟨n0, c, aux', n1, e1, ?_, ?_⟩
      · rw [alookup_skip, e2]
        simp only [List.map_append, add_metadata_fst, hr.names, List.mem_append, List.map_cons, List.map_nil,
          List.mem_singleton, mem_names]
        rintro (h | ⟨k, h, _⟩)
        · simp only [nm_eq] at h
          change 80 + 4 * name = 80 + 4 * name1 at h
          omega
        · simp only [nm_eq] at h; omega
      · rw [List.map_append]; exact sublist_append_left _ _ _ e3

/-! ### conversion to the set notation of the statements -/

theorem bigU {β : Type} (f : β → HOL.set Nat) (l : List β) (v : Nat) :
    HOL.BIGUNION (HOL.LIST_TO_SET (l.map f)) v ↔ ∃ x ∈ l, f x v := by
  constructor
  · rintro ⟨s, hs, hv⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
    exact ⟨x, hx, hv⟩
  · rintro ⟨x, hx, hv⟩
    exact ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, hv⟩

theorem image_nm {S : Nat → Prop} {k v : Nat} (hk : S k) (h : v = nm k) :
    HOL.IMAGE (fun k => bvl_num_stubs + k * bvl_to_bvi_namespaces) S v :=
  ⟨k, by rw [h]; exact (nm_comm k).symm, hk⟩

theorem image_nm_iff {S : Nat → Prop} {v : Nat} :
    HOL.IMAGE (fun k => bvl_num_stubs + k * bvl_to_bvi_namespaces) S v ↔ ∃ k, S k ∧ v = nm k :=
  ⟨fun ⟨k, h, hk⟩ => ⟨k, hk, h.trans (nm_comm k)⟩, fun ⟨_, hk, h⟩ => image_nm hk h⟩

theorem compile_prog_split {s n p t q m} (h : compile_prog s n p = (t, q, m)) :
    ∃ k code, q = stubs (nm s) k ++ code ∧ CP n p code m := by
  rcases hc : compile_list n p with ⟨c, m'⟩
  simp only [compile_prog, hc, Prod.mk.injEq] at h
  obtain ⟨_, h2, h3⟩ := h
  subst h3
  exact ⟨_, _, h2.symm, compile_list_rel hc⟩

end Aux.M11PartF
