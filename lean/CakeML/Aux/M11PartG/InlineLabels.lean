import CakeML.Aux.M11PartG.InlineAux

open Classical
noncomputable section
namespace Aux.M11PartG
open HOL bvl bvlSem bvl_inline backend_common misc bvlProps

theorem dest_op_some {α : Type} {e : bvl.exp} {ys : List α} {op : closLang.op}
    (h : dest_op e ys = some op) : ∃ xs, e = .Op op xs ∧ var_list 0 xs ys := by
  cases e <;> simp only [dest_op, reduceCtorEq] at h
  split at h
  · cases h; exact ⟨_, rfl, by assumption⟩
  · cases h

theorem var_list_labels {α : Type} (xs : List bvl.exp) (k : Nat) : ∀ (n : Nat) (ys : List α),
    var_list n xs ys → ¬ bvlProps.Aux.labels xs k := by
  induction xs with
  | nil => intro n ys _ h; rw [bvlProps.Aux.labels] at h; exact h
  | cons x xs ih =>
    intro n ys h hk
    cases x <;> cases ys <;> simp only [var_list] at h
    rw [bvlProps.Aux.labels, get_code_labels] at hk
    rcases hk with hk | hk
    · exact hk
    · exact ih _ _ h.2 hk

mutual
theorem let_op_one_labels (e : bvl.exp) (k : Nat) :
    get_code_labels (let_op_one e) k ↔ get_code_labels e k := by
  match e with
  | .Var v => rw [let_op_one]
  | .If a b c =>
    have h1 := let_op_one_labels a k
    have h2 := let_op_one_labels b k
    have h3 := let_op_one_labels c k
    rw [let_op_one, get_code_labels, get_code_labels]
    simp only [UNION, h1, h2, h3]
  | .Let xs e =>
    have h1 := let_op_list_labels xs k
    have h2 := let_op_one_labels e k
    rw [let_op_one]
    split
    · rename_i op h
      obtain ⟨zs, h, hv⟩ := dest_op_some h
      rw [h, labels_op] at h2
      have h3 := var_list_labels zs k 0 _ hv
      rw [labels_op, get_code_labels]
      simp only [UNION] at h2 ⊢
      rw [h1, ← h2]
      simp [h3, or_comm]
    · rw [get_code_labels, get_code_labels]
      simp only [UNION, h1, h2]
  | .Raise e =>
    have h1 := let_op_one_labels e k
    rw [let_op_one, get_code_labels, get_code_labels]; exact h1
  | .Handle a b =>
    have h1 := let_op_one_labels a k
    have h2 := let_op_one_labels b k
    rw [let_op_one, get_code_labels, get_code_labels]
    simp only [UNION, h1, h2]
  | .Op op xs =>
    have h1 := let_op_list_labels xs k
    rw [let_op_one, labels_op, labels_op]
    simp only [UNION, h1]
  | .Tick e =>
    have h1 := let_op_one_labels e k
    rw [let_op_one, get_code_labels, get_code_labels]; exact h1
  | .Force m n => rw [let_op_one]
  | .Call t d xs =>
    have h1 := let_op_list_labels xs k
    rw [let_op_one]
    unfold get_code_labels
    simp only [UNION, h1]
theorem let_op_list_labels (xs : List bvl.exp) (k : Nat) :
    bvlProps.Aux.labels (let_op_list xs) k ↔ bvlProps.Aux.labels xs k := by
  match xs with
  | [] => rw [let_op_list]
  | x :: xs =>
    have h1 := let_op_one_labels x k
    have h2 := let_op_list_labels xs k
    rw [let_op_list, bvlProps.Aux.labels, bvlProps.Aux.labels]
    simp only [UNION, h1, h2]
end

mutual
theorem remove_ticks_sing_labels (e : bvl.exp) (k : Nat) :
    get_code_labels (remove_ticks_sing e) k ↔ get_code_labels e k := by
  match e with
  | .Var v => rw [remove_ticks_sing]
  | .If a b c =>
    have h1 := remove_ticks_sing_labels a k
    have h2 := remove_ticks_sing_labels b k
    have h3 := remove_ticks_sing_labels c k
    rw [remove_ticks_sing, get_code_labels, get_code_labels]
    simp only [UNION, h1, h2, h3]
  | .Let xs e =>
    have h1 := remove_ticks_list_labels xs k
    have h2 := remove_ticks_sing_labels e k
    rw [remove_ticks_sing, get_code_labels, get_code_labels]
    simp only [UNION, h1, h2]
  | .Raise e =>
    have h1 := remove_ticks_sing_labels e k
    rw [remove_ticks_sing, get_code_labels, get_code_labels]; exact h1
  | .Handle a b =>
    have h1 := remove_ticks_sing_labels a k
    have h2 := remove_ticks_sing_labels b k
    rw [remove_ticks_sing, get_code_labels, get_code_labels]
    simp only [UNION, h1, h2]
  | .Op op xs =>
    have h1 := remove_ticks_list_labels xs k
    rw [remove_ticks_sing, labels_op, labels_op]
    simp only [UNION, h1]
  | .Tick e =>
    have h1 := remove_ticks_sing_labels e k
    rw [remove_ticks_sing, h1, get_code_labels]
  | .Force m n => rw [remove_ticks_sing]
  | .Call t d xs =>
    have h1 := remove_ticks_list_labels xs k
    rw [remove_ticks_sing]
    unfold get_code_labels
    simp only [UNION, h1]
theorem remove_ticks_list_labels (xs : List bvl.exp) (k : Nat) :
    bvlProps.Aux.labels (remove_ticks_list xs) k ↔ bvlProps.Aux.labels xs k := by
  match xs with
  | [] => rw [remove_ticks_list]
  | x :: xs =>
    have h1 := remove_ticks_sing_labels x k
    have h2 := remove_ticks_list_labels xs k
    rw [remove_ticks_list, bvlProps.Aux.labels, bvlProps.Aux.labels]
    simp only [UNION, h1, h2]
end

/-- Labels of the bodies of an inlining environment. -/
def csLabels {α : Type} (cs : HOL.num_map (α × bvl.exp)) (k : Nat) : Prop :=
  ∃ n p, sptree.lookup n cs = some p ∧ get_code_labels p.2 k

mutual
theorem tick_inline_sing_labels {α : Type} (cs : HOL.num_map (α × bvl.exp)) (e : bvl.exp) (k : Nat)
    (h : get_code_labels (tick_inline_sing cs e) k) : get_code_labels e k ∨ csLabels cs k := by
  match e with
  | .Var v => rw [tick_inline_sing] at h; exact Or.inl h
  | .If a b c =>
    have h1 := tick_inline_sing_labels cs a k
    have h2 := tick_inline_sing_labels cs b k
    have h3 := tick_inline_sing_labels cs c k
    rw [tick_inline_sing, get_code_labels] at h
    rw [get_code_labels]
    simp only [UNION] at h ⊢
    grind
  | .Let xs e =>
    have h1 := tick_inline_list_labels cs xs k
    have h2 := tick_inline_sing_labels cs e k
    rw [tick_inline_sing, get_code_labels] at h
    rw [get_code_labels]
    simp only [UNION] at h ⊢
    grind
  | .Raise e =>
    have h1 := tick_inline_sing_labels cs e k
    rw [tick_inline_sing, get_code_labels] at h
    rw [get_code_labels]
    exact h1 h
  | .Handle a b =>
    have h1 := tick_inline_sing_labels cs a k
    have h2 := tick_inline_sing_labels cs b k
    rw [tick_inline_sing, get_code_labels] at h
    rw [get_code_labels]
    simp only [UNION] at h ⊢
    grind
  | .Op op xs =>
    have h1 := tick_inline_list_labels cs xs k
    rw [tick_inline_sing, labels_op] at h
    rw [labels_op]
    simp only [UNION] at h ⊢
    grind
  | .Tick e =>
    have h1 := tick_inline_sing_labels cs e k
    rw [tick_inline_sing, get_code_labels] at h
    rw [get_code_labels]
    exact h1 h
  | .Force m n => rw [tick_inline_sing] at h; exact Or.inl h
  | .Call t d xs =>
    have h1 := tick_inline_list_labels cs xs k
    have call : get_code_labels (.Call t d (tick_inline_list cs xs)) k →
        get_code_labels (.Call t d xs) k ∨ csLabels cs k := by
      intro h
      unfold get_code_labels at h ⊢
      simp only [UNION] at h ⊢
      grind
    unfold tick_inline_sing at h
    split at h
    · exact call h
    · split at h
      · exact call h
      · rename_i n _ _ code hl
        rw [get_code_labels, mk_tick_code_labels] at h
        rcases h with h | h
        · rcases h1 h with h | h
          · left; unfold get_code_labels; simp only [UNION]; grind
          · exact Or.inr h
        · exact Or.inr ⟨n, _, hl, h⟩
theorem tick_inline_list_labels {α : Type} (cs : HOL.num_map (α × bvl.exp)) (xs : List bvl.exp)
    (k : Nat) (h : bvlProps.Aux.labels (tick_inline_list cs xs) k) :
    bvlProps.Aux.labels xs k ∨ csLabels cs k := by
  match xs with
  | [] => rw [tick_inline_list] at h; exact Or.inl h
  | x :: xs =>
    have h1 := tick_inline_sing_labels cs x k
    have h2 := tick_inline_list_labels cs xs k
    rw [tick_inline_list, bvlProps.Aux.labels] at h
    rw [bvlProps.Aux.labels]
    simp only [UNION] at h ⊢
    grind
end

theorem csLabels_iff {α : Type} (cs : HOL.num_map (α × bvl.exp)) (k : Nat) :
    BIGUNION (LIST_TO_SET ((sptree.toList cs).map (fun p => get_code_labels p.2))) k ↔
      csLabels cs k := by
  simp only [BIGUNION, LIST_TO_SET, List.mem_map, csLabels]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hk⟩
    obtain ⟨n, hn⟩ := (_root_.Aux.mem_toList _ _).mp hp
    exact ⟨n, p, hn, hk⟩
  · rintro ⟨n, p, hn, hk⟩
    exact ⟨_, ⟨p, (_root_.Aux.mem_toList _ _).mpr ⟨n, hn⟩, rfl⟩, hk⟩

/-- Labels of the bodies of a program. -/
def progLabels {α : Type} (xs : List (Nat × Nat × bvl.exp × α)) (k : Nat) : Prop :=
  ∃ p, p ∈ xs ∧ get_code_labels p.2.2.1 k

theorem progLabels_iff {α : Type} (xs : List (Nat × Nat × bvl.exp × α)) (k : Nat) :
    BIGUNION (LIST_TO_SET (xs.map (fun p => get_code_labels p.2.2.1))) k ↔ progLabels xs k := by
  simp only [BIGUNION, LIST_TO_SET, List.mem_map, progLabels]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hk⟩; exact ⟨p, hp, hk⟩
  · rintro ⟨p, hp, hk⟩; exact ⟨_, ⟨p, hp, rfl⟩, hk⟩

theorem tick_all_labels {α : Type} (limit : Nat) (t : List (Nat × Nat × bvl.exp × α)) (k : Nat) :
    ∀ cs, progLabels (tick_inline_all limit cs t []).2 k → progLabels t k ∨ csLabels cs k := by
  induction t with
  | nil => rintro cs ⟨p, hp, _⟩; rw [tick_all_nil] at hp; cases hp
  | cons q t ih =>
    obtain ⟨n, ar, e, md⟩ := q
    rintro cs ⟨p, hp, hk⟩
    rw [tick_all_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rcases tick_inline_sing_labels cs e k hk with h | h
      · exact Or.inl ⟨_, List.mem_cons_self, h⟩
      · exact Or.inr h
    · rcases ih _ ⟨p, hp, hk⟩ with ⟨p, hp, hk⟩ | ⟨m, p, hp, hk⟩
      · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, hk⟩
      · rcases lookup_nextCs _ _ _ _ _ _ _ hp with h | ⟨rfl, rfl⟩
        · exact Or.inr ⟨m, p, h, hk⟩
        · rcases tick_inline_sing_labels cs e k hk with h | h
          · exact Or.inl ⟨_, List.mem_cons_self, h⟩
          · exact Or.inr h

end Aux.M11PartG
