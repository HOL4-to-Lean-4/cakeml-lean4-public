import CakeML.Aux.M11PartC.BvlHandleEval

open Classical
noncomputable section
namespace Aux.M11PartC
open HOL bvl bvlProps bvl_handle db_vars

/-! variable bounds -/

abbrev bnd (n : Nat) (e : bvl.exp) : Prop := bvlProps.Aux.bound n e

theorem bVar_iff (m : Nat) (xs : List bvl.exp) : bVarBound m xs ↔ ∀ x ∈ xs, bnd m x := by
  induction xs with
  | nil => simp [bVarBound]
  | cons x xs ih => simp [bVarBound, ih]

theorem bVar_one (m : Nat) (x : bvl.exp) : bVarBound m [x] ↔ bnd m x := by simp [bVar_iff]

theorem bnd_mono_both :
    (∀ x m n, bnd m x → m ≤ n → bnd n x) ∧ (∀ xs m n, bVarBound m xs → m ≤ n → bVarBound n xs) := by
  apply bvl_ind
  · intro v m n h hl; exact Nat.lt_of_lt_of_le h hl
  · intro a b c ha hb hc m n h hl
    exact ⟨ha _ _ h.1 hl, hb _ _ h.2.1 hl, hc _ _ h.2.2 hl⟩
  · intro xs e hxs he m n h hl
    exact ⟨hxs _ _ h.1 hl, he _ _ h.2 (by omega)⟩
  · intro e he m n h hl; exact he _ _ h hl
  · intro a b ha hb m n h hl
    exact ⟨ha _ _ h.1 hl, hb _ _ h.2 (by omega)⟩
  · intro e he m n h hl; exact he _ _ h hl
  · intro t d xs h m n h' hl; exact h _ _ h' hl
  · intro t v m n h hl; exact Nat.lt_of_lt_of_le h hl
  · intro t xs h m n h' hl; exact h _ _ h' hl
  · intro m n h hl; trivial
  · intro x xs hx hxs m n h hl
    exact ⟨hx _ _ h.1 hl, hxs _ _ h.2 hl⟩

theorem bnd_mono {x : bvl.exp} {m n : Nat} (h : bnd m x) (hl : m ≤ n) : bnd n x := bnd_mono_both.1 _ _ _ h hl

theorem bnd_smart (m : Nat) (xs : List bvl.exp) (x : bvl.exp) :
    bnd m (SmartLet xs x) ↔ bnd m (.Let xs x) := by
  cases xs with
  | nil => simp [SmartLet, bnd, bvlProps.Aux.bound, bVarBound]
  | cons a xs => simp [SmartLet]

def longList (zs : List Nat) (n : Nat) : List bvl.exp :=
  GENLIST (fun n =>
      match ALOOKUP (MAPi (fun i x => (x, i)) zs) n with
      | none => .Op (.IntOp (.Const 0)) []
      | some k => .Var k) n

def liveList {α : Type} (fvs : HOL.num_map α) (n : Nat) : List Nat :=
  FILTER (fun n => (sptree.lookup n fvs).isSome) (GENLIST (fun n => n) n)

theorem LetLet_unf {α : Type} (n : Nat) (fvs : HOL.num_map α) (y : bvl.exp) :
    LetLet n fvs y = .Let ((liveList fvs n).map bvl.Var) (SmartLet (longList (liveList fvs n) n) y) := rfl

theorem longList_length (zs : List Nat) (n : Nat) : (longList zs n).length = n := by
  unfold longList; exact _root_.Aux.length_GENLIST _ _

theorem longList_mem {zs : List Nat} {n : Nat} {x : bvl.exp} (h : x ∈ longList zs n) :
    x = .Op (.IntOp (.Const 0)) [] ∨ ∃ k, x = .Var k ∧ k < zs.length := by
  unfold longList at h
  rw [_root_.Aux.GENLIST_eq, List.mem_map] at h
  obtain ⟨i, -, rfl⟩ := h
  split
  · exact Or.inl rfl
  · rename_i k hk
    refine Or.inr ⟨k, rfl, ?_⟩
    have := (ALOOKUP_MAPi_zero zs i).2.1 k hk
    rcases Nat.lt_or_ge k zs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at this; cases this

theorem liveList_lt {α : Type} {fvs : HOL.num_map α} {n i : Nat} (h : i ∈ liveList fvs n) : i < n :=
  ((mem_live fvs n i).1 h).1

theorem longList_bound (zs : List Nat) (n m : Nat) (h : zs.length ≤ m) : bVarBound m (longList zs n) := by
  rw [bVar_iff]
  intro x hx
  rcases longList_mem hx with rfl | ⟨k, rfl, hk⟩
  · exact trivial
  · exact Nat.lt_of_lt_of_le hk h

theorem live_bound {α : Type} (fvs : HOL.num_map α) (n m : Nat) (h : n ≤ m) :
    bVarBound m ((liveList fvs n).map bvl.Var) := by
  rw [bVar_iff]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Nat.lt_of_lt_of_le (liveList_lt hi) h

theorem letlet_inner_bound (zs : List Nat) (n k : Nat) (y : bvl.exp) (h : bnd n y) (hk : zs.length ≤ k) :
    bnd k (SmartLet (longList zs n) y) := by
  rw [bnd_smart]
  refine ⟨longList_bound _ _ _ hk, bnd_mono h ?_⟩
  rw [longList_length]; omega

theorem letlet_bound {α : Type} {m n : Nat} {fvs : HOL.num_map α} {y : bvl.exp} (h : bnd m y) (hn : n ≤ m) :
    bnd m (LetLet n fvs y) := by
  rw [LetLet_unf]
  refine ⟨live_bound _ _ _ hn, ?_⟩
  refine (bnd_smart _ _ _).2 ?_
  refine ⟨longList_bound _ _ _ (by simp), bnd_mono h (by omega)⟩

theorem olls_bound {m n s limit : Nat} {e : bvl.exp} {live : db_var_set} {nr : Prop} (h : bnd m e) (hn : n ≤ m) :
    bnd m (OptionalLetLet_sing e n live s limit nr).1 := by
  unfold OptionalLetLet_sing
  split
  · exact h
  · exact ⟨trivial, letlet_bound h hn⟩

theorem compile_list_length (l n : Nat) (xs : List bvl.exp) : (compile_list l n xs).1.length = xs.length := by
  induction xs with
  | nil => simp [compile_list]
  | cons x xs ih => simp [compile_list, ih]

theorem compile_bound (l : Nat) :
    (∀ x n m, n ≤ m → bnd m (compile_sing l n x).1) ∧ (∀ xs n m, n ≤ m → bVarBound m (compile_list l n xs).1) := by
  apply bvl_ind
  · intro v n m h
    rw [compile_sing]; split
    · rename_i hv; exact Nat.lt_of_lt_of_le hv h
    · exact trivial
  · intro a b c ha hb hc n m h
    rw [compile_sing]
    exact olls_bound ⟨ha _ _ h, hb _ _ h, hc _ _ h⟩ h
  · intro xs e hxs he n m h
    rw [compile_sing]
    split
    · exact he _ _ h
    · refine olls_bound ⟨hxs _ _ h, he _ _ ?_⟩ h
      rw [compile_list_length]; omega
  · intro e he n m h
    rw [compile_sing]
    exact olls_bound (he _ _ h : bnd m _) h
  · intro a b ha hb n m h
    rw [compile_sing]
    dsimp only
    split
    · exact ha _ _ h
    · exact ⟨letlet_bound (ha _ _ h) h, hb _ _ (by omega)⟩
  · intro e he n m h
    rw [compile_sing]
    exact (he _ _ h : bnd m _)
  · intro t d xs hxs n m h
    rw [compile_sing]
    exact olls_bound (hxs _ _ h : bVarBound m _) h
  · intro t v n m h
    rw [compile_sing]; split
    · rename_i hv; exact Nat.lt_of_lt_of_le hv h
    · exact trivial
  · intro o xs hxs n m h
    rw [compile_sing]
    dsimp only
    split
    · exact (hxs _ _ h : bVarBound m _)
    · exact olls_bound (hxs _ _ h : bVarBound m _) h
  · intro n m h
    rw [compile_list]; trivial
  · intro x xs hx hxs n m h
    rw [compile_list]
    exact ⟨hx _ _ h, hxs _ _ h⟩

/-! compile_exp -/

theorem compile_exp_eq' (c a : Nat) (e : bvl.exp) :
    bvl_handle.compile_exp c a e = (compile_sing c a (handle_simp (bvl_const.compile_exp e))).1 := by
  rw [bvl_handle.compile_exp, bvl_handle.compile, compile_list]
  rfl

/-! code labels -/

abbrev gl (e : bvl.exp) (i : Nat) : Prop := bvlProps.get_code_labels e i
abbrev gls (xs : List bvl.exp) (i : Nat) : Prop := bvlProps.Aux.labels xs i

theorem gls_nil (i : Nat) : gls [] i ↔ False := Iff.rfl
theorem gls_cons (x : bvl.exp) (xs : List bvl.exp) (i : Nat) : gls (x :: xs) i ↔ gl x i ∨ gls xs i := Iff.rfl

theorem gls_iff (xs : List bvl.exp) (i : Nat) : gls xs i ↔ ∃ x ∈ xs, gl x i := by
  induction xs with
  | nil => rw [gls_nil]; simp
  | cons x xs ih => rw [gls_cons, ih]; simp

theorem big_iff (xs : List bvl.exp) (i : Nat) :
    BIGUNION (LIST_TO_SET (xs.map get_code_labels)) i ↔ gls xs i := by
  rw [gls_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, h⟩

theorem gl_smart (xs : List bvl.exp) (x : bvl.exp) (i : Nat) : gl (SmartLet xs x) i ↔ gls xs i ∨ gl x i := by
  cases xs with
  | nil => rw [gls_nil, false_or]; exact Iff.rfl
  | cons a xs => exact Iff.rfl

theorem gl_letlet {α : Type} (n : Nat) (fvs : HOL.num_map α) (y : bvl.exp) (i : Nat) :
    gl (LetLet n fvs y) i ↔ gl y i := by
  rw [LetLet_unf]
  show gls _ i ∨ gl _ i ↔ _
  rw [gl_smart, gls_iff, gls_iff]
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩ | h)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact h.elim
    · rcases longList_mem hx with rfl | ⟨k, rfl, hk⟩
      · rcases h with h | h <;> exact h.elim
      · exact h.elim
    · exact h
  · exact fun h => Or.inr (Or.inr h)

theorem gl_olls (e : bvl.exp) (n s limit : Nat) (live : db_var_set) (nr : Prop) (i : Nat) :
    gl (OptionalLetLet_sing e n live s limit nr).1 i ↔ gl e i := by
  unfold OptionalLetLet_sing
  split
  · rfl
  · show gls [] i ∨ gl _ i ↔ _
    rw [gl_letlet, gls_nil, false_or]

theorem compile_gl (l : Nat) :
    (∀ x n i, gl (compile_sing l n x).1 i → gl x i) ∧ (∀ xs n i, gls (compile_list l n xs).1 i → gls xs i) := by
  have hc : ∀ i, gl (.Op (.IntOp (.Const 0)) []) i → False := by
    intro i h; rcases h with h | h <;> exact h
  apply bvl_ind
  · intro v n i
    rw [compile_sing]; split
    · exact id
    · exact fun h => (hc _ h).elim
  · intro a b c ha hb hc n i
    rw [compile_sing, gl_olls]
    rintro ((h | h) | h)
    · exact Or.inl (Or.inl (ha _ _ h))
    · exact Or.inl (Or.inr (hb _ _ h))
    · exact Or.inr (hc _ _ h)
  · intro xs e hxs he n i
    rw [compile_sing]
    split
    · exact fun h => Or.inr (he _ _ h)
    · rw [gl_olls]
      rintro (h | h)
      · exact Or.inl (hxs _ _ h)
      · exact Or.inr (he _ _ h)
  · intro e he n i
    rw [compile_sing, gl_olls]
    exact he _ _
  · intro a b ha hb n i
    rw [compile_sing]
    dsimp only
    split
    · exact fun h => Or.inl (ha _ _ h)
    · rintro (h | h)
      · exact Or.inl (ha _ _ ((gl_letlet _ _ _ _).1 h))
      · exact Or.inr (hb _ _ h)
  · intro e he n i
    rw [compile_sing]
    exact he _ _
  · intro t d xs hxs n i
    rw [compile_sing, gl_olls]
    rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (hxs _ _ h)
  · intro t v n i
    rw [compile_sing]; split
    · exact id
    · exact fun h => (hc _ h).elim
  · intro o xs hxs n i
    rw [compile_sing]
    dsimp only
    split
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (hxs _ _ h)
    · rw [gl_olls]
      rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (hxs _ _ h)
  · intro n i
    rw [compile_list]; exact id
  · intro x xs hx hxs n i
    rw [compile_list]
    rintro (h | h)
    · exact Or.inl (hx _ _ h)
    · exact Or.inr (hxs _ _ h)

theorem adj_gl :
    (∀ x l d, get_code_labels (handle_adj_vars l d x) = get_code_labels x) ∧
    (∀ xs l d, (handle_adj_vars1 l d xs).map get_code_labels = xs.map get_code_labels ∧
      bvlProps.Aux.labels (handle_adj_vars1 l d xs) = bvlProps.Aux.labels xs) := by
  apply bvl_ind <;> intros <;>
    simp_all [handle_adj_vars, handle_adj_vars1, get_code_labels, bvlProps.Aux.labels]

theorem simp_gl : ∀ k,
    (∀ x, handle_size x < k → ∀ i, gl (handle_simp x) i → gl x i) ∧
    (∀ xs, handle_size1 xs < k → ∀ i, gls (handle_simp_list xs) i → gls xs i) ∧
    (∀ x1 x2, handle_size x1 + handle_size x2 < k → ∀ l i,
      gl (make_handle x1 x2 l) i → gl x1 i ∨ gl x2 i) := by
  intro k
  induction k with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro x hk i
      cases x with
      | Var n => rw [handle_simp]; exact id
      | If a b c =>
        simp only [handle_size] at hk
        rw [handle_simp]
        rintro ((h | h) | h)
        · exact Or.inl (Or.inl (ih1 _ (by omega) _ h))
        · exact Or.inl (Or.inr (ih1 _ (by omega) _ h))
        · exact Or.inr (ih1 _ (by omega) _ h)
      | Let xs e =>
        simp only [handle_size] at hk
        rw [handle_simp]
        rintro (h | h)
        · exact Or.inl (ih2 _ (by omega) _ h)
        · exact Or.inr (ih1 _ (by omega) _ h)
      | Raise e =>
        simp only [handle_size] at hk
        rw [handle_simp]
        exact ih1 e (by omega) i
      | Handle a b =>
        simp only [handle_size] at hk
        rw [handle_simp]
        exact ih3 a b (by omega) 0 i
      | Tick e =>
        simp only [handle_size] at hk
        rw [handle_simp]
        exact ih1 e (by omega) i
      | Call t d xs =>
        simp only [handle_size] at hk
        rw [handle_simp]
        rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (ih2 _ (by omega) _ h)
      | Force m n => rw [handle_simp]; exact id
      | Op o xs =>
        simp only [handle_size] at hk
        rw [handle_simp]
        rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (ih2 _ (by omega) _ h)
    · intro xs hk i
      cases xs with
      | nil => rw [handle_simp_list]; exact id
      | cons x xs =>
        simp only [handle_size1] at hk
        rw [handle_simp_list]
        rintro (h | h)
        · exact Or.inl (ih1 _ (by omega) _ h)
        · exact Or.inr (ih2 _ (by omega) _ h)
    · intro x1 x2 hk l i
      have p1 := bvl_handle.Aux.handle_size_pos x1
      have p2 := bvl_handle.Aux.handle_size_pos x2
      have hadj : gl (handle_adj_vars 1 l (handle_simp x2)) i → gl x2 i := by
        unfold gl
        rw [adj_gl.1]
        exact ih1 _ (by omega) i
      have dflt : gl (.Handle (handle_simp x1) (handle_adj_vars 1 l (handle_simp x2))) i → gl x1 i ∨ gl x2 i := by
        rintro (h | h)
        · exact Or.inl (ih1 _ (by omega) _ h)
        · exact Or.inr (hadj h)
      cases x1 with
      | Raise r =>
        rw [make_handle]
        split
        · exact dflt
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact h.elim
          · exact Or.inr (hadj h)
      | Let xs x =>
        rw [make_handle]
        split
        · exact dflt
        · simp only [handle_size] at hk
          rintro (h | h)
          · exact Or.inl (Or.inl (ih2 _ (by omega) _ h))
          · rcases ih3 _ _ (by omega) _ _ h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
      | If a b c =>
        simp only [handle_size] at hk
        have pa := bvl_handle.Aux.handle_size_pos a
        have pb := bvl_handle.Aux.handle_size_pos b
        have pc := bvl_handle.Aux.handle_size_pos c
        rw [make_handle]
        split
        · exact dflt
        · split
          · split
            · exact dflt
            · rintro ((h | h) | h)
              · exact Or.inl (Or.inl (Or.inl (ih1 _ (by omega) _ h)))
              · rcases ih3 _ _ (by omega) _ _ h with h | h
                · exact Or.inl (Or.inl (Or.inr h))
                · exact Or.inr h
              · exact Or.inl (Or.inr (ih1 _ (by omega) _ h))
          · split
            · rintro ((h | h) | h)
              · exact Or.inl (Or.inl (Or.inl (ih1 _ (by omega) _ h)))
              · exact Or.inl (Or.inl (Or.inr (ih1 _ (by omega) _ h)))
              · rcases ih3 _ _ (by omega) _ _ h with h | h
                · exact Or.inl (Or.inr h)
                · exact Or.inr h
            · exact dflt
      | _ =>
        rw [make_handle]
        · exact dflt
        all_goals (intros; simp_all)

end Aux.M11PartC
