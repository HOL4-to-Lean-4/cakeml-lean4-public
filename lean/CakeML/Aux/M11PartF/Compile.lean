import CakeML.Compiler.Backend.BvlToBvi

/-! Relational description of the fuelled compiler of `bvl_to_bvi`. -/

open Classical
noncomputable section
namespace Aux.M11PartF
open bvl_to_bvi backend_common

/-- name of a BVL function in BVI code -/
abbrev nm (k : Nat) : Nat := bvl_num_stubs + bvl_to_bvi_namespaces * k

abbrev AuxCode := List (Nat × Nat × bvi.exp)

mutual
inductive CE : Nat → bvl.exp → bvi.exp → AuxCode → Nat → Prop
  | var (n v) : CE n (.Var v) (.Var v) [] n
  | if_ {n a b c a' b' c' l1 l2 l3 n1 n2 n3} :
      CE n a a' l1 n1 → CE n1 b b' l2 n2 → CE n2 c c' l3 n3 →
      CE n (.If a b c) (.If a' b' c') (l1 ++ l2 ++ l3) n3
  | let0 {n e c1 c2 l1 l2 n1 n2} :
      CL n (destLet e).1 c1 l1 n1 → CE n1 (destLet e).2 c2 l2 n2 →
      CE n (.Let [] e) (.Call 0 (some (nm n2 + 1)) c1 none)
        (l1 ++ l2 ++ [(nm n2 + 1, (destLet e).1.length, bvi_let.compile_exp c2)]) (n2 + 1)
  | let1 {n xs e c1 c2 l1 l2 n1 n2} : xs ≠ [] →
      CL n xs c1 l1 n1 → CE n1 e c2 l2 n2 →
      CE n (.Let xs e) (.Let c1 c2) (l1 ++ l2) n2
  | raise {n e c l n1} : CE n e c l n1 → CE n (.Raise e) (.Raise c) l n1
  | tick {n e c l n1} : CE n e c l n1 → CE n (.Tick e) (.Tick c) l n1
  | force (n loc v) : CE n (.Force loc v) (.Force (nm loc) v) [] n
  | op {n op xs c l n1} : CL n xs c l n1 → CE n (.Op op xs) (compile_op op c) l n1
  | handle {n x1 x2 c1 c2 c3 l1 l2 l3 n1 n2 n3} :
      CL n (destLet x1).1 c1 l1 n1 → CE n1 (destLet x1).2 c2 l2 n2 → CE n2 x2 c3 l3 n3 →
      CE n (.Handle x1 x2) (.Call 0 (some (nm n3 + 1)) c1 (some c3))
        (l1 ++ l2 ++ l3 ++ [(nm n3 + 1, (destLet x1).1.length, bvi_let.compile_exp c2)]) (n3 + 1)
  | call {n ticks dest xs c l n1} : CL n xs c l n1 →
      CE n (.Call ticks dest xs) (.Call ticks (dest.map nm) c none) l n1
inductive CL : Nat → List bvl.exp → List bvi.exp → AuxCode → Nat → Prop
  | nil (n) : CL n [] [] [] n
  | cons {n x xs c cs l1 l2 n1 n2} : CE n x c l1 n1 → CL n1 xs cs l2 n2 →
      CL n (x :: xs) (c :: cs) (l1 ++ l2) n2
end

/-- fuel needed by `compileL` -/
def need : List bvl.exp → Nat
  | [] => 0
  | x :: xs => 1 + max (bvl.exp_size x) (need xs)

theorem size_pos (e : bvl.exp) : 1 ≤ bvl.exp_size e := by
  cases e <;> simp only [bvl.exp_size] <;> omega

theorem need_le_exps : ∀ xs, need xs ≤ bvl.Aux.exps_size xs
  | [] => by simp [need, bvl.Aux.exps_size]
  | x :: xs => by
    have := need_le_exps xs
    simp only [need, bvl.Aux.exps_size]; omega

theorem foldl_add : ∀ (l : List Nat) a, l.foldl (· + ·) a = a + l.foldl (· + ·) 0
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl]; rw [foldl_add l (a + x), foldl_add l (0 + x)]; omega

theorem need_le_sum : ∀ xs, need xs ≤ (xs.map bvl.exp_size).foldl (· + ·) 0 + 1
  | [] => by simp [need]
  | x :: xs => by
    have h := need_le_sum xs
    have hx := size_pos x
    simp only [need, List.map, List.foldl]; rw [foldl_add]; omega

theorem append_nil' {α : Type} : misc.append (misc.app_list.Nil : misc.app_list α) = [] := rfl

theorem append_aux_code {n k : Nat} {c : bvi.exp} :
    misc.append (compile_aux (n, k, c)) = [(nm n + 1, k, bvi_let.compile_exp c)] := by
  simp [compile_aux, misc.append, misc.append_aux]

theorem destLet_size (e : bvl.exp) :
    need (destLet e).1 ≤ bvl.exp_size e ∧ bvl.exp_size (destLet e).2 ≤ bvl.exp_size e := by
  have hp := size_pos e
  cases e <;> simp only [destLet, need, bvl.exp_size] at * <;> try omega
  rename_i xs b
  have := need_le_exps xs
  omega

theorem compile_rel : ∀ fuel,
    (∀ n e, bvl.exp_size e ≤ fuel →
      CE n e (compileE fuel n e).1 (misc.append (compileE fuel n e).2.1) (compileE fuel n e).2.2) ∧
    (∀ n es, need es ≤ fuel →
      CL n es (compileL fuel n es).1 (misc.append (compileL fuel n es).2.1) (compileL fuel n es).2.2) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro n e h; have := size_pos e; omega
    · intro n es h
      cases es with
      | nil => exact .nil n
      | cons x xs => simp only [need] at h; omega
  | succ f ih =>
    obtain ⟨iE, iL⟩ := ih
    constructor
    · intro n e h
      cases e with
      | Var v => exact .var n v
      | If a b c =>
        simp only [bvl.exp_size] at h
        simp only [compileE, misc.append_SmartAppend]
        exact .if_ (iE _ _ (by omega)) (iE _ _ (by omega)) (iE _ _ (by omega))
      | Let xs e =>
        simp only [bvl.exp_size] at h
        have hn := need_le_exps xs
        have hd := destLet_size e
        have hp := size_pos e
        cases xs with
        | nil =>
          simp only [compileE, misc.append_SmartAppend, append_aux_code, List.isEmpty, if_true]
          exact .let0 (iL _ _ (by omega)) (iE _ _ (by omega))
        | cons x xs =>
          simp only [compileE, misc.append_SmartAppend, List.isEmpty, Bool.false_eq_true, if_false]
          exact .let1 (by simp) (iL _ _ (by omega)) (iE _ _ (by omega))
      | Raise e =>
        simp only [bvl.exp_size] at h
        exact .raise (iE _ _ (by omega))
      | Tick e =>
        simp only [bvl.exp_size] at h
        exact .tick (iE _ _ (by omega))
      | Force a b => exact .force n a b
      | Op op xs =>
        simp only [bvl.exp_size] at h
        have hn := need_le_exps xs
        exact .op (iL _ _ (by omega))
      | Call t d xs =>
        simp only [bvl.exp_size] at h
        have hn := need_le_exps xs
        exact .call (iL _ _ (by omega))
      | Handle x1 x2 =>
        simp only [bvl.exp_size] at h
        have hd := destLet_size x1
        simp only [compileE, misc.append_SmartAppend, append_aux_code]
        exact .handle (iL _ _ (by omega)) (iE _ _ (by omega)) (iE _ _ (by omega))
    · intro n es h
      cases es with
      | nil => exact .nil n
      | cons x xs =>
        simp only [need] at h
        simp only [compileL, misc.append_SmartAppend]
        exact .cons (iE _ _ (by omega)) (iL _ _ (by omega))

theorem compile_exps_rel {n es c aux n1} (h : compile_exps n es = (c, aux, n1)) :
    CL n es c (misc.append aux) n1 := by
  have := (compile_rel ((es.map bvl.exp_size).foldl (· + ·) 0 + 1)).2 n es (need_le_sum es)
  change compileL _ n es = _ at h
  rw [h] at this; exact this

theorem compile_sing_rel {n e c aux n1} (h : compile_exps_sing n e = (c, aux, n1)) :
    CE n e c (misc.append aux) n1 := by
  have := (compile_rel (bvl.exp_size e + 1)).1 n e (by omega)
  change compileE _ n e = _ at h
  rw [h] at this; exact this

mutual
theorem CE.le {n e c l n1} : CE n e c l n1 → n ≤ n1
  | .var _ _ => Nat.le_refl _
  | .if_ h1 h2 h3 => Nat.le_trans h1.le (Nat.le_trans h2.le h3.le)
  | .let0 h1 h2 => Nat.le_trans h1.le (Nat.le_trans h2.le (Nat.le_succ _))
  | .let1 _ h1 h2 => Nat.le_trans h1.le h2.le
  | .raise h => h.le
  | .tick h => h.le
  | .force _ _ _ => Nat.le_refl _
  | .op h => h.le
  | .handle h1 h2 h3 => Nat.le_trans h1.le (Nat.le_trans h2.le (Nat.le_trans h3.le (Nat.le_succ _)))
  | .call h => h.le
theorem CL.le {n e c l n1} : CL n e c l n1 → n ≤ n1
  | .nil _ => Nat.le_refl _
  | .cons h1 h2 => Nat.le_trans h1.le h2.le
end

theorem CL.length {n e c l n1} : CL n e c l n1 → c.length = e.length
  | .nil _ => rfl
  | .cons _ h2 => by simp [h2.length]

theorem CL.sing {n e c l n1} (h : CL n [e] c l n1) : ∃ y, c = [y] ∧ CE n e y l n1 := by
  cases h with
  | cons h1 h2 => cases h2; exact ⟨_, rfl, by simpa using h1⟩

/-- the auxiliary names are exactly the names `nm k + 1` with `k` in the used interval, ascending -/
def names (n m : Nat) : List Nat := (List.range' n (m - n)).map (fun k => nm k + 1)

theorem names_append {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : names a b ++ names b c = names a c := by
  unfold names
  rw [← List.map_append]
  congr 1
  have e1 : c - a = (b - a) + (c - b) := by omega
  have e2 : b = a + (b - a) := by omega
  rw [e1, ← List.range'_append_1]
  congr 2

theorem names_succ {a b : Nat} (h : a ≤ b) : names a (b + 1) = names a b ++ [nm b + 1] := by
  rw [← names_append h (Nat.le_succ b)]
  simp [names]

mutual
theorem CE.names {n e c l n1} : CE n e c l n1 → l.map Prod.fst = names n n1
  | .var _ _ => by simp [Aux.M11PartF.names]
  | .if_ h1 h2 h3 => by
    simp only [List.map_append, h1.names, h2.names, h3.names]
    rw [names_append h1.le h2.le, names_append (Nat.le_trans h1.le h2.le) h3.le]
  | .let0 h1 h2 => by
    simp only [List.map_append, h1.names, h2.names, List.map]
    rw [names_append h1.le h2.le, names_succ (Nat.le_trans h1.le h2.le)]
  | .let1 _ h1 h2 => by
    simp only [List.map_append, h1.names, h2.names]
    rw [names_append h1.le h2.le]
  | .raise h => h.names
  | .tick h => h.names
  | .force _ _ _ => by simp [Aux.M11PartF.names]
  | .op h => h.names
  | .handle h1 h2 h3 => by
    simp only [List.map_append, h1.names, h2.names, h3.names, List.map]
    have h12 := Nat.le_trans h1.le h2.le
    rw [names_append h1.le h2.le, names_append h12 h3.le, names_succ (Nat.le_trans h12 h3.le)]
  | .call h => h.names
theorem CL.names {n e c l n1} : CL n e c l n1 → l.map Prod.fst = names n n1
  | .nil _ => by simp [Aux.M11PartF.names]
  | .cons h1 h2 => by
    simp only [List.map_append, h1.names, h2.names]
    rw [names_append h1.le h2.le]
end

theorem mem_names {n m x : Nat} : x ∈ names n m ↔ ∃ k, nm k + 1 = x ∧ n ≤ k ∧ k < m := by
  simp only [names, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨k, h, rfl⟩; exact ⟨k, rfl, by omega⟩
  · rintro ⟨k, rfl, h⟩; exact ⟨k, by omega, rfl⟩

/-! ### compile_single and compile_list -/

/-- relational view of `compile_list` -/
inductive CP {α : Type} : Nat → List (Nat × Nat × bvl.exp × α) → List (Nat × Nat × bvi.exp × α) → Nat → Prop
  | nil (n) : CP n [] [] n
  | cons {n name arity e md c l n1 ps code n2} : CE n e c l n1 → CP n1 ps code n2 →
      CP n ((name, arity, e, md) :: ps)
        ((nm name, arity, bvi_let.compile_exp c, md) :: (add_metadata md l ++ code)) n2

theorem append_list {α : Type} (l : List α) : misc.append (.List l) = l := by
  simp [misc.append, misc.append_aux]

theorem compile_single_rel {α : Type} {n name arity e} {md : α} {code n1}
    (h : compile_single n (name, arity, e, md) = (code, n1)) :
    ∃ c l, CE n e c l n1 ∧
      misc.append code = (nm name, arity, bvi_let.compile_exp c, md) :: add_metadata md l := by
  rcases hc : compile_exps n [e] with ⟨c, aux, m⟩
  simp only [compile_single, hc, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨y, rfl, hy⟩ := (compile_exps_rel hc).sing
  refine ⟨y, _, hy, ?_⟩
  simp [misc.append_SmartAppend, append_list]

theorem compile_list_rel {α : Type} : ∀ {ps : List (Nat × Nat × bvl.exp × α)} {n code n1},
    compile_list n ps = (code, n1) → CP n ps (misc.append code) n1
  | [], n, code, n1, h => by
    simp only [compile_list, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil _
  | (name, arity, e, md) :: ps, n, code, n1, h => by
    rcases h1 : compile_single n (name, arity, e, md) with ⟨c1, m1⟩
    rcases h2 : compile_list m1 ps with ⟨c2, m2⟩
    simp only [compile_list, h1, h2, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨c, l, hc, he⟩ := compile_single_rel h1
    rw [misc.append_SmartAppend, he]
    exact .cons hc (compile_list_rel h2)

theorem CP.le {α : Type} {n ps code n1} : CP (α := α) n ps code n1 → n ≤ n1
  | .nil _ => Nat.le_refl _
  | .cons h1 h2 => Nat.le_trans h1.le h2.le

theorem add_metadata_fst {α β γ δ : Type} (md : δ) (l : List (α × β × γ)) :
    (add_metadata md l).map Prod.fst = l.map Prod.fst := by
  simp [add_metadata, HOL.MAP]

end Aux.M11PartF
