import CakeML.Candle.Overloading.Syntax.HolSyntaxRenamingTyvar

/-! Helpers for `HolSyntaxCyclicity`: overriding substitutions, weights of substitutions and
infinite chains. They do not depend on the definitions of that module, which imports this file. -/

noncomputable section
open Classical
namespace Aux.M15PartA
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar

/-- Override `u` on the variables `V` by the values of `s`. -/
def override (V : List mlstring) (s u : Subst) : Subst :=
  V.map (fun x => (TYPE_SUBST s (Tyvar x), Tyvar x)) ++ u

theorem override_in (V : List mlstring) (s u : Subst) (x : mlstring) (hx : x ∈ V) :
    TYPE_SUBST (override V s u) (Tyvar x) = TYPE_SUBST s (Tyvar x) := by
  induction V with
  | nil => simp at hx
  | cons a V ih =>
    by_cases he : a = x
    · subst a
      simp [override, TYPE_SUBST, holSyntaxLib.REV_ASSOCD]
    · have hm := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm he))
      simpa [override, TYPE_SUBST, holSyntaxLib.REV_ASSOCD, he] using hm

theorem override_out (V : List mlstring) (s u : Subst) (x : mlstring) (hx : x ∉ V) :
    TYPE_SUBST (override V s u) (Tyvar x) = TYPE_SUBST u (Tyvar x) := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    have ha : a ≠ x := fun h => hx (by simp [h])
    have hm := ih (fun h => hx (by simp [h]))
    simpa [override, TYPE_SUBST, holSyntaxLib.REV_ASSOCD, ha] using hm

/-- Variables of an instance of a node. -/
theorem LR_FV (p : Node) (s : Subst) (hp : is_const_or_type p) :
    LIST_TO_SET (FV (LR_TYPE_SUBST s p)) =
      (fun v => ∃ x, MEM x (FV p) ∧ MEM v (tyvars (TYPE_SUBST s (Tyvar x)))) := by
  cases p with
  | inl t => simpa [LR_TYPE_SUBST, SUM_MAP, FV, TYPE_SUBST] using tyvars_TYPE_SUBST t s
  | inr t =>
    cases t with
    | Const c t =>
      simpa [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, FV, tvars, TYPE_SUBST]
        using tyvars_TYPE_SUBST t s
    | _ => simp [is_const_or_type] at hp

/-! ### Weights of substitutions -/

/-- Total size of the values of `r` on the variables `V`. -/
def weight (r : Subst) (V : List mlstring) : Nat :=
  SUM (V.map (fun v => type_size' (TYPE_SUBST r (Tyvar v))))

theorem sum_append (xs ys : List Nat) : SUM (xs ++ ys) = SUM xs + SUM ys := by
  induction xs with
  | nil => simp [SUM]
  | cons x xs ih => simp only [List.cons_append, SUM, ih]; omega

theorem sum_sub {α : Type} (f : α → Nat) (xs ys : List α) (hn : xs.Nodup) (hs : ∀ x ∈ xs, x ∈ ys) :
    SUM (xs.map f) ≤ SUM (ys.map f) := by
  induction xs generalizing ys with
  | nil => simp [SUM]
  | cons a xs ih =>
    obtain ⟨l, m, rfl⟩ := List.append_of_mem (hs a (by simp))
    have hn' := List.nodup_cons.mp hn
    have hh := ih (l ++ m) hn'.2 (by
      intro x hx
      have hxm := hs x (by simp [hx])
      have hxa : x ≠ a := fun h => hn'.1 (h ▸ hx)
      simpa [hxa] using hxm)
    simp only [List.map_append, sum_append, List.map_cons, SUM] at hh ⊢
    omega

theorem sum_flat {α β : Type} (f : β → Nat) (g : α → List β) (h : α → Nat) (xs : List α)
    (hb : ∀ x ∈ xs, SUM ((g x).map f) ≤ h x) : SUM ((xs.flatMap g).map f) ≤ SUM (xs.map h) := by
  induction xs with
  | nil => simp [SUM]
  | cons a xs ih =>
    have h1 := hb a (by simp)
    have h2 := ih (fun x hx => hb x (by simp [hx]))
    simp only [List.flatMap_cons, List.map_append, sum_append, List.map_cons, SUM]
    omega

theorem sum_flat_lt {α β : Type} (f : β → Nat) (g : α → List β) (h : α → Nat) (xs : List α)
    (hb : ∀ x ∈ xs, SUM ((g x).map f) ≤ h x) (a : α) (ha : a ∈ xs) (hlt : SUM ((g a).map f) < h a) :
    SUM ((xs.flatMap g).map f) < SUM (xs.map h) := by
  obtain ⟨l, m, rfl⟩ := List.append_of_mem ha
  have h1 := sum_flat f g h l (fun x hx => hb x (by simp [hx]))
  have h2 := sum_flat f g h m (fun x hx => hb x (by simp [hx]))
  simp only [List.flatMap_append, List.flatMap_cons, List.map_append, sum_append, List.map_cons, SUM]
  omega

theorem type_size_pos (t : type) : 0 < type_size' t := by
  cases t <;> simp only [type_size'] <;> omega

theorem weight_type (r : Subst) (t : type) :
    weight r (tyvars t) ≤ type_size' (TYPE_SUBST r t) ∧
      ∀ c ts, t = Tyapp c ts → weight r (tyvars t) < type_size' (TYPE_SUBST r t) := by
  induction t using _root_.Aux.M14PartA.tyInd with
  | var a => exact ⟨by simp [weight, tyvars, SUM], by intro c ts h; contradiction⟩
  | app n ts ih =>
    have hlt : weight r (tyvars (Tyapp n ts)) < type_size' (TYPE_SUBST r (Tyapp n ts)) := by
      have h1 := sum_sub (fun v => type_size' (TYPE_SUBST r (Tyvar v))) (tyvars (Tyapp n ts))
        (ts.flatMap tyvars) ((_root_.Aux.ALL_DISTINCT_iff _).mp (tyvars_ALL_DISTINCT _)) (by
          intro x hx
          obtain ⟨t, ht, hx⟩ := overloading_holSyntaxExtra.Aux.mem_app.mp hx
          exact List.mem_flatMap.mpr ⟨t, ht, hx⟩)
      have h2 := sum_flat (fun v => type_size' (TYPE_SUBST r (Tyvar v))) tyvars
        (fun t => type_size' (TYPE_SUBST r t)) ts (fun t ht => (ih t ht).1)
      have h3 := type1_size'_SUM_MAP (MAP (TYPE_SUBST r) ts)
      simp only [MAP, List.map_map, LENGTH, List.length_map, Function.comp_def] at h3
      simp only [weight, TYPE_SUBST, type_size', MAP] at h1 h2 ⊢
      omega
    exact ⟨Nat.le_of_lt hlt, fun _ _ _ => hlt⟩

theorem weight_le (r s a : Subst) (V W : List mlstring) (hW : W.Nodup)
    (hc : ∀ w ∈ W, ∃ v ∈ V, w ∈ tyvars (TYPE_SUBST s (Tyvar v)))
    (ha : ∀ v ∈ V, TYPE_SUBST r (TYPE_SUBST s (Tyvar v)) = TYPE_SUBST a (Tyvar v)) :
    weight r W ≤ weight a V := by
  refine Nat.le_trans (sum_sub _ W (V.flatMap (fun v => tyvars (TYPE_SUBST s (Tyvar v)))) hW ?_)
    (sum_flat _ _ _ V ?_)
  · intro w hw
    obtain ⟨v, hv, hw⟩ := hc w hw
    exact List.mem_flatMap.mpr ⟨v, hv, hw⟩
  · intro v hv
    rw [← ha v hv]
    exact (weight_type r _).1

/-- Factoring through a substitution that is not an injective renaming strictly loses weight. -/
theorem weight_lt (r s a : Subst) (V W : List mlstring) (hW : W.Nodup)
    (hc : ∀ w ∈ W, ∃ v ∈ V, w ∈ tyvars (TYPE_SUBST s (Tyvar v)))
    (ha : ∀ v ∈ V, TYPE_SUBST r (TYPE_SUBST s (Tyvar v)) = TYPE_SUBST a (Tyvar v))
    (hn : ¬ ((∀ x, MEM x V → ∃ y, TYPE_SUBST s (Tyvar x) = Tyvar y) ∧
      ∀ x y, MEM x V ∧ MEM y V ∧ TYPE_SUBST s (Tyvar x) = TYPE_SUBST s (Tyvar y) → x = y)) :
    weight r W < weight a V := by
  by_cases hv : ∀ x, MEM x V → ∃ y, TYPE_SUBST s (Tyvar x) = Tyvar y
  · have hi : ¬ ∀ x y, MEM x V ∧ MEM y V ∧ TYPE_SUBST s (Tyvar x) = TYPE_SUBST s (Tyvar y) → x = y :=
      fun h => hn ⟨hv, h⟩
    have hex : ∃ x y, x ∈ V ∧ y ∈ V ∧ TYPE_SUBST s (Tyvar x) = TYPE_SUBST s (Tyvar y) ∧ x ≠ y := by
      apply Classical.byContradiction
      intro h
      apply hi
      rintro x y ⟨hx, hy, he⟩
      exact Classical.byContradiction fun hne => h ⟨x, y, hx, hy, he, hne⟩
    obtain ⟨x, y, hx, hy, he, hne⟩ := hex
    obtain ⟨l, m, rfl⟩ := List.append_of_mem hx
    have hyr : y ∈ l ++ m := by simpa [Ne.symm hne] using hy
    have h1 := weight_le r s a (l ++ m) W hW (by
      intro w hw
      obtain ⟨v, hv, hw⟩ := hc w hw
      by_cases hvx : v = x
      · subst v
        exact ⟨y, hyr, by rw [← he]; exact hw⟩
      · exact ⟨v, by simpa [hvx] using hv, hw⟩)
      (fun v hv => ha v (by
        rcases List.mem_append.mp hv with h | h <;> simp [h]))
    have hpos := type_size_pos (TYPE_SUBST a (Tyvar x))
    simp only [weight, List.map_append, sum_append, List.map_cons, SUM] at h1 ⊢
    omega
  · have hex : ∃ x ∈ V, ∃ c ts, TYPE_SUBST s (Tyvar x) = Tyapp c ts := by
      apply Classical.byContradiction
      intro h
      apply hv
      intro x hx
      cases he : TYPE_SUBST s (Tyvar x) with
      | Tyvar y => exact ⟨y, rfl⟩
      | Tyapp c ts => exact False.elim (h ⟨x, hx, c, ts, he⟩)
    obtain ⟨x, hx, c, ts, he⟩ := hex
    refine Nat.lt_of_le_of_lt (sum_sub _ W (V.flatMap (fun v => tyvars (TYPE_SUBST s (Tyvar v)))) hW ?_)
      (sum_flat_lt _ _ _ V ?_ x hx ?_)
    · intro w hw
      obtain ⟨v, hv, hw⟩ := hc w hw
      exact List.mem_flatMap.mpr ⟨v, hv, hw⟩
    · intro v hv
      rw [← ha v hv]
      exact (weight_type r _).1
    · rw [← ha x hx]
      exact (weight_type r _).2 c ts he

/-! ### Infinite chains -/

theorem tc_first {α : Type} (R : α → α → Prop) (x z : α) (h : TC R x z) :
    ∃ y, R x y ∧ (y = z ∨ TC R y z) := by
  induction h with
  | base x y h => exact ⟨y, h, Or.inl rfl⟩
  | step x y z _ hyz ih _ =>
    obtain ⟨u, hu, rfl | huy⟩ := ih
    · exact ⟨u, hu, Or.inr hyz⟩
    · exact ⟨u, hu, Or.inr (TC.step _ _ _ huy hyz)⟩

theorem not_terminating_chain {α : Type} (R : α → α → Prop) (h : ¬ terminating (TC R)) :
    ∃ f : Nat → α, ∀ i, R (f i) (f (i+1)) := by
  have hB : ∃ B : α → Prop, (∃ w, B w) ∧ ∀ x, B x → ∃ y, TC R x y ∧ B y := by
    apply Classical.byContradiction
    intro hn
    apply h
    intro B hw
    apply Classical.byContradiction
    intro hno
    apply hn
    refine ⟨B, hw, ?_⟩
    intro x hx
    apply Classical.byContradiction
    intro hx'
    exact hno ⟨x, hx, fun y hy hb => hx' ⟨y, hy, hb⟩⟩
  obtain ⟨B, ⟨w, hw⟩, hB⟩ := hB
  let Q := fun x => ∃ b, B b ∧ TC R x b
  have hQ : ∀ x : {x // Q x}, ∃ y : {x // Q x}, R x.1 y.1 := by
    rintro ⟨x, b, hb, hxb⟩
    obtain ⟨y, hxy, rfl | hyb⟩ := tc_first R x b hxb
    · obtain ⟨c, hc, hbc⟩ := hB y hb
      exact ⟨⟨y, c, hbc, hc⟩, hxy⟩
    · exact ⟨⟨y, b, hb, hyb⟩, hxy⟩
  obtain ⟨b, hwb, hb⟩ := hB w hw
  let g : Nat → {x // Q x} := fun n =>
    Nat.rec ⟨w, b, hb, hwb⟩ (fun _ prev => Classical.choose (hQ prev)) n
  exact ⟨fun n => (g n).1, fun n => Classical.choose_spec (hQ (g n))⟩

theorem gen_nth {α : Type} (f : Nat → α) (i : Nat) : LNTH i (LGENLIST f none) = some (f i) :=
  (_root_.Aux.M6PartB.nthRep i _).trans (_root_.Aux.M6PartB.genRep f i)

theorem gen_infinite {α : Type} (f : Nat → α) : ¬ LFINITE (LGENLIST f none) := by
  intro hf
  obtain ⟨n, hn⟩ := _root_.Aux.M6PartB.boundFinite _ hf
  have he := _root_.Aux.M6PartB.genRep f n
  rw [hn] at he
  contradiction

end Aux.M15PartA
