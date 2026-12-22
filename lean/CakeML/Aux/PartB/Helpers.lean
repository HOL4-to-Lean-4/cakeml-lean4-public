import CakeML.Candle.Standard.Semantics.HolSemantics
open Classical
noncomputable section

namespace Aux.PartB
open HOL mlstring holSyntaxLib holSyntax holSemantics

theorem typeInd (P : type → Prop) (v : ∀ x, P (Tyvar x))
    (a : ∀ n ts, (∀ t ∈ ts, P t) → P (Tyapp n ts)) (t : type) : P t := by
  cases t with
  | Tyvar x => exact v x
  | Tyapp n ts => exact a n ts fun t ht => typeInd P v a t
termination_by sizeOf t
decreasing_by hol_decr

theorem every {α : Type} {P : α → Prop} (xs : List α) :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp [EVERY]
  | cons x xs ih => simp [EVERY, ih]

theorem lookupFacts {α β : Type} [Nonempty β] {f : fmap α β} {k : α} {v : β}
    (h : FLOOKUP f k = some v) : FDOM f k ∧ FAPPLY f k = v := by
  change f.look k = some v at h
  simp [FDOM, FAPPLY, h]

theorem lookupExtend {α β : Type} [Nonempty β] {f g : fmap α β} {k : α} {v : β}
    (sub : SUBMAP f g) (h : FLOOKUP f k = some v) : FLOOKUP g k = some v := by
  obtain ⟨hd, he⟩ := lookupFacts h
  obtain ⟨hd', he'⟩ := sub k hd
  cases hg : g.look k <;> simp_all [FLOOKUP, FDOM, FAPPLY]

theorem unionMem {α : Type} {x : α} {xs ys : List α} :
    x ∈ LIST_UNION xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp [LIST_UNION, FOLDR]
  | cons a xs ih =>
    change x ∈ LIST_INSERT a (LIST_UNION xs ys) ↔ _
    unfold LIST_INSERT
    split <;> simp_all only [MEM, List.mem_cons] <;> grind

theorem argVars {t : type} {ts : List type} {x : mlstring} (ht : t ∈ ts)
    (hx : x ∈ tyvars t) (n : mlstring) : x ∈ tyvars (Tyapp n ts) := by
  simp only [tyvars]
  induction ts with
  | nil => simp at ht
  | cons a ts ih =>
    apply unionMem.mpr
    rcases List.mem_cons.mp ht with rfl | h
    · exact Or.inl hx
    · exact Or.inr (ih h)

theorem sortedMem {xs : List mlstring} {x : mlstring}
    (h : x ∈ MAP implode (STRING_SORT (MAP explode xs))) : x ∈ xs := by
  exact Eq.mp (congrFun (set_MAP_implode_STRING_SORT_MAP_explode xs) x) h

theorem instanceSpec {U : Type} [Nonempty U] (env : tmsig) (i : interpretation U)
    (n : mlstring) (ty : type) (s : List (type × type)) (h : FLOOKUP env n = some ty) (τ : tyval U) :
    holSemantics.instance env i n (TYPE_SUBST s ty) τ =
      i.2 n (MAP (typesem i.1 τ ∘ TYPE_SUBST s ∘ Tyvar)
        (MAP implode (STRING_SORT (MAP explode (tyvars ty))))) := by
  unfold holSemantics.instance
  split
  next hex =>
    have hc := Classical.choose_spec (Classical.choose_spec hex)
    have ht := Option.some.inj (hc.1.symm.trans h)
    generalize Classical.choose (Classical.choose_spec hex) = sub at hc ⊢
    rw [ht] at hc ⊢
    apply congrArg (i.2 n)
    apply List.map_congr_left
    intro x hx
    apply congrArg (typesem i.1 τ)
    simpa only [Function.comp_apply, TYPE_SUBST] using (holSyntaxExtra.TYPE_SUBST_tyvars _ _ _).1 hc.2 x (sortedMem hx)
  next hn => exact False.elim (hn ⟨ty, s, h, rfl⟩)

theorem wtComb {s t : term} (h : welltyped (Comb s t)) : welltyped s ∧ welltyped t := by
  obtain ⟨_, ht⟩ := h
  cases ht with
  | comb a b => exact ⟨⟨_, a⟩, ⟨_, b⟩⟩

theorem wtAbs {v t : term} (h : welltyped (Abs v t)) : ∃ x ty, v = Var x ty ∧ welltyped t := by
  obtain ⟨_, ht⟩ := h
  cases ht with
  | abs ht => exact ⟨_, _, rfl, _, ht⟩

theorem freeOk {sg : sig} {t : term} (ok : term_ok sg t) {x : mlstring} {ty : type}
    (h : VFREE_IN (Var x ty) t) : type_ok sg.1 ty := by
  exact holSyntaxExtra.term_ok_VFREE_IN sg t _ ⟨h, ok⟩

theorem contextDomain {α β γ : Type} (f : α → List (β × γ)) (l r : List α) (n : β)
    (h : FDOM (alist_to_fmap (FLAT (MAP f r))) n) :
    FDOM (alist_to_fmap (FLAT (MAP f (l ++ r)))) n := by
  simp only [FDOM, Aux.look_alist_to_fmap, Aux.FLAT_eq, MAP, List.map_append,
    List.flatten_append, Aux.ALOOKUP_append] at *
  cases ALOOKUP ((l.map f).flatten) n <;> simp_all

theorem substVarMem {ty : type} {s : List (type × type)} {x a : mlstring}
    (hx : x ∈ tyvars ty) (ha : a ∈ tyvars (TYPE_SUBST s (Tyvar x))) :
    a ∈ tyvars (TYPE_SUBST s ty) := by
  change LIST_TO_SET _ a
  rw [holSyntaxExtra.tyvars_TYPE_SUBST]
  exact ⟨x, hx, by simpa only [TYPE_SUBST] using ha⟩

open holSyntaxExtra in
theorem freshTerm (t : term) (wt : welltyped t) (avoid : set mlstring) (fin : FINITE avoid) :
    ∃ r, ACONV t r ∧ welltyped r ∧ ALL_DISTINCT (bv_names r) ∧
      DISJOINT (LIST_TO_SET (bv_names r)) avoid ∧
      DISJOINT (LIST_TO_SET (bv_names r)) (fun x => ∃ ty, VFREE_IN (Var x ty) r) := by
  obtain ⟨av, _, hav⟩ := Aux.FINITE_list fin
  obtain ⟨fv, _, hfv⟩ := Aux.FINITE_list (FINITE_VFREE_IN t)
  let raw : mlstring → HOL.string := fun | .implode s => s
  let blocked := ((bv_names t ++ fv) ++ av).map raw
  obtain ⟨ss, hs, hd, hj⟩ := fresh_names_exist (LIST_TO_SET blocked) (bv_names t).length
    (Aux.FINITE_of_list blocked _ fun _ => Iff.rfl)
  let names := ss.map implode
  have len : names.length = (bv_names t).length := by simpa [names, LENGTH] using hs
  have dist : ALL_DISTINCT names := (Aux.ALL_DISTINCT_iff _).2
    (Aux.nodup_map_inj implode (fun _ _ h => mlstring.implode.inj h) ((Aux.ALL_DISTINCT_iff _).1 hd))
  have fresh (x) (hx : x ∈ names) (hy : x ∈ (bv_names t ++ fv) ++ av) : False := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact (Aux.DISJOINT_iff _ _).1 hj s ⟨hs, List.mem_map_of_mem (f := raw) hy⟩
  have ha := rename_bvars_ACONV names t ⟨(Nat.le_of_eq len.symm), dist, (Aux.DISJOINT_iff _ _).2
    (fun x ⟨hx, hy⟩ => fresh x hx (by
      rcases hy with hb | hf
      · exact List.mem_append_left _ (List.mem_append_left _ hb)
      · exact List.mem_append_left _ (List.mem_append_right _ ((hfv x).1 hf)))), wt⟩
  have hb := bv_names_rename_bvars names [] t (Nat.le_of_eq len.symm)
  rw [show TAKE (LENGTH (bv_names t)) names = names by simp [TAKE, LENGTH, ← len]] at hb
  refine ⟨_, ha, rename_bvars_welltyped names [] t wt, by rwa [hb], ?_, ?_⟩
  · rw [hb]
    exact (Aux.DISJOINT_iff _ _).2 fun x ⟨hx, hy⟩ => fresh x hx (List.mem_append_right _ ((hav x).1 hy))
  · rw [hb]
    apply (Aux.DISJOINT_iff _ _).2
    rintro x ⟨hx, ty, hy⟩
    exact fresh x hx (List.mem_append_left _ (List.mem_append_right _ ((hfv x).1
      ⟨ty, (VFREE_IN_ACONV _ _ _ _ ha).2 hy⟩)))

abbrev substVal {U : Type} (f : tmval U) (eval : term → U) (ls : List (term × term)) : tmval U :=
  misc.UPDATE_LIST f (MAP (PAIR_MAP dest_var eval ∘ fun p : term × term => (p.2,p.1)) (REVERSE ls))

theorem substValCons {U : Type} (f : tmval U) (eval : term → U) (u k : term) (ls : List (term × term)) :
    substVal f eval ((u,k)::ls) = UPDATE (dest_var k) (eval u) (substVal f eval ls) := by
  simp [substVal, REVERSE, MAP, misc.UPDATE_LIST, FOLDL, List.foldl_append, C, UNCURRY, PAIR_MAP]

abbrev substTyped (ls : List (term × term)) :=
  ∀ k u, MEM (u,k) ls → ∃ x ty, k = Var x ty ∧ has_type u ty

theorem substLookup {U : Type} (f : tmval U) (eval : term → U) (ls : List (term × term))
    (h : substTyped ls) (x : mlstring) (a : type) (v : eval (Var x a) = f (x,a)) :
    eval (REV_ASSOCD (Var x a) ls (Var x a)) = substVal f eval ls (x,a) := by
  induction ls with
  | nil => exact v
  | cons p ps ih =>
    obtain ⟨u,k⟩ := p
    obtain ⟨y,b,rfl,_⟩ := h k u (List.mem_cons_self ..)
    rw [substValCons]
    simp only [REV_ASSOCD, UPDATE, dest_var, term.Var.injEq, Prod.mk.injEq]
    split
    · rfl
    · exact ih (fun k u hk => h k u (List.mem_cons_of_mem _ hk))

theorem substBinder {U : Type} (f : tmval U) (e e' : term → U) (ls : List (term × term))
    (x : mlstring) (a : type) (m : U) (ht : substTyped ls)
    (agree : ∀ k u, (u,k) ∈ ls → e' u = e u) :
    substVal (UPDATE (x,a) m f) e' (FILTER (fun p => p.2 ≠ Var x a) ls) =
      UPDATE (x,a) m (substVal f e ls) := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨u,k⟩ := p
    obtain ⟨y,b,rfl,_⟩ := ht k u (List.mem_cons_self ..)
    specialize ih (fun k v hk => ht k v (List.mem_cons_of_mem _ hk))
      (fun k v hk => agree k v (List.mem_cons_of_mem _ hk))
    rw [FILTER, substValCons]
    by_cases eq : Var y b = Var x a
    · cases eq
      rw [if_neg (by simp), ih]
      funext z
      by_cases hz : (x,a) = z <;> simp [UPDATE, dest_var, hz]
    · rw [if_pos eq, substValCons, ih, agree _ _ (List.mem_cons_self ..)]
      funext z
      simp only [UPDATE, dest_var]
      have hn : (y,b) ≠ (x,a) := fun h => eq (by cases h; rfl)
      split <;> split <;> grind

end Aux.PartB

end
