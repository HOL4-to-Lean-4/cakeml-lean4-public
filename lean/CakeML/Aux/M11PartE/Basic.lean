import CakeML.Aux.M11PartC.BviEval
import CakeML.Compiler.Backend.BviTmc
import CakeML.Compiler.Backend.Semantics.BviSem
import CakeML.Misc.Misc

open Classical HOL
noncomputable section

namespace Aux.M11PartE

theorem rel_reverse {α β : Type} (r : α → β → Prop) (xs : List α) (ys : List β)
    (h : LIST_REL r xs ys) : LIST_REL r xs.reverse ys.reverse := by
  obtain ⟨hl, hr⟩ := (Aux.LIST_REL_iff _ _ _).mp h
  apply (Aux.LIST_REL_iff _ _ _).mpr
  refine ⟨by simp [hl], ?_⟩
  intro i hi
  simp only [List.getElem_reverse, ← hl]
  apply hr

theorem el_append_left {α : Type} [Nonempty α] (xs ys : List α) (i : Nat)
    (hi : i < xs.length) : EL i (xs ++ ys) = EL i xs := by
  rw [Aux.EL_eq i xs hi, Aux.EL_eq i (xs ++ ys) (by simp; omega)]
  simp [List.getElem_append_left, hi]

theorem el_append_right {α : Type} [Nonempty α] (xs ys : List α) (i : Nat) :
    EL (i + xs.length) (xs ++ ys) = EL i ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa [List.length_cons, Nat.add_assoc, EL, TL] using ih

theorem eval_vars {κ φ : Type} (ns : List Nat) (env : List bvlSem.v)
    (s : bviSem.state κ φ) :
    bviSem.evaluate (ns.map bvi.exp.Var, env, s) =
      if bvi_tmc.wf_vars env.length ns then
        (semanticPrimitives.Rval (ns.map (fun n => EL n env)), s)
      else (semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error), s) := by
  induction ns with
  | nil => simp [bviSem.evaluate, bvi_tmc.wf_vars]
  | cons n ns ih =>
    cases ns with
    | nil => simp [bviSem.evaluate, bvi_tmc.wf_vars]
    | cons m ms =>
      have hv : bviSem.evaluate ([bvi.exp.Var n], env, s) =
          if n < env.length then (semanticPrimitives.Rval [EL n env], s)
          else (semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error), s) := by
        rw [bviSem.evaluate]
      simp only [List.map_cons] at ih ⊢
      by_cases hn : n < env.length
      · rw [if_pos hn] at hv
        rw [bviSem.evaluate, hv]
        simp only [bviSem.fix_clock, Nat.min_self]
        rw [ih]
        have hc : bvi_tmc.wf_vars env.length (n :: m :: ms) ↔
            n < env.length ∧ bvi_tmc.wf_vars env.length (m :: ms) := by
          simp [bvi_tmc.wf_vars]
        rw [hc]
        by_cases hw : bvi_tmc.wf_vars env.length (m :: ms) <;> simp [hn, hw, HOL.HD]
      · rw [if_neg hn] at hv
        rw [bviSem.evaluate, hv]
        simp [hn, bviSem.fix_clock, bvi_tmc.wf_vars]

theorem shift_vars_map (n : Nat) (ns : List Nat) :
    bvi_tmc.shift_vars n ns = ns.map (fun i => i + n) := by
  induction ns <;> simp_all [bvi_tmc.shift_vars]

theorem rel_el {α β : Type} [Nonempty α] [Nonempty β] (r : α → β → Prop)
    (xs : List α) (ys : List β) (i : Nat) (h : LIST_REL r xs ys) (hi : i < xs.length) :
    r (EL i xs) (EL i ys) := by
  obtain ⟨hl, hr⟩ := (Aux.LIST_REL_iff _ _ _).mp h
  rw [Aux.EL_eq i xs hi, Aux.EL_eq i ys (by omega)]
  exact hr i hi

theorem lookup_dom {α β : Type} (f : fmap α β) (k : α) (v : β)
    (h : FLOOKUP f k = some v) : k ∈ FDOM f := by
  change (FLOOKUP f k).isSome = true
  simp [h]

theorem lookup_range {α β : Type} [Nonempty β] (f : fmap α β) (k : α) (v : β)
    (h : FLOOKUP f k = some v) : v ∈ FRANGE f := by
  refine ⟨k, lookup_dom f k v h, ?_⟩
  change f.look k = some v at h
  simp [FAPPLY, h]

theorem lookup_delete {α β : Type} (f : fmap α β) (k i : α) :
    FLOOKUP (fdomsub f k) i = if i = k then none else FLOOKUP f i := by
  simp [FLOOKUP, fdomsub, DRESTRICT, COMPL, INSERT, EMPTY]

theorem finalise_fuel_subset : ∀ (fuel : Nat) (v : bvlSem.v)
    (refs : fmap Nat (bvlSem.ref bvlSem.v)) (w : bvlSem.v)
    (refs' : fmap Nat (bvlSem.ref bvlSem.v)),
    bviSem.Aux.finaliseFuel fuel v refs = some (w, refs') → SUBSET (FDOM refs) (FDOM refs') := by
  intro fuel
  induction fuel with
  | zero => simp [bviSem.Aux.finaliseFuel]
  | succ fuel ih =>
    intro v refs w refs' h
    cases v <;> simp only [bviSem.Aux.finaliseFuel] at h
    all_goals try (cases h; exact fun _ hi => hi)
    rename_i b ptr
    split at h
    · split at h
      · split at h
        · next c' r' hr =>
          cases h
          intro i hi
          by_cases he : i = ptr
          · subst i
            simp [FDOM, FUPDATE]
          · have hd : i ∈ FDOM (fdomsub refs ptr) := by
              change (FLOOKUP (fdomsub refs ptr) i).isSome = true
              rw [lookup_delete, if_neg he]
              exact hi
            have := ih _ _ _ _ hr i hd
            simpa [FDOM, FUPDATE, he] using this
        · contradiction
      · contradiction
    · cases h
      exact fun _ hi => hi
    · contradiction

theorem bind_values {α : Type} (args : List α) : ∀ (ys vs : List bvlSem.v),
    vs.length = args.length →
    bvi_tmc.wf_vars (ys ++ vs).length (bvi_tmc.bind ys.length args).1 ∧
      ((bvi_tmc.bind ys.length args).1.map (fun i => EL i (ys ++ vs))) = vs := by
  induction args with
  | nil =>
    intro ys vs hl
    cases vs <;> simp_all [bvi_tmc.bind, bvi_tmc.wf_vars]
  | cons a args ih =>
    intro ys vs hl
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      have ht : vs.length = args.length := by simpa using hl
      have hh := ih (ys ++ [v]) vs ht
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at hh
      have he : EL ys.length (ys ++ v :: vs) = v := by
        simpa [EL, HD] using el_append_right ys (v :: vs) 0
      simp only [bvi_tmc.bind, List.map_cons, he, List.cons.injEq]
      refine ⟨?_, trivial, hh.2⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simp
      · simpa using hh.1 i hi

end Aux.M11PartE
