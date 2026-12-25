import CakeML.Compiler.Backend.Semantics.ClosProps

open Classical
noncomputable section
namespace Aux.M10PartB
open HOL

theorem related_list_index {α β : Type} [Nonempty α] [Nonempty β]
    (R : α → β → Prop) (xs : List α) (ys : List β) (h : LIST_REL R xs ys) :
    xs.length = ys.length ∧ ∀ i, i < xs.length → R (EL i xs) (EL i ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hlen, hi⟩ := ih ys h.2
      constructor
      · simp [hlen]
      · intro i hb
        cases i with
        | zero => simpa [EL] using h.1
        | succ i =>
          simpa [EL] using hi i (by simpa using hb)

theorem related_lookup_vars {α β : Type} [Nonempty α] [Nonempty β]
    (R : α → β → Prop) (xs : List α) (ys : List β) (vs : List Nat)
    (h : LIST_REL R xs ys) :
    OPTREL (LIST_REL R) (misc.lookup_vars vs xs) (misc.lookup_vars vs ys) := by
  obtain ⟨hlen, hi⟩ := related_list_index R xs ys h
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    simp only [misc.lookup_vars, LENGTH, ← hlen]
    split
    · cases hx : misc.lookup_vars vs xs <;> cases hy : misc.lookup_vars vs ys <;>
        simp only [hx, hy, OPTREL] at ih ⊢
      exact ⟨hi v (by assumption), ih⟩
    · trivial

theorem related_fmap_lookup {α β γ : Type} [Nonempty β] [Nonempty γ]
    (R : β → γ → Prop) (f : fmap α β) (g : fmap α γ) (h : fmap_rel R f g) (n : α) :
    OPTREL R (FLOOKUP f n) (FLOOKUP g n) := by
  have hd := congrFun h.1 n
  have hr := h.2 n
  cases hx : f.look n <;> cases hy : g.look n <;>
    simp_all [FDOM, FAPPLY, FLOOKUP, OPTREL]

theorem related_fmap_iff {α β γ : Type} [Nonempty β] [Nonempty γ]
    (R : β → γ → Prop) (f : fmap α β) (g : fmap α γ) :
    fmap_rel R f g ↔ ∀ n, OPTREL R (FLOOKUP f n) (FLOOKUP g n) := by
  constructor
  · exact related_fmap_lookup R f g
  · intro h
    constructor
    · funext n
      have hn := h n
      cases hx : f.look n <;> cases hy : g.look n <;>
        simp_all [FDOM, FLOOKUP, OPTREL]
    · intro n hn
      have hr := h n
      cases hx : f.look n <;> cases hy : g.look n <;>
        simp_all [FDOM, FAPPLY, FLOOKUP, OPTREL]

theorem related_fmap_update {α β γ : Type} [Nonempty β] [Nonempty γ]
    (R : β → γ → Prop) (f : fmap α β) (g : fmap α γ) (p : α) (x : β) (y : γ)
    (h : fmap_rel R f g) (hr : R x y) :
    fmap_rel R (FUPDATE f (p,x)) (FUPDATE g (p,y)) := by
  apply (related_fmap_iff _ _ _).mpr
  intro n
  by_cases hn : n = p
  · subst n
    simpa [FLOOKUP, FUPDATE, OPTREL] using hr
  · simpa [FLOOKUP, FUPDATE, hn] using related_fmap_lookup R f g h n

open closSem closProps

theorem related_reverse {α : Type} {R : α → α → Prop} {xs ys : List α}
    (h : LIST_REL R xs ys) : LIST_REL R (REVERSE xs) (REVERSE ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL, REVERSE]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [REVERSE, List.reverse_cons]
      exact _root_.Aux.M9PartB.lrCat (ih h.2) ⟨h.1, True.intro⟩

theorem related_genlist {α : Type} {R : α → α → Prop} (f g : Nat → α)
    (n : Nat) (h : ∀ i, i < n → R (f i) (g i)) :
    LIST_REL R (GENLIST f n) (GENLIST g n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simp only [GENLIST, _root_.Aux.SNOC_eq]
    exact _root_.Aux.M9PartB.lrCat (ih (fun i hi => h i (by omega))) ⟨h n (by omega), True.intro⟩

theorem simple_state_from_fields {κ κ' φ : Type}
    (vr : v → v → Prop) (sr : state κ' φ → state κ φ → Prop)
    (hrefs : ∀ s t, sr s t → fmap_rel (ref_rel vr) s.refs t.refs)
    (hffi : ∀ s t, sr s t → s.ffi = t.ffi)
    (hglobals : ∀ s t, sr s t → LIST_REL (OPTREL vr) s.globals t.globals)
    (hffi_upd : ∀ f s t, sr s t → sr { s with ffi := f } { t with ffi := f })
    (hrefs_upd : ∀ s t rs rt, sr s t → fmap_rel (ref_rel vr) rs rt →
      sr { s with refs := rs } { t with refs := rt })
    (hglobals_upd : ∀ s t xs ys, sr s t → LIST_REL (OPTREL vr) xs ys →
      sr { s with globals := xs } { t with globals := ys })
    (hptr : ∀ s t, sr s t → s.ptr_eq_oracle = t.ptr_eq_oracle)
    (hptr_upd : ∀ s t pe, sr s t →
      sr { s with ptr_eq_oracle := pe } { t with ptr_eq_oracle := pe }) :
    simple_state_rel vr sr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hffi_upd, ?_, ?_, ?_, ?_, hptr, hptr_upd⟩
  · intro s t p ⟨hp, h⟩
    have hh := related_fmap_lookup _ _ _ (hrefs s t h) p
    rw [hp] at hh
    cases hs : FLOOKUP s.refs p <;> simp_all [OPTREL]
  · intro w t s p ⟨hp, h⟩
    have hh := related_fmap_lookup _ _ _ (hrefs s t h) p
    rw [hp] at hh
    cases hs : FLOOKUP s.refs p with
    | none => simp [hs, OPTREL] at hh
    | some x => cases x <;> simp_all [OPTREL, ref_rel]
  · intro w t s p ⟨hp, h⟩
    have hh := related_fmap_lookup _ _ _ (hrefs s t h) p
    rw [hp] at hh
    cases hs : FLOOKUP s.refs p with
    | none => simp [hs, OPTREL] at hh
    | some x => cases x <;> simp_all [OPTREL, ref_rel]
  · intro m x t s p ⟨hp, h⟩
    have hh := related_fmap_lookup _ _ _ (hrefs s t h) p
    rw [hp] at hh
    cases hs : FLOOKUP s.refs p with
    | none => simp [hs, OPTREL] at hh
    | some a => cases a <;> simp_all [OPTREL, ref_rel]
  · intro s t h
    exact ⟨hffi s t h, (hrefs s t h).1.symm, hglobals s t h⟩
  · intro bs s t p h
    apply hrefs_upd s t _ _ h
    exact related_fmap_update _ _ _ p _ _ (hrefs s t h) rfl
  · intro s t p xs ys ⟨h, hl⟩
    apply hrefs_upd s t _ _ h
    exact related_fmap_update _ _ _ p _ _ (hrefs s t h) hl
  · intro s t p m x w ⟨h, hv⟩
    apply hrefs_upd s t _ _ h
    exact related_fmap_update _ _ _ p _ _ (hrefs s t h) ⟨rfl, hv⟩
  · intro s t xs ys ⟨h, hl⟩
    exact hglobals_upd s t xs ys h hl

theorem related_list_mono {α β : Type} {R S : α → β → Prop}
    (h : ∀ x y, R x y → S x y) (xs : List α) (ys : List β)
    (hr : LIST_REL R xs ys) : LIST_REL S xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact ⟨h x y hr.1, ih ys hr.2⟩

theorem related_option_mono {α β : Type} {R S : α → β → Prop}
    (h : ∀ x y, R x y → S x y) (x : Option α) (y : Option β)
    (hr : OPTREL R x y) : OPTREL S x y := by
  cases x <;> cases y <;> simp_all [OPTREL]

theorem related_update_thunk {κ κ' φ : Type}
    {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop}
    (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    (s : state κ' φ) (t : state κ φ) (xs ys : List v) (b : Prop) (p : Nat)
    (rs : fmap Nat (ref v)) (hr : sr s t) (hl : LIST_REL vr xs ys)
    (he : update_thunk [.RefPtr b p] s.refs xs = some rs) :
    ∃ rt, update_thunk [.RefPtr b p] t.refs ys = some rt ∧
      sr { s with refs := rs } { t with refs := rt } := by
  cases xs with
  | nil => simp [update_thunk] at he
  | cons x xs =>
    cases xs with
    | cons z zs => simp [update_thunk] at he
    | nil =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        cases ys with
        | cons z zs => simp [LIST_REL] at hl
        | nil =>
          have hxy := hl.1
          by_cases hb : b
          · simp [update_thunk, hb] at he
          · simp only [update_thunk, if_neg hb] at he ⊢
            cases hd : dest_thunk [x] s.refs with
            | BadRef => simp [hd] at he
            | IsThunk m v => simp [hd] at he
            | NotThunk =>
              have ht := (_root_.Aux.M9PartB.thunkIff hv hs hr hxy).mp hd
              rw [ht]
              simp only [hd] at he
              cases hp : FLOOKUP s.refs p with
              | none => simp [store_thunk, hp] at he
              | some a =>
                cases a with
                | ByteArray bs => simp [store_thunk, hp] at he
                | ValueArray vs => simp [store_thunk, hp] at he
                | Thunk m v =>
                  cases m with
                  | Evaluated => simp [store_thunk, hp] at he
                  | NotEvaluated =>
                    have hflip := _root_.Aux.M9PartB.flipState hs
                    obtain ⟨w, hw, hrel⟩ := hflip.2.2.2.1 _ _ s t p ⟨hp, hr⟩
                    simp only [store_thunk, hp, Option.some.injEq] at he
                    subst rs
                    refine ⟨FUPDATE t.refs (p, .Thunk .Evaluated y), ?_, ?_⟩
                    · simp [store_thunk, hw]
                    · exact simple_state_rel_update_thunks ⟨hs, hr, hxy⟩

end Aux.M10PartB
