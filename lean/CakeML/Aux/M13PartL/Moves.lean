import CakeML.Aux.M13PartL.Maps
import CakeML.Compiler.Backend.RegAlloc.Parmove

/-! Parallel moves: `parmove` commutes with a renaming that is injective on the registers in use,
and small facts on `seqsem`, `find_index` and `alist_insert`. -/

open Classical
noncomputable section
namespace Aux.M13PartL
open HOL

/-! ### `parmove` and renaming -/

section
variable {α β : Type} (f : α → β) (P : Option α → Prop)

abbrev mp (x : Option α × Option α) : Option β × Option β := (x.1.map f, x.2.map f)

def allP (l : List (Option α × Option α)) : Prop := ∀ x ∈ l, P x.1 ∧ P x.2

variable {f P}

theorem split_map (hinj : ∀ x y, P x → P y → x.map f = y.map f → x = y) (d : Option α) (hd : P d) :
    ∀ l : List (Option α × Option α), allP P l →
    ∃ a b, l = a ++ b ∧ ∀ {R S : Type} (k : _ → _ → R) (k' : _ → _ → S),
      splitAtPki (fun _ p => p.2 = d) k l = k a b ∧
      splitAtPki (fun _ p => p.2 = d.map f) k' (l.map (mp f)) = k' (a.map (mp f)) (b.map (mp f)) := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], [], rfl, fun k k' => ⟨rfl, rfl⟩⟩
  | cons h t ih =>
    intro hl
    have hh := hl h (List.mem_cons_self ..)
    by_cases he : h.2 = d
    · refine ⟨[], h :: t, rfl, fun k k' => ⟨?_, ?_⟩⟩
      · simp only [splitAtPki]
        rw [if_pos he]
      · simp only [List.map_cons, splitAtPki]
        rw [if_pos (by rw [he])]
        rfl
    · obtain ⟨a, b, e, h2⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      refine ⟨h :: a, b, by rw [e]; rfl, fun k k' => ⟨?_, ?_⟩⟩
      · simp only [splitAtPki]
        rw [if_neg he]
        exact (h2 (fun p s => k (h :: p) s) (fun _ _ => ())).1
      · simp only [List.map_cons, splitAtPki]
        rw [if_neg (fun hc => he (hinj _ _ hh.2 hd hc))]
        exact (h2 (fun _ _ => ()) (fun p s => k' (mp f h :: p) s)).2

theorem snoc_eq {γ : Type} (x : γ) (l : List γ) : SNOC x l = l ++ [x] := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [SNOC, ih, List.cons_append]

abbrev ms (s : parmove.state α) : parmove.state β := (s.1.map (mp f), s.2.1.map (mp f), s.2.2.map (mp f))

def okS (P : Option α → Prop) (s : parmove.state α) : Prop := allP P s.1 ∧ allP P s.2.1 ∧ allP P s.2.2

theorem allP_cons {x : Option α × Option α} {l : List (Option α × Option α)} :
    allP P (x :: l) ↔ (P x.1 ∧ P x.2) ∧ allP P l := by simp [allP]

theorem allP_append {l r : List (Option α × Option α)} :
    allP P (l ++ r) ↔ allP P l ∧ allP P r := by
  simp only [allP, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem allP_nil : allP P ([] : List (Option α × Option α)) := by simp [allP]

theorem fstep_map (hinj : ∀ x y, P x → P y → x.map f = y.map f → x = y) (hn : P none)
    (s : parmove.state α) (h : okS P s) :
    parmove.fstep (ms (f := f) s) = ms (f := f) (parmove.fstep s) ∧ okS P (parmove.fstep s) := by
  obtain ⟨m, σ, τ⟩ := s
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  cases σ with
  | nil =>
    cases m with
    | nil => exact ⟨rfl, h1, h2, h3⟩
    | cons x m =>
      obtain ⟨d, s⟩ := x
      rw [allP_cons] at h1
      simp only [parmove.fstep, ms, List.map_cons, List.map_nil]
      by_cases hs : s = d
      · subst hs
        rw [if_pos rfl, if_pos rfl]
        exact ⟨rfl, h1.2, h2, h3⟩
      · rw [if_neg hs, if_neg (fun hc => hs (hinj _ _ h1.1.2 h1.1.1 hc))]
        exact ⟨rfl, h1.2, allP_cons.2 ⟨h1.1, h2⟩, h3⟩
  | cons x b =>
    obtain ⟨d, s⟩ := x
    rw [allP_cons] at h2
    obtain ⟨t1, r, e, hk⟩ := split_map hinj d h2.1.1 m h1
    have h1' := h1
    rw [e, allP_append] at h1'
    simp only [parmove.fstep, ms, List.map_cons]
    rw [(hk _ (fun _ _ => ())).1, (hk (fun _ _ => ()) _).2]
    cases r with
    | cons rd t2 =>
      rw [allP_cons] at h1'
      refine ⟨by simp only [List.map_cons, List.map_append], allP_append.2 ⟨h1'.1, h1'.2.2⟩, ?_, h3⟩
      exact allP_cons.2 ⟨h1'.2.1, allP_cons.2 h2⟩
    | nil =>
      simp only [List.map_nil, List.map_eq_nil_iff]
      by_cases hb : b = []
      · rw [if_pos hb, if_pos hb]
        exact ⟨rfl, h1, allP_nil, allP_cons.2 ⟨h2.1, h3⟩⟩
      · rw [if_neg hb, if_neg hb, List.getLast?_map]
        cases hg : b.getLast? with
        | none => exact ⟨rfl, h1, h2.2, allP_cons.2 ⟨h2.1, h3⟩⟩
        | some y =>
          obtain ⟨d2, s2⟩ := y
          have hy := h2.2 _ (List.mem_of_getLast? hg)
          simp only [Option.map_some]
          by_cases hs : s2 = d
          · subst hs
            rw [if_pos rfl, if_pos rfl]
            refine ⟨?_, h1, ?_, ?_⟩
            · simp only [snoc_eq, List.map_append, List.map_dropLast, List.map_cons, List.map_nil]
              rfl
            · dsimp only
              rw [snoc_eq, allP_append]
              exact ⟨fun x hx => h2.2 x (List.dropLast_subset _ hx), allP_cons.2 ⟨⟨hy.1, hn⟩, allP_nil⟩⟩
            · exact allP_cons.2 ⟨h2.1, allP_cons.2 ⟨⟨hn, hy.2⟩, h3⟩⟩
          · rw [if_neg hs, if_neg (fun hc => hs (hinj _ _ hy.2 h2.1.1 hc))]
            exact ⟨rfl, h1, h2.2, allP_cons.2 ⟨h2.1, h3⟩⟩

theorem pmov_map (hinj : ∀ x y, P x → P y → x.map f = y.map f → x = y) (hn : P none) :
    ∀ (n : Nat) (s : parmove.state α), okS P s →
    parmove.pmov_fuel n (ms (f := f) s) = ms (f := f) (parmove.pmov_fuel n s) ∧
      okS P (parmove.pmov_fuel n s) := by
  intro n
  induction n with
  | zero => exact fun s h => ⟨rfl, h⟩
  | succ n ih =>
    intro s h
    obtain ⟨e, h'⟩ := fstep_map hinj hn s h
    obtain ⟨e2, h2⟩ := ih _ h'
    rw [← e] at e2
    obtain ⟨m, σ, τ⟩ := s
    cases m with
    | cons x m => exact ⟨e2, h2⟩
    | nil =>
      cases σ with
      | cons x σ => exact ⟨e2, h2⟩
      | nil => exact ⟨rfl, h⟩

theorem parmove_map (hinj : ∀ x y, P x → P y → x.map f = y.map f → x = y) (hn : P none)
    (xs : List (α × α)) (h : ∀ x ∈ xs, P (some x.1) ∧ P (some x.2)) :
    parmove.parmove (xs.map (fun p => (f p.1, f p.2))) = (parmove.parmove xs).map (mp f) ∧
      allP P (parmove.parmove xs) := by
  have h0 : okS P (xs.map (fun p => (some p.1, some p.2)),[],[]) := by
    refine ⟨?_, allP_nil, allP_nil⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h y hy
  obtain ⟨e1, e2⟩ := pmov_map hinj hn (2 * xs.length + 0 + 1) _ h0
  have e3 : ms (f := f) (xs.map (fun p => (some p.1, some p.2)),[],[]) =
      ((xs.map (fun p => (f p.1, f p.2))).map (fun p => (some p.1, some p.2)),[],[]) := by
    simp only [ms, List.map_map, List.map_nil]
    rfl
  rw [e3] at e1
  unfold parmove.parmove parmove.pmov
  simp only [List.length_map, List.length_nil]
  rw [e1]
  refine ⟨by simp only [ms, List.map_reverse], ?_⟩
  intro x hx
  exact e2.2.2 x (List.mem_reverse.1 hx)
end

/-! ### The even registers -/

def evR (x : Option Nat) : Prop := ∀ n, x = some n → n % 2 = 0

theorem evR_inj (x y : Option Nat) (hx : evR x) (hy : evR y)
    (h : x.map (fun n => n / 2) = y.map (fun n => n / 2)) : x = y := by
  cases x <;> cases y <;> simp at h ⊢
  have := hx _ rfl
  have := hy _ rfl
  omega

theorem parmove_div2 (moves : List (Nat × Nat)) (h1 : EVERY EVEN (moves.map Prod.fst))
    (h2 : EVERY EVEN (moves.map Prod.snd)) :
    parmove.parmove (moves.map (fun p => (p.1/2, p.2/2))) =
        (parmove.parmove moves).map (mp (fun n => n / 2)) ∧ allP evR (parmove.parmove moves) := by
  refine parmove_map (f := fun n => n / 2) evR_inj (fun n h => by cases h) moves ?_
  rw [Aux.EVERY_iff] at h1 h2
  intro x hx
  refine ⟨?_, ?_⟩
  · rintro n ⟨⟩
    exact (Aux.EVEN_iff _).1 (h1 _ (List.mem_map_of_mem hx))
  · rintro n ⟨⟩
    exact (Aux.EVEN_iff _).1 (h2 _ (List.mem_map_of_mem hx))

theorem times2_div2 (L : List (Option Nat × Option Nat)) (h : allP evR L) :
    (FILTER IS_SOME ((L.map (mp (fun n => n / 2))).map Prod.fst)).map (fun x => 2 * THE (α := Nat) x) =
      (FILTER IS_SOME (L.map Prod.fst)).map (THE (α := Nat)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [allP_cons] at h
    obtain ⟨a, b⟩ := x
    have ih := ih h.2
    cases a with
    | none =>
      simp only [List.map_cons, Option.map_none, FILTER, IS_SOME, if_false]
      exact ih
    | some a =>
      have := h.1.1 a rfl
      simp only [List.map_cons, Option.map_some, FILTER, IS_SOME, if_true]
      rw [ih]
      congr 1
      show 2 * (a / 2) = a
      omega

theorem filter_fst_map {γ : Type} (L : List (Option Nat × Option Nat)) (F G : Option Nat → γ)
    (hFG : ∀ x, evR x → F (x.map (fun n => n / 2)) = G x) (h : allP evR L) :
    (FILTER IS_SOME ((L.map (mp (fun n => n / 2))).map Prod.fst)).map F =
      (FILTER IS_SOME (L.map Prod.fst)).map G := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [allP_cons] at h
    obtain ⟨a, b⟩ := x
    have ih := ih h.2
    cases a with
    | none =>
      simp only [List.map_cons, Option.map_none, FILTER, IS_SOME, if_false]
      exact ih
    | some a =>
      have := hFG (some a) h.1.1
      simp only [List.map_cons, Option.map_some, FILTER, IS_SOME, if_true] at this ⊢
      rw [ih, this]

theorem parsem_div2 {γ : Type} (r : Option Nat → γ) (moves : List (Nat × Nat))
    (h1 : ∀ x ∈ moves, x.1 % 2 = 0) :
    ∀ x, evR x → parmove.parsem ((moves.map (fun p => (p.1/2,p.2/2))).map (fun p => (some p.1, some p.2))) r
        (x.map (fun n => n / 2)) =
      parmove.parsem (moves.map (fun p => (some p.1, some p.2))) (fun x => r (x.map (fun n => n / 2))) x := by
  unfold parmove.parsem
  suffices H : ∀ (F : Option Nat → γ) (G : Option Nat → γ),
      (∀ x, evR x → F (x.map (fun n => n / 2)) = G x) → ∀ x, evR x →
      misc.UPDATE_LIST F (ZIP
        (((moves.map (fun p => (p.1/2,p.2/2))).map (fun p => (some p.1, some p.2))).map Prod.fst,
         ((moves.map (fun p => (p.1/2,p.2/2))).map (fun p => (some p.1, some p.2))).map (fun p => r p.2)))
        (x.map (fun n => n / 2)) =
      misc.UPDATE_LIST G (ZIP
        ((moves.map (fun p => (some p.1, some p.2))).map Prod.fst,
         (moves.map (fun p => (some p.1, some p.2))).map
            (fun p => r (p.2.map (fun n => n / 2))))) x from H _ _ (fun _ _ => rfl)
  induction moves with
  | nil =>
    intro F G h x hx
    simp only [List.map_nil, Aux.ZIP_eq, List.zip_nil_left]
    exact h x hx
  | cons m moves ih =>
    intro F G h
    have hm := h1 m (List.mem_cons_self ..)
    have := ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (UPDATE (some (m.1/2)) (r (some (m.2/2))) F) (UPDATE (some m.1) (r (some (m.2/2))) G) (by
        intro x hx
        unfold UPDATE
        by_cases he : some m.1 = x
        · subst he
          simp
        · rw [if_neg he, if_neg]
          · exact h x hx
          · intro hc
            exact he (evR_inj (some m.1) x (by rintro n ⟨⟩; exact hm) hx hc))
    simp only [List.map_cons, Aux.ZIP_eq, List.zip_cons_cons] at this ⊢
    exact this

/-! ### Sequential moves -/

theorem seqsem_untouched {α β : Type} (ms : List (α × α)) (r : α → β) (x : α)
    (h : x ∉ ms.map Prod.fst) : parmove.seqsem ms r x = r x := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨d, s⟩ := m
    simp only [parmove.seqsem]
    rw [ih _ h.2]
    exact if_neg (fun e => h.1 e.symm)

theorem find_index_shift {α : Type} (y : α) (l : List α) (n : Nat) :
    misc.find_index y l (n + 1) = (misc.find_index y l n).map (· + 1) := by
  induction l generalizing n with
  | nil => rfl
  | cons x l ih =>
    simp only [misc.find_index]
    by_cases h : x = y
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, ih]

theorem alist_insert_snoc {α : Type} (a : Nat) (x : α) (t : spt α) :
    ∀ (A : List Nat) (B : List α), A.length = B.length →
      sptree.alist_insert (A ++ [a]) (B ++ [x]) t = sptree.alist_insert A B (sptree.insert a x t)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | b :: A, y :: B, h => by
    simp only [List.cons_append, sptree.alist_insert]
    rw [alist_insert_snoc a x t A B (by simpa using h)]

theorem filter_append {α : Type} (P : α → Prop) (l r : List α) :
    FILTER P (l ++ r) = FILTER P l ++ FILTER P r := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.cons_append, FILTER, ih]
    split <;> rfl

end Aux.M13PartL
