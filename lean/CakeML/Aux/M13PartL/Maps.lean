import CakeML.Aux.M13PartL.Eval

/-! Finite maps, association lists and list indexing for `WordToStackProof`. -/

open Classical
noncomputable section
namespace Aux.M13PartL
open HOL

theorem fl_upd {α β : Type} (f : fmap α β) (p : α × β) (x : α) :
    FLOOKUP (FUPDATE f p) x = if x = p.1 then some p.2 else FLOOKUP f x := rfl

theorem fl_domsub {α β : Type} (f : fmap α β) (k x : α) :
    FLOOKUP (fdomsub f k) x = if x = k then none else FLOOKUP f x := by
  unfold FLOOKUP fdomsub DRESTRICT COMPL INSERT EMPTY
  by_cases h : x = k <;> simp [h]

theorem fmap_eq {α β : Type} {f g : fmap α β} (h : ∀ x, FLOOKUP f x = FLOOKUP g x) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  have : f = g := funext h
  subst this
  rfl

theorem fupd_domsub {α β : Type} (f : fmap α β) (a k : α) (v : β) (h : a ≠ k) :
    FUPDATE (fdomsub f k) (a,v) = fdomsub (FUPDATE f (a,v)) k := by
  apply fmap_eq
  intro x
  rw [fl_upd, fl_domsub, fl_domsub, fl_upd]
  by_cases h1 : x = a
  · subst h1; simp [h]
  · simp [h1]

theorem fdom_upd {α β : Type} (f : fmap α β) (a k : α) (v : β) (h : FDOM f k) :
    FDOM (FUPDATE f (a,v)) k := by
  rw [Aux.FDOM_iff] at h ⊢
  rw [Aux.look_FUPDATE]
  split
  · exact ⟨_, rfl⟩
  · exact h

theorem el_some {α : Type} [Nonempty α] {l : List α} {n : Nat} {v : α} (h : l[n]? = some v) : EL n l = v := by
  obtain ⟨hn, h⟩ := List.getElem?_eq_some_iff.1 h
  rw [Aux.EL_eq n l hn, h]

theorem some_el {α : Type} [Nonempty α] {l : List α} {n : Nat} (h : n < l.length) : l[n]? = some (EL n l) := by
  rw [Aux.EL_eq n l h, List.getElem?_eq_getElem h]

/-- The slot of a frame, read from the whole stack. -/
theorem frame_get {α : Type} (st : List α) (sp f i : Nat) (h : i < f) :
    ((st.drop sp).take f)[i]? = st[sp + i]? := by
  rw [List.getElem?_take, if_pos h, List.getElem?_drop]

theorem alookup_map_any {α β γ δ : Type} (f : α × β → γ × δ) (k : α → γ) (h : γ → β → δ)
    (a : α) : ∀ (ls : List (α × β)),
    (∀ y ∈ ls.map Prod.fst, k y = k a → y = a) → (∀ x y, (x,y) ∈ ls → f (x,y) = (k x, h (k x) y)) →
      ALOOKUP (ls.map f) (k a) = Option.map (h (k a)) (ALOOKUP ls a) := by
  intro ls
  induction ls with
  | nil => intro _ _; rfl
  | cons p ls ih =>
    intro h1 h2
    obtain ⟨x, y⟩ := p
    have hi := ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      (fun x y hy => h2 x y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons, h2 x y (List.mem_cons_self ..)]
    simp only [ALOOKUP]
    by_cases hx : x = a
    · subst hx; simp
    · rw [if_neg hx, if_neg, hi]
      intro he
      exact hx (h1 x (by simp) he)

theorem alookup_map_fst {α β γ : Type} (f : α → γ × β) (x : α) : ∀ (ls : List α),
    (∀ y ∈ ls, (f y).1 = (f x).1 → y = x) →
      ALOOKUP (ls.map f) (f x).1 = ALOOKUP (ls.map (fun y => (y,(f y).2))) x := by
  intro ls
  induction ls with
  | nil => intro _; rfl
  | cons y ls ih =>
    intro h
    have hi := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons]
    rw [show f y = ((f y).1,(f y).2) from rfl]
    simp only [ALOOKUP]
    by_cases hx : y = x
    · subst hx; simp
    · rw [if_neg hx, if_neg, hi]
      intro he
      exact hx (h y (by simp) he)

theorem alookup_zip_map {α β γ : Type} (g : α → β) : ∀ (l : List α) (k : α),
    ALOOKUP (l.zip (l.map g)) k = if k ∈ l then some (g k) else none := by
  intro l
  induction l with
  | nil => intro k; simp [ALOOKUP]
  | cons x l ih =>
    intro k
    simp only [List.map_cons, List.zip_cons_cons, ALOOKUP, ih]
    by_cases h : x = k
    · subst h; simp
    · simp [h, Ne.symm h]

theorem zip_map_map {α β γ : Type} (f : α → β) (g : α → γ) (l : List α) :
    (l.map f).zip (l.map g) = l.map (fun x => (f x, g x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-! ### Reading many variables -/

theorem get_vars_vals {α C F : Type} (s : wordSem.state α C F) : ∀ (ns : List Nat) (x : List (wordSem.word_loc α)),
    wordSem.get_vars ns s = some x →
      (∀ n ∈ ns, ∃ v, wordSem.get_var n s = some v) ∧
        x = ns.map (fun n => THE (wordSem.get_var n s)) := by
  intro ns
  induction ns with
  | nil => intro x h; simp only [wordSem.get_vars, Option.some.injEq] at h; subst h; simp
  | cons n ns ih =>
    intro x h
    simp only [wordSem.get_vars] at h
    cases h1 : wordSem.get_var n s with
    | none => simp [h1] at h
    | some a =>
      cases h2 : wordSem.get_vars ns s with
      | none => simp [h1, h2] at h
      | some b =>
        simp only [h1, h2, Option.some.injEq] at h
        obtain ⟨h3, h4⟩ := ih b h2
        subst h
        refine ⟨?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.1 hm with rfl | hm
          · exact ⟨a, h1⟩
          · exact h3 m hm
        · rw [List.map_cons, h1, ← h4]; rfl

theorem get_vars_last {α C F : Type} (s : wordSem.state α C F) (ns : List Nat) (x : List (wordSem.word_loc α))
    (n : Nat) (h : wordSem.get_vars ns s = some x) (hn : ns.getLast? = some n) :
    ∃ v, wordSem.get_var n s = some v ∧ x.getLast? = some v := by
  obtain ⟨h1, h2⟩ := get_vars_vals s ns x h
  obtain ⟨v, hv⟩ := h1 n (List.mem_of_getLast? hn)
  refine ⟨v, hv, ?_⟩
  rw [h2, List.getLast?_map, hn]
  simp [hv, THE]

theorem front_length {α : Type} : ∀ (l : List α), (FRONT l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simp only [FRONT, List.length_cons]
    rw [front_length (b :: t)]
    simp

theorem filter_some {α : Type} (ls : List (Option α)) :
    ∃ l : List α, FILTER IS_SOME ls = l.map some ∧ ∀ x, x ∈ l ↔ some x ∈ ls := by
  induction ls with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons a ls ih =>
    obtain ⟨l, h1, h2⟩ := ih
    cases a with
    | none => exact ⟨l, by simp [FILTER, IS_SOME, h1], by simp [h2]⟩
    | some a => exact ⟨a :: l, by simp [FILTER, IS_SOME, h1], by simp [h2]⟩

theorem alookup_map_snd {α β γ : Type} (g : β → γ) (k : α) : ∀ (l : List (α × β)),
    ALOOKUP (l.map (fun p => (p.1, g p.2))) k = (ALOOKUP l k).map g := by
  intro l
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, ALOOKUP, ih]
    split <;> rfl

theorem sorted_zip {α : Type} (l : List (Nat × α)) (ls : List α) (hl : ls.length = l.length)
    (h : SORTED (fun x y : Nat × α => x.1 > y.1) l) :
    SORTED (fun x y : Nat × α => x.1 > y.1) ((l.map Prod.fst).zip ls) := by
  rw [sorted_pw] at h ⊢
  have h' : (l.map Prod.fst).Pairwise (· > ·) := List.pairwise_map.2 h
  refine (List.pairwise_map (f := Prod.fst) (R := fun x y : Nat => x > y)).1 ?_
  rw [List.map_fst_zip (by simp [hl])]
  exact h'

end Aux.M13PartL
