import CakeML.Aux.M12PartC.Tree

/-! Stacks with equal values / equal keys, `dec_stack`, `gc`, `push_env`/`pop_env`. -/

open Classical
noncomputable section
namespace Aux.M12PartC
open HOL wordLang wordSem

/-- same values (the relation `s_frame_val_eq`) -/
def vF {α : Type} : stack_frame α → stack_frame α → Prop
  | .StackFrame n _ l h, .StackFrame n' _ l' h' => l.map Prod.snd = l'.map Prod.snd ∧ n = n' ∧ h = h'

/-- same keys (the relation `s_frame_key_eq`) -/
def kF {α : Type} : stack_frame α → stack_frame α → Prop
  | .StackFrame n l0 l h, .StackFrame n' l0' l' h' =>
      l.map Prod.fst = l'.map Prod.fst ∧ l0 = l0' ∧ n = n' ∧ h = h'

abbrev vS {α : Type} (s t : List (stack_frame α)) : Prop := LIST_REL vF s t
abbrev kS {α : Type} (s t : List (stack_frame α)) : Prop := LIST_REL kF s t

theorem vF_refl {α : Type} (a : stack_frame α) : vF a a := by cases a; exact ⟨rfl, rfl, rfl⟩
theorem kF_refl {α : Type} (a : stack_frame α) : kF a a := by cases a; exact ⟨rfl, rfl, rfl, rfl⟩
theorem vF_symm {α : Type} (a b : stack_frame α) (h : vF a b) : vF b a := by
  cases a; cases b; exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
theorem kF_symm {α : Type} (a b : stack_frame α) (h : kF a b) : kF b a := by
  cases a; cases b; exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
theorem vF_trans {α : Type} (a b c : stack_frame α) (h : vF a b) (h' : vF b c) : vF a c := by
  cases a; cases b; cases c; exact ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩
theorem kF_trans {α : Type} (a b c : stack_frame α) (h : kF a b) (h' : kF b c) : kF a c := by
  cases a; cases b; cases c
  exact ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

theorem vS_refl {α : Type} (s : List (stack_frame α)) : vS s s := lr_refl vF_refl s
theorem kS_refl {α : Type} (s : List (stack_frame α)) : kS s s := lr_refl kF_refl s
theorem vS_symm {α : Type} {s t : List (stack_frame α)} (h : vS s t) : vS t s := lr_symm vF_symm h
theorem kS_symm {α : Type} {s t : List (stack_frame α)} (h : kS s t) : kS t s := lr_symm kF_symm h
theorem vS_trans {α : Type} {s t u : List (stack_frame α)} (h : vS s t) (h' : vS t u) : vS s u :=
  lr_trans vF_trans h h'
theorem kS_trans {α : Type} {s t u : List (stack_frame α)} (h : kS s t) (h' : kS t u) : kS s u :=
  lr_trans kF_trans h h'

theorem fst_snd_ext {α β : Type} : ∀ (l l' : List (α × β)),
    l.map Prod.fst = l'.map Prod.fst → l.map Prod.snd = l'.map Prod.snd → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (a,b) :: l, (c,d) :: l', h, h' => by
    simp only [List.map_cons, List.cons.injEq] at h h'
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨rfl, h4⟩ := h'
    rw [fst_snd_ext l l' h2 h4]

theorem vkF_eq {α : Type} (a b : stack_frame α) (h : vF a b) (h' : kF a b) : a = b := by
  obtain ⟨n, l0, l, o⟩ := a
  obtain ⟨n', l0', l', o'⟩ := b
  obtain ⟨h1, rfl, rfl⟩ := h
  obtain ⟨h2, rfl, _, _⟩ := h'
  rw [fst_snd_ext l l' h2 h1]

theorem vkS_eq {α : Type} : ∀ (s t : List (stack_frame α)), vS s t → kS s t → s = t
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | a :: s, b :: t, h, h' => by rw [vkF_eq a b h.1 h'.1, vkS_eq s t h.2 h'.2]

/-! ### stack_size -/

theorem ssize_cons {α : Type} (f : stack_frame α) (xs : List (stack_frame α)) :
    stack_size (f :: xs) = OPTION_MAP2 (· + ·) (stack_size_frame f) (stack_size xs) := by
  change (match stack_size_frame f, stack_size xs with
    | some a, some b => some (a + b)
    | _, _ => none) = _
  cases stack_size_frame f <;> cases stack_size xs <;> rfl

theorem ssize_nil {α : Type} : stack_size ([] : List (stack_frame α)) = some 1 := rfl

theorem ssize_congr {α : Type} {R : stack_frame α → stack_frame α → Prop}
    (h : ∀ a b, R a b → stack_size_frame a = stack_size_frame b) :
    ∀ {s t : List (stack_frame α)}, LIST_REL R s t → stack_size s = stack_size t
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | a :: s, b :: t, hr => by rw [ssize_cons, ssize_cons, h a b hr.1, ssize_congr h hr.2]

theorem vF_size {α : Type} (a b : stack_frame α) (h : vF a b) : stack_size_frame a = stack_size_frame b := by
  obtain ⟨n, l0, l, o⟩ := a
  obtain ⟨n', l0', l', o'⟩ := b
  obtain ⟨_, rfl, rfl⟩ := h
  cases o <;> rfl

theorem kF_size {α : Type} (a b : stack_frame α) (h : kF a b) : stack_size_frame a = stack_size_frame b := by
  obtain ⟨n, l0, l, o⟩ := a
  obtain ⟨n', l0', l', o'⟩ := b
  obtain ⟨_, _, rfl, rfl⟩ := h
  cases o <;> rfl

theorem vS_size {α : Type} {s t : List (stack_frame α)} (h : vS s t) : stack_size s = stack_size t :=
  ssize_congr vF_size h
theorem kS_size {α : Type} {s t : List (stack_frame α)} (h : kS s t) : stack_size s = stack_size t :=
  ssize_congr kF_size h

theorem ssize_append {α : Type} (pre xs : List (stack_frame α)) (n : Nat)
    (h : stack_size (pre ++ xs) = some n) : ∃ m, stack_size xs = some m ∧ m ≤ n := by
  induction pre generalizing n with
  | nil => exact ⟨n, h, Nat.le_refl _⟩
  | cons f pre ih =>
    rw [List.cons_append, ssize_cons] at h
    cases h1 : stack_size_frame f with
    | none => rw [h1] at h; simp [OPTION_MAP2] at h
    | some a =>
      cases h2 : stack_size (pre ++ xs) with
      | none => rw [h1, h2] at h; simp [OPTION_MAP2] at h
      | some b =>
        rw [h1, h2] at h
        simp only [OPTION_MAP2, Option.some.injEq] at h
        obtain ⟨m, hm, hle⟩ := ih b h2
        exact ⟨m, hm, by omega⟩

theorem ssize_lastn {α : Type} (n : Nat) (xs : List (stack_frame α)) (x : Nat)
    (h : stack_size xs = some x) : ∃ m, stack_size (LASTN n xs) = some m ∧ m ≤ x := by
  obtain ⟨pre, hp⟩ := lastn_suffix n xs
  rw [hp] at h
  exact ssize_append pre _ x h

theorem ssize_pos {α : Type} (xs : List (stack_frame α)) : ∀ (n : Nat), stack_size xs = some n → 1 ≤ n := by
  induction xs with
  | nil => intro n h; rw [ssize_nil] at h; cases h; exact Nat.le_refl _
  | cons f xs ih =>
    intro n h
    obtain ⟨m, hm, hle⟩ := ssize_append [f] xs n h
    exact Nat.le_trans (ih m hm) hle

/-! ### enc_stack, dec_stack and gc -/

theorem dec_nil {α : Type} (xs : List (word_loc α)) :
    dec_stack xs [] = if xs = [] then some [] else none := by
  cases xs <;> simp [dec_stack]

theorem dec_cons {α : Type} (xs : List (word_loc α)) (n : Option Nat) (l0 l : List (Nat × word_loc α))
    (h : Option (Nat × Nat × Nat)) (st : List (stack_frame α)) :
    dec_stack xs (.StackFrame n l0 l h :: st) =
      if xs.length < l.length then none else
        (dec_stack (xs.drop l.length) st).map (fun s =>
          .StackFrame n l0 ((l.map Prod.fst).zip (xs.take l.length)) h :: s) := by
  cases xs <;> simp only [dec_stack]

theorem dec_kS {α : Type} (st : List (stack_frame α)) : ∀ (wl : List (word_loc α)) (st' : List (stack_frame α)),
    dec_stack wl st = some st' → kS st st' := by
  induction st with
  | nil =>
    intro wl st' h
    rw [dec_nil] at h
    split at h
    · cases h; trivial
    · cases h
  | cons f st ih =>
    intro wl st' h
    obtain ⟨n, l0, l, o⟩ := f
    rw [dec_cons] at h
    split at h
    · cases h
    · rename_i hl
      rw [Option.map_eq_some_iff] at h
      obtain ⟨s, hs, rfl⟩ := h
      refine ⟨⟨?_, rfl, rfl, rfl⟩, ih _ _ hs⟩
      rw [List.map_fst_zip]
      simp; omega

theorem enc_vS {α : Type} : ∀ (s t : List (stack_frame α)), vS s t → enc_stack s = enc_stack t
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | .StackFrame n l0 l o :: s, .StackFrame n' l0' l' o' :: t, h => by
    simp only [enc_stack]
    rw [enc_vS s t h.2, h.1.1]

theorem dec_vS {α : Type} (st : List (stack_frame α)) : ∀ (wl : List (word_loc α)) (st' x : List (stack_frame α)),
    vS st st' → dec_stack wl st = some x → ∃ y, dec_stack wl st' = some y ∧ vS x y := by
  induction st with
  | nil =>
    intro wl st' x hv h
    cases st' with
    | nil => exact ⟨x, h, vS_refl x⟩
    | cons => exact hv.elim
  | cons f st ih =>
    intro wl st' x hv h
    obtain ⟨n, l0, l, o⟩ := f
    cases st' with
    | nil => exact hv.elim
    | cons f' st' =>
    obtain ⟨n', l0', l', o'⟩ := f'
    obtain ⟨⟨hl, rfl, rfl⟩, ht⟩ := hv
    have hlen : l.length = l'.length := by simpa using congrArg List.length hl
    rw [dec_cons] at h ⊢
    rw [← hlen]
    split at h
    · cases h
    · rename_i hlt
      rw [Option.map_eq_some_iff] at h
      obtain ⟨s, hs, rfl⟩ := h
      obtain ⟨y, hy, hvy⟩ := ih _ _ _ ht hs
      rw [if_neg hlt, hy]
      refine ⟨_, rfl, ⟨?_, rfl, rfl⟩, hvy⟩
      rw [List.map_snd_zip, List.map_snd_zip] <;> simp <;> omega

theorem gc_eq {α C F : Type} (s : state α C F) :
    gc s = match s.gc_fun (enc_stack s.stack, s.memory, s.mdomain, s.store) with
      | none => none
      | some (wl, m, st) => (dec_stack wl s.stack).map (fun stk =>
          { { { s with stack := stk } with store := st } with memory := m }) := by
  unfold gc
  cases s.gc_fun (enc_stack s.stack, s.memory, s.mdomain, s.store) with
  | none => rfl
  | some p =>
    obtain ⟨wl, m, st⟩ := p
    dsimp only
    cases dec_stack wl s.stack <;> rfl

theorem gc_inv {α C F : Type} {s x : state α C F} (h : gc s = some x) :
    ∃ stk st m, x = { s with stack := stk, store := st, memory := m } ∧ kS s.stack stk := by
  rw [gc_eq] at h
  split at h
  · cases h
  · rename_i wl m st _
    rw [Option.map_eq_some_iff] at h
    obtain ⟨stk, hs, rfl⟩ := h
    exact ⟨stk, st, m, rfl, dec_kS _ _ _ hs⟩

theorem gc_vS {α C F C' F' : Type} {s x : state α C F} {t : state α C' F'}
    (h1 : s.gc_fun = t.gc_fun) (h2 : s.memory = t.memory) (h3 : s.mdomain = t.mdomain)
    (h4 : s.store = t.store) (hv : vS s.stack t.stack) (h : gc s = some x) :
    ∃ stk, gc t = some { t with stack := stk, store := x.store, memory := x.memory } ∧
      vS x.stack stk ∧ kS t.stack stk := by
  rw [gc_eq] at h
  rw [gc_eq]
  rw [← h1, ← h2, ← h3, ← h4, ← enc_vS _ _ hv]
  split at h
  · cases h
  · rename_i wl m st he
    rw [Option.map_eq_some_iff] at h
    obtain ⟨stk, hs, rfl⟩ := h
    obtain ⟨y, hy, hvy⟩ := dec_vS _ _ _ _ hv hs
    simp only [he, hy]
    exact ⟨y, rfl, hvy, dec_kS _ _ _ hy⟩

/-! ### push_env, pop_env -/

/-- The frame pushed by `push_env`. -/
def pF {α C F : Type} (envs : num_map (word_loc α) × num_map (word_loc α))
    (h : Option (Nat × prog × Nat × Nat)) (s : state α C F) : stack_frame α :=
  .StackFrame s.locals_size (sptree.toAList envs.1) (env_to_list envs.2 s.permute).1
    (h.map (fun h => (s.handler, h.2.2.1, h.2.2.2)))

theorem push_stack {α C F : Type} (envs : num_map (word_loc α) × num_map (word_loc α))
    (h : Option (Nat × prog × Nat × Nat)) (s : state α C F) :
    (push_env envs h s).stack = pF envs h s :: s.stack := rfl

/-- `pop_env` in terms of the top frame. -/
def popF {α C F : Type} (f : stack_frame α) (xs : List (stack_frame α)) (s : state α C F) : state α C F :=
  match f with
  | .StackFrame m e0 e o => { s with
      locals := sptree.union (sptree.fromAList e) (sptree.fromAList e0), stack := xs, locals_size := m,
      handler := match o with | none => s.handler | some h => h.1 }

theorem pop_cons {α C F : Type} (f : stack_frame α) (xs : List (stack_frame α)) (s : state α C F)
    (h : s.stack = f :: xs) : pop_env s = some (popF f xs s) := by
  unfold pop_env
  rw [h]
  obtain ⟨m, e0, e, o⟩ := f
  rcases o with _ | ⟨a, b, c⟩ <;> rfl

theorem pop_nil {α C F : Type} (s : state α C F) (h : s.stack = []) : pop_env s = none := by
  unfold pop_env
  rw [h]

theorem pop_inv {α C F : Type} {s t : state α C F} (h : pop_env s = some t) :
    ∃ f xs, s.stack = f :: xs ∧ t = popF f xs s := by
  cases hs : s.stack with
  | nil => rw [pop_nil s hs] at h; cases h
  | cons f xs => rw [pop_cons f xs s hs] at h; cases h; exact ⟨f, xs, rfl, rfl⟩

theorem popF_domain {α C F : Type} (envs : num_map (word_loc α) × num_map (word_loc α))
    (p : Nat → Nat → Nat) (m : Option Nat) (o : Option (Nat × Nat × Nat)) (l : List (Nat × word_loc α))
    (hl : (env_to_list envs.2 p).1.map Prod.fst = l.map Prod.fst) :
    sptree.domain (sptree.union (sptree.fromAList l) (sptree.fromAList (sptree.toAList envs.1))) =
      UNION (sptree.domain envs.2) (sptree.domain envs.1) := by
  apply Aux.set_ext
  intro k
  rw [domain_union, domain_fromAList, domain_fromAList, ← hl, mem_keys, mem_keys_e2l]
  exact Iff.rfl

/-- If the stack after a body has the keys of the pushed stack, popping restores the shape. -/
theorem push_pop {α C F C' F' : Type} (envs : num_map (word_loc α) × num_map (word_loc α))
    (h : Option (Nat × prog × Nat × Nat)) (s : state α C F) (t : state α C' F')
    (hk : kS (push_env envs h s).stack t.stack) :
    ∃ l ls, t.stack = .StackFrame s.locals_size (sptree.toAList envs.1) l
          (h.map (fun h => (s.handler, h.2.2.1, h.2.2.2))) :: ls ∧
      (env_to_list envs.2 s.permute).1.map Prod.fst = l.map Prod.fst ∧ kS s.stack ls ∧
      pop_env t = some (popF (.StackFrame s.locals_size (sptree.toAList envs.1) l
          (h.map (fun h => (s.handler, h.2.2.1, h.2.2.2)))) ls t) := by
  rw [push_stack] at hk
  obtain ⟨f, ls, ht, h1, h2⟩ := lr_cons_left hk
  obtain ⟨m, e0, l, o⟩ := f
  obtain ⟨a, rfl, rfl, rfl⟩ := h1
  exact ⟨l, ls, ht, a, h2, pop_cons _ _ _ ht⟩

end Aux.M12PartC
