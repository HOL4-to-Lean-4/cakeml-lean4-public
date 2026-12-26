/-
  The sequential code made by `parmove` performs the parallel move.
  Direct proof by an invariant of `fstep`; nothing of `Parmove.lean` but its definitions is used.
-/
import CakeML.Compiler.Backend.RegAlloc.Parmove

open HOL
open Classical
noncomputable section
namespace Aux.M13PartM

section
variable {α β : Type}

/-- Every source has a value when it is read. -/
def Dfd : List (Option α × Option α) → (Option α → Option β) → Prop
  | [], _ => True
  | (d,s) :: l, ρ => (ρ s).isSome ∧ Dfd l (fun x => if x = d then ρ s else ρ x)

theorem seq_cons (d s : Option α) (l) (ρ : Option α → Option β) :
    parmove.seqsem ((d,s)::l) ρ = parmove.seqsem l (fun x => if x = d then ρ s else ρ x) := by
  funext x
  rw [parmove.seqsem]
  congr 1
  funext y
  unfold HOL.UPDATE
  by_cases h : y = d
  · subst h; simp
  · simp [h, Ne.symm h]

theorem seq_nil (ρ : Option α → Option β) : parmove.seqsem [] ρ = ρ := by
  funext x; rw [parmove.seqsem]

theorem seq_append : ∀ (l l' : List (Option α × Option α)) (ρ : Option α → Option β),
    parmove.seqsem (l ++ l') ρ = parmove.seqsem l' (parmove.seqsem l ρ)
  | [], l', ρ => by rw [seq_nil]; rfl
  | (d,s) :: l, l', ρ => by
    rw [List.cons_append, seq_cons, seq_cons, seq_append l l']

theorem dfd_append : ∀ (l l' : List (Option α × Option α)) (ρ : Option α → Option β),
    Dfd l ρ → Dfd l' (parmove.seqsem l ρ) → Dfd (l ++ l') ρ
  | [], l', ρ, _, h => by rw [seq_nil] at h; exact h
  | (d,s) :: l, l', ρ, h1, h2 => ⟨h1.1, dfd_append l l' _ h1.2 (by rw [seq_cons] at h2; exact h2)⟩

theorem split_spec {γ δ : Type} (P : γ → Prop) : ∀ (l : List γ) (kk : List γ → List γ → δ),
    ((∀ p ∈ l, ¬ P p) ∧ HOL.splitAtPki (fun _ p => P p) kk l = kk l []) ∨
    (∃ t1 r t2, l = t1 ++ r :: t2 ∧ P r ∧ HOL.splitAtPki (fun _ p => P p) kk l = kk t1 (r :: t2))
  | [], kk => .inl ⟨by simp, rfl⟩
  | h :: t, kk => by
    by_cases hp : P h
    · exact .inr ⟨[], h, t, rfl, hp, by rw [HOL.splitAtPki, if_pos hp]⟩
    · have e : HOL.splitAtPki (fun _ p => P p) kk (h :: t) =
          HOL.splitAtPki (fun _ p => P p) (fun p s => kk (h :: p) s) t := by
        rw [HOL.splitAtPki, if_neg hp]; rfl
      rcases split_spec P t (fun p s => kk (h :: p) s) with ⟨h1, h2⟩ | ⟨t1, r, t2, h1, h2, h3⟩
      · refine .inl ⟨?_, e.trans h2⟩
        intro p hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hp
        · exact h1 p hm
      · exact .inr ⟨h :: t1, r, t2, by rw [h1]; rfl, h2, e.trans h3⟩

theorem path_split : ∀ (b : List (Option α × Option α)) (x), parmove.path (x :: b) → b ≠ [] →
    ∃ b0 l, b = b0 ++ [l] ∧ ∀ p ∈ x :: b0, ∃ q ∈ b, q.1 = p.2
  | [], _, _, h => absurd rfl h
  | [y], (c,b'), h, _ => ⟨[], y, rfl, by
      intro p hp
      obtain ⟨y1, y2⟩ := y
      rw [parmove.path] at h
      cases (List.mem_singleton.1 hp)
      exact ⟨(y1,y2), by simp, h.1⟩⟩
  | y :: z :: c, (c1,b'), h, _ => by
    obtain ⟨y1, y2⟩ := y
    rw [parmove.path] at h
    obtain ⟨b0, l, h1, h2⟩ := path_split (z :: c) (y1,y2) h.2 (by simp)
    refine ⟨(y1,y2) :: b0, l, by rw [h1]; rfl, ?_⟩
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨(y1,y2), by simp, h.1⟩
    · obtain ⟨q, h3, h4⟩ := h2 p hp
      exact ⟨q, List.mem_cons_of_mem _ h3, h4⟩

theorem path_tl {x : Option α × Option α} {l} (h : parmove.path (x :: l)) : parmove.path l := by
  cases l with
  | nil => trivial
  | cons y l => obtain ⟨_,_⟩ := x; obtain ⟨_,_⟩ := y; rw [parmove.path] at h; exact h.2

theorem path_last (d s s' : Option α) : ∀ (b : List (Option α × Option α)), parmove.path (b ++ [(d,s)]) →
    parmove.path (b ++ [(d,s')])
  | [], _ => trivial
  | [(c,b')], h => by
    simp only [List.cons_append, List.nil_append] at h ⊢
    rw [parmove.path] at h ⊢; exact ⟨h.1, trivial⟩
  | (c,b') :: (y1,y2) :: l, h => by
    simp only [List.cons_append] at h ⊢
    rw [parmove.path] at h ⊢
    exact ⟨h.1, path_last d s s' ((y1,y2) :: l) h.2⟩

/-- The invariant: every pending move would now give its target the right value. -/
structure PI (P : α → Prop) (T ρ0 : Option α → Option β) (p : parmove.state α) : Prop where
  dfd : Dfd p.2.2.reverse ρ0
  src : ∀ d s, (d,s) ∈ p.1 ++ p.2.1 → parmove.seqsem p.2.2.reverse ρ0 s = T d
  rest : ∀ x, (∀ s, (some x,s) ∉ p.1 ++ p.2.1) → parmove.seqsem p.2.2.reverse ρ0 (some x) = T (some x)
  nodup : ((p.1 ++ p.2.1).map Prod.fst).Nodup
  dsome : ∀ d s, (d,s) ∈ p.1 ++ p.2.1 → ∃ a, d = some a ∧ P a ∧ (T d).isSome
  ssome : ∀ d s, (d,s) ∈ p.1 → s ≠ none
  pth : parmove.path p.2.1
  dst : ∀ d s, (d,s) ∈ p.2.2 → ∀ a, d = some a → P a

variable {P : α → Prop} {T ρ0 : Option α → Option β}

theorem fstep_cont (m b l : List (Option α × Option α)) (d s : Option α) :
    ∃ kk : List (Option α × Option α) → List (Option α × Option α) → parmove.state α,
      parmove.fstep (m,(d,s)::b,l) = HOL.splitAtPki (fun _ p => p.2 = d) kk m ∧
      (∀ t1 r t2, kk t1 (r::t2) = (t1++t2,r::(d,s)::b,l)) ∧
      (b = [] → ∀ t, kk t [] = (m,[],(d,s)::l)) ∧
      (∀ b0 d2 s2, b = b0 ++ [(d2,s2)] → (s2 = d → ∀ t, kk t [] = (m,b0 ++ [(d2,none)],(d,s)::(none,d)::l)) ∧
        (s2 ≠ d → ∀ t, kk t [] = (m,b,(d,s)::l))) := by
  have key : ∀ b0 d2 s2, b = b0 ++ [(d2,s2)] → b ≠ [] ∧ b.getLast? = some (d2,s2) ∧ b.dropLast = b0 := by
    rintro b0 d2 s2 rfl
    simp
  have sn : ∀ (x : Option α × Option α) (l : List (Option α × Option α)), HOL.SNOC x l = l ++ [x] := by
    intro x l
    induction l with
    | nil => rfl
    | cons y l ih => rw [HOL.SNOC, ih]; rfl
  cases m with
  | nil =>
    apply Exists.intro
    apply And.intro
    · rw [parmove.fstep]
    refine ⟨?_, fun h t => ?_, fun b0 d2 s2 h => ⟨fun h1 t => ?_, fun h1 t => ?_⟩⟩
    · exact fun _ _ _ => rfl
    · subst h; rfl
    · obtain ⟨k1, k2, k3⟩ := key b0 d2 s2 h
      simp only [if_neg k1, k2, if_pos h1, k3, sn]
    · obtain ⟨k1, k2, k3⟩ := key b0 d2 s2 h
      simp only [if_neg k1, k2, if_neg h1]
  | cons y m =>
    apply Exists.intro
    apply And.intro
    · rw [parmove.fstep]
    refine ⟨?_, fun h t => ?_, fun b0 d2 s2 h => ⟨fun h1 t => ?_, fun h1 t => ?_⟩⟩
    · exact fun _ _ _ => rfl
    · subst h; rfl
    · obtain ⟨k1, k2, k3⟩ := key b0 d2 s2 h
      simp only [if_neg k1, k2, if_pos h1, k3, sn]
    · obtain ⟨k1, k2, k3⟩ := key b0 d2 s2 h
      simp only [if_neg k1, k2, if_neg h1]

theorem fstep_cases (m b l : List (Option α × Option α)) (d s : Option α) :
    (∃ t1 r t2, m = t1 ++ r :: t2 ∧ r.2 = d ∧ parmove.fstep (m,(d,s)::b,l) = (t1++t2,r::(d,s)::b,l)) ∨
    ((∀ p ∈ m, ¬ p.2 = d) ∧ (b = [] → parmove.fstep (m,(d,s)::b,l) = (m,[],(d,s)::l)) ∧
      (∀ b0 d2 s2, b = b0 ++ [(d2,s2)] →
        (s2 = d → parmove.fstep (m,(d,s)::b,l) = (m,b0 ++ [(d2,none)],(d,s)::(none,d)::l)) ∧
        (s2 ≠ d → parmove.fstep (m,(d,s)::b,l) = (m,b,(d,s)::l)))) := by
  obtain ⟨kk, e, k1, k2, k3⟩ := fstep_cont m b l d s
  rcases split_spec (fun p : Option α × Option α => p.2 = d) m kk with ⟨h1, h2⟩ | ⟨t1, r, t2, h1, h2, h3⟩
  · exact .inr ⟨h1, fun h => e.trans (h2.trans (k2 h m)), fun b0 d2 s2 h =>
      ⟨fun h4 => e.trans (h2.trans ((k3 b0 d2 s2 h).1 h4 m)), fun h4 => e.trans (h2.trans ((k3 b0 d2 s2 h).2 h4 m))⟩⟩
  · exact .inl ⟨t1, r, t2, h1, h2, e.trans (h3.trans (k1 _ _ _))⟩

theorem exec_env (d s : Option α) (l) (ρ0 : Option α → Option β) :
    parmove.seqsem (((d,s) :: l).reverse) ρ0 =
      fun x => if x = d then parmove.seqsem l.reverse ρ0 s else parmove.seqsem l.reverse ρ0 x := by
  rw [List.reverse_cons, seq_append, seq_cons, seq_nil]

theorem exec_dfd {d s : Option α} {l} {ρ0 : Option α → Option β} (h : Dfd l.reverse ρ0)
    (h2 : (parmove.seqsem l.reverse ρ0 s).isSome) : Dfd ((d,s) :: l).reverse ρ0 := by
  rw [List.reverse_cons]; exact dfd_append _ _ _ h ⟨h2, trivial⟩

/-- Doing the move `(d,s)` of the head of the path. -/
theorem PI.exec {m b : List (Option α × Option α)} {l} {d s : Option α} (h : PI P T ρ0 (m,(d,s)::b,l))
    (hn : ∀ p ∈ m ++ b, p.2 ≠ d) : PI P T ρ0 (m,b,(d,s)::l) := by
  have hmem : (d,s) ∈ m ++ (d,s) :: b := by simp
  have hs := h.src d s hmem
  obtain ⟨a, ha, hP, hT⟩ := h.dsome d s hmem
  have hsub : ∀ p, p ∈ m ++ b → p ∈ m ++ (d,s) :: b := by
    intro p hp; simp only [List.mem_append, List.mem_cons] at hp ⊢; rcases hp with hp | hp <;> simp [hp]
  have hnd := h.nodup
  have hp : List.Perm (m ++ (d,s) :: b) ((d,s) :: (m ++ b)) := List.perm_middle
  have hnd := (hp.map Prod.fst).nodup_iff.1 hnd
  rw [List.map_cons, List.nodup_cons] at hnd
  refine ⟨exec_dfd h.dfd (by rw [hs]; exact hT), ?_, ?_, hnd.2, fun d' s' hm => h.dsome d' s' (hsub _ hm), h.ssome,
    path_tl h.pth, ?_⟩
  · intro d' s' hm
    show parmove.seqsem ((d,s)::l).reverse ρ0 s' = _
    rw [exec_env]
    dsimp only
    rw [if_neg (hn _ hm)]
    exact h.src d' s' (hsub _ hm)
  · intro x hx
    show parmove.seqsem ((d,s)::l).reverse ρ0 _ = _
    rw [exec_env]
    dsimp only
    by_cases hxd : some x = d
    · rw [if_pos hxd, hxd]; exact hs
    · rw [if_neg hxd]
      refine h.rest x (fun s' hm => ?_)
      simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with hm | hm | hm
      · exact hx s' (by simp [hm])
      · exact hxd hm.1
      · exact hx s' (by simp [hm])
  · intro d' s' hm a' ha'
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm; rw [ha] at ha'; cases ha'; exact hP
    · exact h.dst d' s' hm a' ha'

theorem PI.fstep {p : parmove.state α} (h : PI P T ρ0 p) : PI P T ρ0 (parmove.fstep p) := by
  obtain ⟨m, σ, l⟩ := p
  cases σ with
  | nil =>
    cases m with
    | nil => exact h
    | cons x m =>
      obtain ⟨d, s⟩ := x
      rw [parmove.fstep]
      split
      · rename_i hsd
        subst hsd
        have hs := h.src s s (by simp)
        have hnd := h.nodup
        simp only [List.append_nil, List.map_cons, List.nodup_cons] at hnd
        refine ⟨h.dfd, fun d' s' hm => h.src d' s' (by simp at hm; simp [hm]), ?_, by simpa using hnd.2,
          fun d' s' hm => h.dsome d' s' (by simp at hm; simp [hm]), fun d' s' hm => h.ssome d' s' (List.mem_cons_of_mem _ hm),
          trivial, h.dst⟩
        intro x hx
        by_cases hxs : some x = s
        · rw [hxs]; exact hs
        · refine h.rest x (fun s' hm => ?_)
          simp only [List.append_nil, List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with hm | hm
          · exact hxs hm.1
          · exact hx s' (by simp [hm])
      · have hp : List.Perm (((d,s) :: m) ++ []) (m ++ [(d,s)]) := by
          rw [List.append_nil]; exact (List.perm_append_singleton _ _).symm
        exact ⟨h.dfd, fun d' s' hm => h.src d' s' (hp.mem_iff.2 hm), fun x hx => h.rest x (fun s' hm => hx s' (hp.mem_iff.1 hm)),
          (hp.map Prod.fst).nodup_iff.1 h.nodup, fun d' s' hm => h.dsome d' s' (hp.mem_iff.2 hm),
          fun d' s' hm => h.ssome d' s' (List.mem_cons_of_mem _ hm), trivial, h.dst⟩
  | cons x b =>
    obtain ⟨d, s⟩ := x
    rcases fstep_cases m b l d s with ⟨t1, r, t2, h1, h2, h3⟩ | ⟨h1, k1, k2⟩
    rotate_left
    · by_cases hb : b = []
      · subst hb
        rw [k1 rfl]
        exact h.exec (by simpa using h1)
      · clear k1
        obtain ⟨b0, ⟨d2, s2⟩, rfl, hp⟩ := path_split b (d,s) h.pth hb
        have k2 := k2 b0 d2 s2 rfl
        have hnd := h.nodup
        have hpm : List.Perm (m ++ (d,s) :: (b0 ++ [(d2,s2)])) ((d,s) :: (m ++ (b0 ++ [(d2,s2)]))) := List.perm_middle
        have hnd := (hpm.map Prod.fst).nodup_iff.1 hnd
        rw [List.map_cons, List.nodup_cons] at hnd
        have hb0 : ∀ p ∈ b0, p.2 ≠ d := by
          intro p hpm e
          obtain ⟨q, h3, h4⟩ := hp p (List.mem_cons_of_mem _ hpm)
          exact hnd.1 (List.mem_map.2 ⟨q, List.mem_append_right _ h3, h4.trans e⟩)
        by_cases hs2 : s2 = d
        · rw [k2.1 hs2]
          clear k2
          subst hs2
          show PI P T ρ0 (m,b0 ++ [(d2,none)],(s2,s)::(none,s2)::l)
          have hl : ∀ d' s', (d',s') ∈ m ++ (s2,s) :: b0 → (d',s') ∈ m ++ (s2,s) :: (b0 ++ [(d2,s2)]) := by
            intro d' s' hm
            simp only [List.mem_append, List.mem_cons] at hm ⊢
            rcases hm with hm | hm | hm <;> simp [hm]
          have hl2 : (d2,s2) ∈ m ++ (s2,s) :: (b0 ++ [(d2,s2)]) := by simp
          have hsn : s ≠ none := by
            obtain ⟨q, h3, h4⟩ := hp (s2,s) (by simp)
            obtain ⟨a, h5, _⟩ := h.dsome q.1 q.2 (by
              show q ∈ _
              exact List.mem_append_right _ (List.mem_cons_of_mem _ h3))
            rw [← show q.1 = s from h4, h5]; simp
          obtain ⟨a2, ha2, _⟩ := h.dsome s2 s (by simp)
          have hs2n : s2 ≠ none := by rw [ha2]; simp
          -- after saving the target in the temporary
          have h' : PI P T ρ0 (m,(s2,s)::(b0 ++ [(d2,none)]),(none,s2)::l) := by
            have hmem : ∀ d' s', (d',s') ∈ m ++ (s2,s) :: (b0 ++ [(d2,none)]) →
                (d',s') ∈ m ++ (s2,s) :: b0 ∨ (d' = d2 ∧ s' = none) := by
              intro d' s' hm
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm ⊢
              rcases hm with hm | hm | hm | hm <;> simp [hm]
            refine ⟨exec_dfd h.dfd ?_, ?_, ?_, ?_, ?_, h.ssome, ?_, ?_⟩
            · have h5 := h.src d2 s2 hl2
              have h5 : parmove.seqsem l.reverse ρ0 s2 = _ := h5
              rw [h5]; exact (h.dsome d2 s2 hl2).choose_spec.2.2
            · intro d' s' hm
              show parmove.seqsem ((none,s2)::l).reverse ρ0 s' = _
              rw [exec_env]
              dsimp only
              rcases hmem d' s' hm with hm | ⟨rfl, rfl⟩
              · rw [if_neg]
                · exact h.src d' s' (hl _ _ hm)
                · rintro rfl
                  simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at hm
                  rcases hm with hm | hm | hm
                  · exact h.ssome _ _ hm rfl
                  · exact hsn hm.2.symm
                  · obtain ⟨q, h3, h4⟩ := hp _ (List.mem_cons_of_mem _ hm)
                    obtain ⟨a, h5, _⟩ := h.dsome q.1 q.2 (by
                      show q ∈ _
                      exact List.mem_append_right _ (List.mem_cons_of_mem _ h3))
                    rw [show q.1 = none from h4] at h5; cases h5
              · rw [if_pos rfl]; exact h.src _ _ hl2
            · intro x hx
              show parmove.seqsem ((none,s2)::l).reverse ρ0 _ = _
              rw [exec_env]
              dsimp only
              rw [if_neg (by simp)]
              refine h.rest x (fun s' hm => ?_)
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
              rcases hm with hm | hm | hm | hm
              · exact hx s' (by simp [hm])
              · exact hx s (by simp [hm])
              · exact hx s' (by simp [hm])
              · exact hx none (by simp [hm])
            · have := h.nodup
              simpa using this
            · intro d' s' hm
              rcases hmem d' s' hm with hm | ⟨rfl, rfl⟩
              · exact h.dsome d' s' (hl _ _ hm)
              · exact h.dsome _ _ hl2
            · exact path_last d2 s2 none ((s2,s) :: b0) h.pth
            · intro d' s' hm a' ha'
              rcases List.mem_cons.1 hm with hm | hm
              · cases hm; cases ha'
              · exact h.dst d' s' hm a' ha'
          refine h'.exec ?_
          intro p hpm
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpm
          rcases hpm with hpm | hpm | hpm
          · exact h1 p hpm
          · exact hb0 p hpm
          · rw [hpm]; exact hs2n.symm
        · rw [k2.2 hs2]
          refine h.exec ?_
          intro p hpm
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpm
          rcases hpm with hpm | hpm | hpm
          · exact h1 p hpm
          · exact hb0 p hpm
          · rw [hpm]; exact hs2
    · rw [h3]
      clear h3
      obtain ⟨d2, s2⟩ := r
      have h2 : s2 = d := h2
      subst h2; subst h1
      have hp : List.Perm ((t1 ++ (d2,s2) :: t2) ++ (s2,s) :: b) ((t1 ++ t2) ++ (d2,s2) :: (s2,s) :: b) := by
        rw [List.append_assoc, List.append_assoc]
        refine List.Perm.append_left _ ?_
        exact (List.perm_middle (l₁ := t2)).symm
      exact ⟨h.dfd, fun d' s' hm => h.src d' s' (hp.mem_iff.2 hm), fun x hx => h.rest x (fun s' hm => hx s' (hp.mem_iff.1 hm)),
        (hp.map Prod.fst).nodup_iff.1 h.nodup, fun d' s' hm => h.dsome d' s' (hp.mem_iff.2 hm),
        fun d' s' hm => h.ssome d' s' (by
          have hm : (d',s') ∈ t1 ++ t2 := hm
          show _ ∈ t1 ++ (d2,s2) :: t2
          simp only [List.mem_append, List.mem_cons] at hm ⊢; rcases hm with hm | hm <;> simp [hm]),
        by rw [parmove.path]; exact ⟨rfl, h.pth⟩, h.dst⟩

theorem fstep_size (p : parmove.state α) (h : ¬ (p.1 = [] ∧ p.2.1 = [])) :
    2 * (parmove.fstep p).1.length + (parmove.fstep p).2.1.length < 2 * p.1.length + p.2.1.length := by
  obtain ⟨m, σ, l⟩ := p
  cases σ with
  | nil =>
    cases m with
    | nil => exact absurd ⟨rfl, rfl⟩ h
    | cons x m =>
      obtain ⟨d, s⟩ := x
      rw [parmove.fstep]
      split <;> simp <;> omega
  | cons x b =>
    obtain ⟨d, s⟩ := x
    rcases fstep_cases m b l d s with ⟨t1, r, t2, h1, h2, h3⟩ | ⟨h1, k1, k2⟩
    · rw [h3, h1]; simp; omega
    · rcases List.eq_nil_or_concat b with hb | ⟨b0, ⟨d2, s2⟩, hb⟩
      · rw [k1 hb]; simp
      · have hb : b = b0 ++ [(d2,s2)] := by simpa using hb
        by_cases hs2 : s2 = d
        · rw [(k2 b0 d2 s2 hb).1 hs2, hb]; simp
        · rw [(k2 b0 d2 s2 hb).2 hs2]; simp

theorem PI.fuel : ∀ (n : Nat) (p : parmove.state α), PI P T ρ0 p → 2 * p.1.length + p.2.1.length < n →
    PI P T ρ0 (parmove.pmov_fuel n p) ∧ (parmove.pmov_fuel n p).1 = [] ∧ (parmove.pmov_fuel n p).2.1 = []
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, (m,σ,l), h, hn => by
    by_cases h0 : m = [] ∧ σ = []
    · obtain ⟨rfl, rfl⟩ := h0
      exact ⟨h, rfl, rfl⟩
    · have e : parmove.pmov_fuel (n+1) (m,σ,l) = parmove.pmov_fuel n (parmove.fstep (m,σ,l)) := by
        cases m with
        | cons a m => rfl
        | nil =>
          cases σ with
          | cons a σ => rfl
          | nil => exact absurd ⟨rfl, rfl⟩ h0
      rw [e]
      have := fstep_size (m,σ,l) h0
      exact PI.fuel n _ h.fstep (by dsimp only at hn this; omega)

/-- `parmove` does the moves in parallel. -/
theorem parmove_ok (xs : List (α × α)) (hx : (xs.map Prod.fst).Nodup)
    (h1 : ∀ d s, (d,s) ∈ xs → ρ0 (some s) = T (some d) ∧ (T (some d)).isSome ∧ P d)
    (h2 : ∀ x, (∀ s, (x,s) ∉ xs) → ρ0 (some x) = T (some x)) :
    Dfd (parmove.parmove xs) ρ0 ∧ (∀ x, parmove.seqsem (parmove.parmove xs) ρ0 (some x) = T (some x)) ∧
      ∀ d s, (some d,s) ∈ parmove.parmove xs → P d := by
  have hi : PI P T ρ0 (xs.map (fun p => (some p.1,some p.2)),[],[]) := by
    have hmem : ∀ d s, (d,s) ∈ xs.map (fun p => (some p.1,some p.2)) ++ [] → ∃ a b, (a,b) ∈ xs ∧ d = some a ∧ s = some b := by
      intro d s hm
      rw [List.append_nil] at hm
      obtain ⟨⟨a, b⟩, h3, h4⟩ := List.mem_map.1 hm
      cases h4; exact ⟨a, b, h3, rfl, rfl⟩
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, trivial, by simp⟩
    · intro d s hm
      obtain ⟨a, b, h3, rfl, rfl⟩ := hmem d s hm
      exact (congrFun (seq_nil ρ0) _).trans (h1 a b h3).1
    · intro x hx
      refine (congrFun (seq_nil ρ0) _).trans (h2 x (fun s hs => hx (some s) ?_))
      rw [List.append_nil]
      exact List.mem_map.2 ⟨(x,s), hs, rfl⟩
    · rw [List.append_nil, List.map_map]
      show (xs.map (fun p => some p.1)).Nodup
      have : (xs.map (fun p => some p.1)) = (xs.map Prod.fst).map some := by rw [List.map_map]; rfl
      rw [this]
      exact List.Pairwise.map _ (fun a b h e => h (Option.some.inj e)) hx
    · intro d s hm
      obtain ⟨a, b, h3, rfl, rfl⟩ := hmem d s hm
      exact ⟨a, rfl, (h1 a b h3).2.2, (h1 a b h3).2.1⟩
    · intro d s hm
      obtain ⟨a, b, h3, rfl, rfl⟩ := hmem d s (by rw [List.append_nil]; exact hm)
      simp
  obtain ⟨h3, h4, h5⟩ := hi.fuel (2 * (xs.map (fun p => (some p.1,some p.2))).length + ([] : List (Option α × Option α)).length + 1) _
    (Nat.lt_succ_self _)
  refine ⟨h3.dfd, fun x => h3.rest x (fun s hm => ?_), fun d s hm => h3.dst (some d) s (List.mem_reverse.1 hm) d rfl⟩
  rw [h4, h5] at hm; cases hm

end
end Aux.M13PartM
