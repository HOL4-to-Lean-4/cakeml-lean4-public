import CakeML.Aux.M12PartC.Locals
import CakeML.Compiler.Backend.Semantics.WordProps

/-! Congruence of `Loop` and `Call` in their sub-programs. -/

open Classical
noncomputable section
namespace Aux.M13PartI
open HOL wordLang wordSem
open Aux.M12PartC

theorem insert_shadow {β : Type} (a b : β) (k : Nat) (t : spt β) :
    sptree.insert k a (sptree.insert k b t) = sptree.insert k a t := by
  rcases Aux.key_cases k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> cases t <;>
    simp only [Aux.insert_zero, Aux.insert_odd, Aux.insert_even] <;>
    rw [insert_shadow a b m]
termination_by k
decreasing_by all_goals omega

variable {α C F : Type}

/-- equal outcomes unless the first is an error -/
def Te (x y : Option (result α) × state α C F) : Prop := x.1 = some .Error ∨ y = x

/-- related handlers -/
def HR (R : Option (result α) × state α C F → Option (result α) × state α C F → Prop) :
    Option (Nat × prog × Nat × Nat) → Option (Nat × prog × Nat × Nat) → Prop
  | none, none => True
  | some (n, p, a, b), some (n', p', a', b') =>
      n = n' ∧ a = a' ∧ b = b' ∧ ∀ st, R (evaluate (p, st)) (evaluate (p', st))
  | _, _ => False

theorem callRet_cong (R : Option (result α) × state α C F → Option (result α) × state α C F → Prop)
    (hrefl : ∀ x, R x x) (ns : List Nat) (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (rh rh' : prog) (hr : ∀ st, R (evaluate (rh, st)) (evaluate (rh', st))) (l1 l2 : Nat)
    (h h' : Option (Nat × prog × Nat × Nat)) (hh : HR R h h') (r : Option (result α) × state α C F) :
    R (callRet ns envs rh l1 l2 h r) (callRet ns envs rh' l1 l2 h' r) := by
  obtain ⟨r, t⟩ := r
  rcases r with _ | r
  · exact hrefl _
  · cases r with
    | Result v ys =>
      simp only [callRet]
      split
      · exact hrefl _
      · split
        · exact hrefl _
        · split
          · exact hr _
          · exact hrefl _
    | Exception v w =>
      rcases h with _ | ⟨n, p, a, b⟩ <;> rcases h' with _ | ⟨n', p', a', b'⟩
      · exact hrefl _
      · exact hh.elim
      · exact hh.elim
      · obtain ⟨rfl, rfl, rfl, hp⟩ := hh
        simp only [callRet]
        split
        · exact hrefl _
        · split
          · exact hp _
          · exact hrefl _
    | _ => exact hrefl _

theorem callSt_handler (args1 : List (word_loc α)) (ss : Option Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (R : Option (result α) × state α C F → Option (result α) × state α C F → Prop)
    (h h' : Option (Nat × prog × Nat × Nat)) (hh : HR R h h') (s : state α C F)
    (loc : HOL.num_map (word_loc α)) :
    callSt args1 ss envs h' { s with locals := loc } = callSt args1 ss envs h s ∧
    (call_env args1 ss (push_env envs h' { s with locals := loc })).stack_max =
      (call_env args1 ss (push_env envs h s)).stack_max := by
  rcases h with _ | ⟨n, p, a, b⟩ <;> rcases h' with _ | ⟨n', p', a', b'⟩
  · exact ⟨rfl, rfl⟩
  · exact hh.elim
  · exact hh.elim
  · obtain ⟨rfl, rfl, rfl, -⟩ := hh
    exact ⟨rfl, rfl⟩

theorem call_cong (R : Option (result α) × state α C F → Option (result α) × state α C F → Prop)
    (hrefl : ∀ x, R x x) (herr : ∀ x y, x.1 = some .Error → R x y)
    (ns : List Nat) (names : cutsets)
    (rh rh' : prog) (hr : ∀ st, R (evaluate (rh, st)) (evaluate (rh', st))) (l1 l2 : Nat)
    (dest : Option Nat) (args : List Nat)
    (h h' : Option (Nat × prog × Nat × Nat)) (hh : HR R h h') (s : state α C F)
    (loc : HOL.num_map (word_loc α))
    (hg : get_vars args { s with locals := loc } = get_vars args s)
    (hc : cut_envs names loc = cut_envs names s.locals) :
    R (evaluate (.Call (some (ns, names, rh, l1, l2)) dest args h, s))
      (evaluate (.Call (some (ns, names, rh', l1, l2)) dest args h', { s with locals := loc })) := by
  rw [ev_Call_some, ev_Call_some, hg]
  dsimp only
  rw [hc]
  cases get_vars args s with
  | none => exact herr _ _ rfl
  | some ws =>
    dsimp only
    split
    · exact herr _ _ rfl
    · split
      · exact herr _ _ rfl
      · rename_i args1 callee ss _
        split
        · exact herr _ _ rfl
        · split
          · exact herr _ _ rfl
          · rename_i envs _
            obtain ⟨e1, e2⟩ := callSt_handler args1 ss envs R h h' hh s loc
            split
            · simp only [flush_true, e2]
              exact hrefl _
            · rw [e1]
              exact callRet_cong R hrefl ns envs rh rh' hr l1 l2 h h' hh _

theorem call_none_cong (R : Option (result α) × state α C F → Option (result α) × state α C F → Prop)
    (hrefl : ∀ x, R x x) (herr : ∀ x y, x.1 = some .Error → R x y)
    (dest : Option Nat) (args : List Nat)
    (h h' : Option (Nat × prog × Nat × Nat)) (hh : h = none → h' = none) (s : state α C F)
    (loc : HOL.num_map (word_loc α))
    (hg : get_vars args { s with locals := loc } = get_vars args s) :
    R (evaluate (.Call none dest args h, s))
      (evaluate (.Call none dest args h', { s with locals := loc })) := by
  rw [ev_Call_none, ev_Call_none, hg]
  cases get_vars args s with
  | none => exact herr _ _ rfl
  | some ws =>
    dsimp only
    split
    · exact herr _ _ rfl
    · split
      · exact herr _ _ rfl
      · split
        · rename_i e
          rw [if_pos (hh e)]
          simp only [flush_true]
          exact hrefl _
        · exact herr _ _ rfl

/-- `Loop` with bodies that agree up to irrelevant locals -/
theorem loop_sel (temp : Nat) (p p' : prog)
    (hp : ∀ (st : state α C F) loc, LR temp st.locals loc →
      Lc temp (evaluate (p, st)) (evaluate (p', { st with locals := loc })))
    (names exits : HOL.num_set) (hn : every_name (fun x => x < temp) (names, HOL.LN))
    (he : every_name (fun x => x < temp) (exits, HOL.LN)) :
    ∀ (n : Nat) (s : state α C F) loc, s.clock = n → LR temp s.locals loc →
      Lc temp (evaluate (.Loop names p exits, s))
        (evaluate (.Loop names p' exits, { s with locals := loc })) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s loc hs h
  have hc : cut_env (names,HOL.LN) s.locals = cut_env (names,HOL.LN) loc := LR_cute h hn
  rw [ev_Loop, ev_Loop]
  dsimp only
  rw [← hc]
  cases cut_env (names,HOL.LN) s.locals with
  | none => exact Or.inl rfl
  | some env =>
    dsimp only
    have H := hp { s with locals := env } env (fun _ _ => rfl)
    have ck := evaluate_ck p { s with locals := env }
    dsimp only at H
    generalize evaluate (p, { s with locals := env }) = x at H ck ⊢
    have ck1 : x.2.clock ≤ s.clock := ck.1
    rcases H with H | ⟨loc', H, h1, h2⟩
    · left
      rw [H, if_neg (by simp [cont_loop]), if_neg (by simp)]
      rfl
    · rw [H]
      dsimp only
      by_cases c1 : cont_loop x.1
      · rw [if_pos c1, if_pos c1]
        by_cases c2 : x.2.clock = 0
        · rw [if_pos c2, if_pos c2]
          simp only [flush_true]
          exact Lc_refl _
        · rw [if_neg c2, if_neg c2]
          exact ih (x.2.clock - 1) (by omega) (dec_clock x.2) loc' rfl h1
      · rw [if_neg c1, if_neg c1]
        by_cases c3 : x.1 = some (.Break 0)
        · rw [if_pos c3, if_pos c3]
          simp only [cut_state, ← LR_cute h1 he]
          cases cut_env (exits,HOL.LN) x.2.locals with
          | none => exact Or.inl rfl
          | some e => exact Lc_refl _
        · rw [if_neg c3, if_neg c3]
          refine Or.inr ⟨loc', rfl, h1, fun hb => h2 ?_⟩
          intro hx
          apply hb
          cases hr : x.1 with
          | none => trivial
          | some r => rw [hr] at hx; cases r <;> first | trivial | exact hx.elim

/-- `Loop` with bodies that agree unless there is an error -/
theorem loop_eq (p p' : prog) (hp : ∀ st : state α C F, Te (evaluate (p, st)) (evaluate (p', st)))
    (names exits : HOL.num_set) :
    ∀ (n : Nat) (s : state α C F), s.clock = n →
      Te (evaluate (.Loop names p exits, s)) (evaluate (.Loop names p' exits, s)) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s hs
  rw [ev_Loop, ev_Loop]
  cases cut_env (names,HOL.LN) s.locals with
  | none => exact Or.inl rfl
  | some env =>
    dsimp only
    have H := hp { s with locals := env }
    have ck := evaluate_ck p { s with locals := env }
    generalize evaluate (p, { s with locals := env }) = x at H ck ⊢
    have ck1 : x.2.clock ≤ s.clock := ck.1
    rcases H with H | H
    · left
      rw [H, if_neg (by simp [cont_loop]), if_neg (by simp)]
      rfl
    · rw [H]
      by_cases c1 : cont_loop x.1
      · rw [if_pos c1, if_pos c1]
        by_cases c2 : x.2.clock = 0
        · rw [if_pos c2, if_pos c2]
          exact Or.inr rfl
        · rw [if_neg c2, if_neg c2]
          exact ih (x.2.clock - 1) (by omega) (dec_clock x.2) rfl
      · rw [if_neg c1, if_neg c1]
        exact Or.inr rfl

/-- the usual form of the conclusion -/
theorem Lc_out {temp : Nat} {x y : Option (result α) × state α C F} (h : Lc temp x y)
    {res : Option (result α)} {rst : state α C F} (hx : x = (res, rst)) (hr : res ≠ some .Error) :
    ∃ loc', y = (res, { rst with locals := loc' }) ∧
      (match res with
        | none => wordProps.locals_rel temp rst.locals loc'
        | some (.Break _) => wordProps.locals_rel temp rst.locals loc'
        | some (.Continue _) => wordProps.locals_rel temp rst.locals loc'
        | some _ => rst.locals = loc') := by
  subst hx
  rcases h with h | ⟨loc', h, h1, h2⟩
  · exact (hr h).elim
  · refine ⟨loc', h, ?_⟩
    cases res with
    | none => exact h1
    | some r => cases r <;> first | exact h1 | exact h2 id

theorem Lc_in {temp : Nat} {x y : Option (result α) × state α C F}
    (h : x.1 ≠ some .Error → ∃ loc', y = (x.1, { x.2 with locals := loc' }) ∧
      (match x.1 with
        | none => wordProps.locals_rel temp x.2.locals loc'
        | some (.Break _) => wordProps.locals_rel temp x.2.locals loc'
        | some (.Continue _) => wordProps.locals_rel temp x.2.locals loc'
        | some _ => x.2.locals = loc')) : Lc temp x y := by
  by_cases hr : x.1 = some .Error
  · exact Or.inl hr
  · obtain ⟨loc', h1, h2⟩ := h hr
    right
    refine ⟨loc', h1, ?_⟩
    obtain ⟨r, t⟩ := x
    cases r with
    | none => exact ⟨h2, fun hb => (hb trivial).elim⟩
    | some r =>
      cases r <;> first
        | exact ⟨h2, fun hb => (hb trivial).elim⟩
        | exact ⟨fun _ _ => by rw [← h2], fun _ => h2⟩

theorem Te_seq (p p' q q' : prog) (hp : ∀ st : state α C F, Te (evaluate (p, st)) (evaluate (p', st)))
    (hq : ∀ st : state α C F, Te (evaluate (q, st)) (evaluate (q', st))) (s : state α C F) :
    Te (evaluate (.Seq p q, s)) (evaluate (.Seq p' q', s)) := by
  rw [ev_Seq, ev_Seq]
  rcases hp s with H | H
  · left; rw [H, if_neg (by simp)]; exact H
  · rw [H]
    split
    · exact hq _
    · exact Or.inr rfl

theorem Te_mt (p p' : prog) (hp : ∀ st : state α C F, Te (evaluate (p, st)) (evaluate (p', st)))
    (s : state α C F) : Te (evaluate (.MustTerminate p, s)) (evaluate (.MustTerminate p', s)) := by
  rw [ev_MT, ev_MT]
  split
  · exact Or.inl rfl
  · rcases hp { s with clock := MustTerminate_limit α, termdep := s.termdep - 1 } with H | H
    · left; rw [H, if_neg (by simp)]
    · rw [H]; exact Or.inr rfl

theorem Lc_seq {temp : Nat} (p p' q q' : prog)
    (hp : ∀ (st : state α C F) loc, LR temp st.locals loc →
      Lc temp (evaluate (p, st)) (evaluate (p', { st with locals := loc })))
    (hq : ∀ (st : state α C F) loc, LR temp st.locals loc →
      Lc temp (evaluate (q, st)) (evaluate (q', { st with locals := loc })))
    (s : state α C F) (loc : HOL.num_map (word_loc α)) (h : LR temp s.locals loc) :
    Lc temp (evaluate (.Seq p q, s)) (evaluate (.Seq p' q', { s with locals := loc })) := by
  rw [ev_Seq, ev_Seq]
  have H := hp s loc h
  generalize evaluate (p,s) = x at H ⊢
  rcases H with H | ⟨loc', H, h1, h2⟩
  · left; rw [H, if_neg (by simp)]; exact H
  · rw [H]
    by_cases ht : x.1 = none
    · rw [if_pos ht, if_pos ht]
      exact hq x.2 loc' h1
    · rw [if_neg ht, if_neg ht]
      exact Or.inr ⟨loc', rfl, h1, h2⟩

theorem Lc_mt {temp : Nat} (p p' : prog)
    (hp : ∀ (st : state α C F) loc, LR temp st.locals loc →
      Lc temp (evaluate (p, st)) (evaluate (p', { st with locals := loc })))
    (s : state α C F) (loc : HOL.num_map (word_loc α)) (h : LR temp s.locals loc) :
    Lc temp (evaluate (.MustTerminate p, s)) (evaluate (.MustTerminate p', { s with locals := loc })) := by
  rw [ev_MT, ev_MT]
  by_cases h0 : s.termdep = 0
  · rw [if_pos h0]; exact Or.inl rfl
  rw [if_neg h0, if_neg h0]
  have H := hp { s with clock := MustTerminate_limit α, termdep := s.termdep - 1 } loc h
  dsimp only at H ⊢
  generalize evaluate (p,{ s with clock := MustTerminate_limit α, termdep := s.termdep - 1 }) = x at H ⊢
  rcases H with H | ⟨loc', H, h1, h2⟩
  · left; rw [H, if_neg (by simp)]
  · rw [H]
    by_cases ht : x.1 = some .TimeOut
    · left; rw [if_pos ht]
    · rw [if_neg ht, if_neg ht]
      exact Or.inr ⟨loc', rfl, h1, h2⟩

end Aux.M13PartI
