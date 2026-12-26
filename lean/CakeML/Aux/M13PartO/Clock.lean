import CakeML.Aux.M13PartO.Props

/-! Running with extra clock: the same result unless it was `TimeOut`, and never a shorter trace. -/

open Classical
noncomputable section
namespace Aux.M13PartO
open stackSem

def up {α C F : Type} (extra : Nat) (s : state α C F) : state α C F := {s with clock := s.clock + extra}

/-- `z'` is a possible outcome of the run `z` with `extra` more clock. -/
def Sh {α C F : Type} (extra : Nat) (z z' : Option (result α) × state α C F) : Prop :=
  (z.1 ≠ some .TimeOut ∧ z' = (z.1, up extra z.2)) ∨
  (z.1 = some .TimeOut ∧ z.2.ffi.io_events <+: z'.2.ffi.io_events)

theorem dec_up {α C F : Type} {extra : Nat} {s : state α C F} (h : s.clock ≠ 0) :
    dec_clock (up extra s) = up extra (dec_clock s) := by
  unfold dec_clock up
  dsimp only
  congr 1
  omega

theorem up_ne {α C F : Type} {extra : Nat} {s : state α C F} (h : s.clock ≠ 0) : (up extra s).clock ≠ 0 := by
  show s.clock + extra ≠ 0
  omega

theorem bad_snd {α C F : Type} (z : Option (result α) × state α C F) :
    (if bad_fun_return z.1 then (some .Error, z.2) else z).2 = z.2 := by split <;> rfl

theorem sh_bad {α C F : Type} {extra : Nat} {z z' : Option (result α) × state α C F} (h : Sh extra z z') :
    Sh extra (if bad_fun_return z.1 then (some .Error, z.2) else z)
      (if bad_fun_return z'.1 then (some .Error, z'.2) else z') := by
  rcases h with ⟨hn, rfl⟩ | ⟨ht, hio⟩
  · dsimp only
    by_cases hb : bad_fun_return z.1
    · simp only [if_pos hb]; exact Or.inl ⟨by simp, rfl⟩
    · simp only [if_neg hb]; exact Or.inl ⟨hn, rfl⟩
  · have hb : ¬ bad_fun_return z.1 := by rw [ht]; simp [bad_fun_return]
    rw [if_neg hb]
    exact Or.inr ⟨ht, by rw [bad_snd]; exact hio⟩

/-- A call without a return handler. -/
theorem sh_sub {α C F : Type} {extra : Nat} (q : stackLang.prog) (s : state α C F)
    (ih : s.clock ≠ 0 → Sh extra (evaluate (q,dec_clock s)) (evaluate (q,up extra (dec_clock s)))) :
    Sh extra
      (if s.clock = 0 then (some .TimeOut, empty_env s) else
        if bad_fun_return (evaluate (q,dec_clock s)).1 then (some .Error,(evaluate (q,dec_clock s)).2)
        else evaluate (q,dec_clock s))
      (if (up extra s).clock = 0 then (some .TimeOut, empty_env (up extra s)) else
        if bad_fun_return (evaluate (q,dec_clock (up extra s))).1 then
          (some .Error,(evaluate (q,dec_clock (up extra s))).2)
        else evaluate (q,dec_clock (up extra s))) := by
  by_cases h0 : s.clock = 0
  · rw [if_pos h0]
    refine Or.inr ⟨rfl, ?_⟩
    split
    · exact List.prefix_refl _
    · rw [bad_snd]; exact (ev_fr q (dec_clock (up extra s))).io
  · rw [if_neg h0, if_neg (up_ne h0), dec_up h0]
    exact sh_bad (ih h0)

theorem exit_to {α : Type} {r : Option (result α)} (h : exit_loop r = some .TimeOut) : r = some .TimeOut := by
  rcases r with _ | r
  · cases h
  · cases r <;> simp only [exit_loop] at h <;> first | rfl | (cases h; done) | (split at h <;> cases h)

/-- What follows a returning call can only extend the trace. -/
theorem call_io {α C F : Type} (rh : stackLang.prog) (l1 l2 : Nat)
    (handler : Option (stackLang.prog × Nat × Nat)) (z' : Option (result α) × state α C F) :
    z'.2.ffi.io_events <+:
      (match z'.1 with
        | some (.Result x) =>
          if x ≠ wordSem.word_loc.Loc l1 l2 then (some result.Error,z'.2) else evaluate (rh,z'.2)
        | some (.Exception x) => match handler with
          | none => (some (result.Exception x),z'.2)
          | some (h,hl1,hl2) =>
            if x ≠ wordSem.word_loc.Loc hl1 hl2 then (some result.Error,z'.2) else evaluate (h,z'.2)
        | none | some (.Break _) | some (.Continue _) => (some result.Error,z'.2)
        | r => (r,z'.2)).2.ffi.io_events := by
  split
  · split
    · exact List.prefix_refl _
    · exact (ev_fr rh z'.2).io
  · split
    · exact List.prefix_refl _
    · split
      · exact List.prefix_refl _
      · exact (ev_fr _ z'.2).io
  all_goals exact List.prefix_refl _

theorem ev_sh {α C F : Type} (p : stackLang.prog) (s : state α C F) :
    ∀ extra, Sh extra (evaluate (p,s)) (evaluate (p,up extra s)) := by
  induction p, s using wfind with
  | _ p s ih =>
  intro extra
  have dlt : s.clock ≠ 0 → (dec_clock s).clock < s.clock := fun h => by
    show s.clock - 1 < s.clock; omega
  refine (Classical.em (isLeaf p = true)).elim (fun hp => ?_) (fun hp => ?_)
  · have h1 := leaf_res p hp s
    refine Or.inl ⟨h1.1, ?_⟩
    show evaluate (p,{s with clock := s.clock + extra}) = _
    rw [leaf_set p hp, ← h1.2]
    rfl
  have gv : ∀ r, get_var r (up extra s) = get_var r s := fun _ => rfl
  cases p <;> first | (exact absurd rfl hp) | skip
  case Tick =>
    rw [evaluate_def .Tick s, evaluate_def .Tick (up extra s)]
    dsimp only
    by_cases h0 : s.clock = 0
    · rw [if_pos h0]
      refine Or.inr ⟨rfl, ?_⟩
      split <;> exact List.prefix_refl _
    · rw [if_neg h0, if_neg (up_ne h0), dec_up h0]
      exact Or.inl ⟨by simp, rfl⟩
  case ShMemOp op r ad =>
    obtain ⟨a, off⟩ := ad
    rw [evaluate_def (.ShMemOp op r (.Addr a off)) s]
    dsimp only
    by_cases h0 : s.clock = 0
    · cases hw : word_exp s (.Op .Add [.Var a,.Const off]) with
      | none =>
        rw [evaluate_def (.ShMemOp op r (.Addr a off)) (up extra s)]
        dsimp only
        rw [show word_exp (up extra s) (.Op .Add [.Var a,.Const off]) = none from
          (word_exp_set s _ _).trans hw]
        exact Or.inl ⟨by simp, rfl⟩
      | some w =>
        simp only [if_pos h0]
        exact Or.inr ⟨rfl, (ev_fr (.ShMemOp op r (.Addr a off)) (up extra s)).io⟩
    · rw [evaluate_def (.ShMemOp op r (.Addr a off)) (up extra s)]
      dsimp only
      rw [show word_exp (up extra s) (.Op .Add [.Var a,.Const off]) =
        word_exp s (.Op .Add [.Var a,.Const off]) from word_exp_set s _ _]
      cases word_exp s (.Op .Add [.Var a,.Const off]) with
      | none => exact Or.inl ⟨by simp, rfl⟩
      | some w =>
        simp only [if_neg h0, if_neg (up_ne h0), dec_up h0]
        have h1 := sh_mem_op_res op r w (dec_clock s)
        refine Or.inl ⟨h1.1, ?_⟩
        show sh_mem_op op r w ({(dec_clock s) with clock := (dec_clock s).clock + extra}) = _
        rw [sh_mem_op_set, ← h1.2]
        rfl
  case Seq c1 c2 =>
    have h1 := ih c1 s (Or.inr ⟨Nat.le_refl _, by simp; omega⟩) extra
    have f1 := (ev_fr c1 s).clock
    rw [evaluate_def (.Seq c1 c2) s, evaluate_def (.Seq c1 c2) (up extra s)]
    dsimp only
    generalize evaluate (c1,s) = z at h1 f1 ⊢
    generalize evaluate (c1,up extra s) = z' at h1 ⊢
    rcases h1 with ⟨hn, rfl⟩ | ⟨ht, hio⟩
    · dsimp only
      by_cases h0 : z.1 = none
      · simp only [if_pos h0]
        exact ih c2 z.2 (Or.inr ⟨f1, by simp; omega⟩) extra
      · simp only [if_neg h0]
        exact Or.inl ⟨hn, rfl⟩
    · have h0 : z.1 ≠ none := by rw [ht]; simp
      rw [if_neg h0]
      refine Or.inr ⟨ht, ?_⟩
      split
      · exact hio.trans (ev_fr c2 _).io
      · exact hio
  case If c r ri p1 p2 =>
    rw [evaluate_def (.If c r ri p1 p2) s, evaluate_def (.If c r ri p1 p2) (up extra s)]
    dsimp only
    have e2 : get_var_imm ri (up extra s) = get_var_imm ri s := by cases ri <;> rfl
    rw [gv, e2]
    cases get_var r s with
    | none => exact Or.inl ⟨by simp, rfl⟩
    | some x =>
      cases get_var_imm ri s with
      | none => exact Or.inl ⟨by simp, rfl⟩
      | some y =>
        dsimp only
        cases wordSem.word_cmp c x y with
        | none => exact Or.inl ⟨by simp, rfl⟩
        | some h =>
          dsimp only
          split
          · exact ih p1 s (Or.inr ⟨Nat.le_refl _, by simp; omega⟩) extra
          · exact ih p2 s (Or.inr ⟨Nat.le_refl _, by simp; omega⟩) extra
  case Loop body =>
    have h1 := ih body s (Or.inr ⟨Nat.le_refl _, by simp⟩) extra
    have f1 := (ev_fr body s).clock
    rw [evaluate_def (.Loop body) s, evaluate_def (.Loop body) (up extra s)]
    dsimp only
    generalize evaluate (body,s) = z at h1 f1 ⊢
    generalize evaluate (body,up extra s) = z' at h1 ⊢
    rcases h1 with ⟨hn, rfl⟩ | ⟨ht, hio⟩
    · dsimp only
      by_cases hc : cont_loop z.1
      · simp only [if_pos hc]
        by_cases h0 : z.2.clock = 0
        · rw [if_pos h0]
          refine Or.inr ⟨rfl, ?_⟩
          split
          · exact List.prefix_refl _
          · exact (ev_fr (.Loop body) (dec_clock (up extra z.2))).io
        · rw [if_neg h0, if_neg (up_ne h0), dec_up h0]
          refine ih (.Loop body) (dec_clock z.2) (Or.inl ?_) extra
          show z.2.clock - 1 < s.clock
          omega
      · simp only [if_neg hc]
        exact Or.inl ⟨fun h => hn (exit_to h), rfl⟩
    · have hc : ¬ cont_loop z.1 := by rw [ht]; simp [cont_loop]
      rw [if_neg hc]
      refine Or.inr ⟨by dsimp only; rw [ht]; rfl, ?_⟩
      split
      · split
        · exact hio
        · exact hio.trans (ev_fr (.Loop body) (dec_clock z'.2)).io
      · exact hio
  case JumpLower r1 r2 dest =>
    rw [evaluate_def (.JumpLower r1 r2 dest) s, evaluate_def (.JumpLower r1 r2 dest) (up extra s)]
    dsimp only
    rw [gv, gv]
    have e : find_code (.inl dest) (up extra s).regs (up extra s).code =
      find_code (.inl dest) s.regs s.code := rfl
    rw [e]
    generalize get_var r1 s = a
    generalize get_var r2 s = b
    rcases a with _ | (a | ⟨_, _⟩) <;> rcases b with _ | (b | ⟨_, _⟩) <;>
      try exact Or.inl ⟨by simp, rfl⟩
    dsimp only
    split
    · cases find_code (.inl dest) s.regs s.code with
      | none => exact Or.inl ⟨by simp, rfl⟩
      | some q => exact sh_sub q s (fun h0 => ih q (dec_clock s) (Or.inl (dlt h0)) extra)
    · exact Or.inl ⟨by simp, rfl⟩
  case RawCall dest =>
    rw [evaluate_def (.RawCall dest) s, evaluate_def (.RawCall dest) (up extra s)]
    dsimp only
    rw [show (up extra s).code = s.code from rfl]
    cases sptree.lookup dest s.code with
    | none => exact Or.inl ⟨by simp, rfl⟩
    | some q =>
      obtain ⟨q, md⟩ := q
      dsimp only
      cases dest_Seq q with
      | none => exact Or.inl ⟨by simp, rfl⟩
      | some b =>
        obtain ⟨_, b⟩ := b
        exact sh_sub b s (fun h0 => ih b (dec_clock s) (Or.inl (dlt h0)) extra)
  case Call ret dest handler =>
    rw [evaluate_def (.Call ret dest handler) s, evaluate_def (.Call ret dest handler) (up extra s)]
    rcases ret with _ | ⟨rh, lr, l1, l2⟩
    · dsimp only
      rw [show find_code dest (up extra s).regs (up extra s).code = find_code dest s.regs s.code from rfl]
      cases find_code dest s.regs s.code with
      | none => exact Or.inl ⟨by simp, rfl⟩
      | some q =>
        dsimp only
        by_cases hh : handler.isSome = true
        · simp only [if_pos hh]; exact Or.inl ⟨by simp, rfl⟩
        · simp only [if_neg hh]
          exact sh_sub q s (fun h0 => ih q (dec_clock s) (Or.inl (dlt h0)) extra)
    · dsimp only
      rw [show find_code dest (HOL.fdomsub (up extra s).regs lr) (up extra s).code =
        find_code dest (HOL.fdomsub s.regs lr) s.code from rfl]
      cases find_code dest (HOL.fdomsub s.regs lr) s.code with
      | none => exact Or.inl ⟨by simp, rfl⟩
      | some q =>
        dsimp only
        have big := fun z' : Option (result α) × state α C F => call_io rh l1 l2 handler z'
        by_cases h0 : s.clock = 0
        · rw [if_pos h0]
          refine Or.inr ⟨rfl, ?_⟩
          split
          · exact List.prefix_refl _
          · exact List.IsPrefix.trans (ev_fr q ({(set_var lr (.Loc l1 l2) (up extra s)) with
              clock := (up extra s).clock - 1})).io (big _)
        · rw [if_neg h0, if_neg (up_ne h0)]
          have es : ({(set_var lr (.Loc l1 l2) (up extra s)) with clock := (up extra s).clock - 1} : state α C F) =
              up extra ({(set_var lr (.Loc l1 l2) s) with clock := s.clock - 1}) := by
            unfold up set_var
            dsimp only
            congr 1
            omega
          rw [es]
          have h1 := ih q ({(set_var lr (.Loc l1 l2) s) with clock := s.clock - 1}) (Or.inl (dlt h0)) extra
          have f1 := Nat.lt_of_le_of_lt
            (ev_fr q ({(set_var lr (.Loc l1 l2) s) with clock := s.clock - 1})).clock (dlt h0)
          generalize evaluate (q,{(set_var lr (.Loc l1 l2) s) with clock := s.clock - 1}) = z at h1 f1 ⊢
          generalize evaluate (q,up extra ({(set_var lr (.Loc l1 l2) s) with clock := s.clock - 1})) = z' at h1 ⊢
          rcases h1 with ⟨hn, rfl⟩ | ⟨ht, hio⟩
          · obtain ⟨r, t⟩ := z
            rcases r with _ | (x | x | n | n | x | _ | f | _)
            · exact Or.inl ⟨by simp, rfl⟩
            · dsimp only
              by_cases hx : x ≠ .Loc l1 l2
              · simp only [if_pos hx]; exact Or.inl ⟨by simp, rfl⟩
              · simp only [if_neg hx]; exact ih rh t (Or.inl f1) extra
            · dsimp only
              rcases handler with _ | ⟨h, hl1, hl2⟩
              · exact Or.inl ⟨by simp, rfl⟩
              · dsimp only
                by_cases hx : x ≠ .Loc hl1 hl2
                · simp only [if_pos hx]; exact Or.inl ⟨by simp, rfl⟩
                · simp only [if_neg hx]; exact ih h t (Or.inl f1) extra
            · exact Or.inl ⟨by simp, rfl⟩
            · exact Or.inl ⟨by simp, rfl⟩
            · exact Or.inl ⟨by simp, rfl⟩
            · exact absurd rfl hn
            · exact Or.inl ⟨by simp, rfl⟩
            · exact Or.inl ⟨by simp, rfl⟩
          · obtain ⟨r, t⟩ := z
            dsimp only at ht
            subst ht
            exact Or.inr ⟨rfl, hio.trans (big z')⟩

theorem add_clock {α C F : Type} (p : stackLang.prog) (s s' : state α C F) (r : Option (result α)) (extra : Nat)
    (h : evaluate (p,s) = (r,s')) (hr : r ≠ some .TimeOut) :
    evaluate (p,{s with clock := s.clock + extra}) = (r,{s' with clock := s'.clock + extra}) := by
  have := ev_sh p s extra
  rw [h] at this
  rcases this with ⟨_, e⟩ | ⟨ht, _⟩
  · exact e
  · exact absurd ht hr

theorem add_io {α C F : Type} (p : stackLang.prog) (s : state α C F) (extra : Nat) :
    (evaluate (p,s)).2.ffi.io_events <+: (evaluate (p,{s with clock := s.clock + extra})).2.ffi.io_events := by
  rcases ev_sh p s extra with ⟨_, e⟩ | ⟨_, hio⟩
  · have e' : evaluate (p,{s with clock := s.clock + extra}) = _ := e
    rw [e']
    exact List.prefix_refl _
  · exact hio

end Aux.M13PartO
