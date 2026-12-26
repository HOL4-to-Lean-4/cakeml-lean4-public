import CakeML.Compiler.Backend.Semantics.BviSem

open Classical
noncomputable section
namespace Aux.M11PartD
open HOL bviSem
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxHeartbeats 1000000

def bump {κ φ : Type} (k : Nat) (s : state κ φ) : state κ φ := {s with clock := s.clock + k}

/-- More clock only extends the behaviour, for a preorder `L` on states that ignores the clock. -/
theorem evalBumpMono {κ φ : Type} (k : Nat) (L : state κ φ → state κ φ → Prop)
    (re : ∀ s, L s s)
    (tr : ∀ s t u, L s t → L t u → L s u)
    (ck : ∀ s n, L s {s with clock := n})
    (ck' : ∀ s n, L {s with clock := n} s)
    (app : ∀ op vs s x t, do_app op vs s = Rval (x,t) → L s t)
    (mono : ∀ xs env (s : state κ φ), L s (evaluate (xs,env,s)).2)
    (sim : ∀ xs env (s : state κ φ) r s', evaluate (xs,env,s) = (r,s') →
      r ≠ Rerr (Rabort Rtimeout_error) → evaluate (xs,env,bump k s) = (r,bump k s')) :
    ∀ xs env (s : state κ φ) r s', evaluate (xs,env,s) = (r,s') →
      L s' (evaluate (xs,env,bump k s)).2 := by
  obtain ⟨eNil,eCons,eVar,eIf,eLet,eRaise,eReturn,eOp,eTick,eForce,eCall,eLetCall⟩ :=
    @evaluate_def κ φ
  -- a finished run is simulated exactly
  have done : ∀ xs env (s : state κ φ) r s', evaluate (xs,env,s) = (r,s') →
      r ≠ Rerr (Rabort Rtimeout_error) → L s' (evaluate (xs,env,bump k s)).2 := by
    intro xs env s r s' h hr
    rw [sim _ _ _ _ _ h hr]
    exact ck _ _
  have mono' : ∀ xs env (s : state κ φ) r t, evaluate (xs,env,s) = (r,t) → L s t := by
    intro xs env s r t h
    have := mono xs env s
    rw [h] at this
    exact this
  have decb : ∀ (s : state κ φ) n, n ≤ s.clock →
      dec_clock n (bump k s) = bump k (dec_clock n s) := by
    intro s n h
    simp only [dec_clock,bump]
    congr 1
    omega
  refine evaluate_ind (κ := κ) (φ := φ) (fun p => ∀ r s', evaluate p = (r,s') →
    L s' (evaluate (p.1,p.2.1,bump k p.2.2)).2)
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro env s r s' he
    rw [eNil] at he
    cases he
    dsimp only
    rw [eNil]
    exact ck _ _
  · rintro x y xs env s ⟨ih2,ih1⟩ r s' he
    by_cases hr : r = Rerr (Rabort Rtimeout_error)
    · subst hr
      rw [eCons] at he
      dsimp only
      rw [eCons]
      rcases h1 : evaluate ([x],env,s) with ⟨r1,s1⟩
      rw [h1] at he
      rcases r1 with v1 | e
      · rw [sim _ _ _ _ _ h1 nofun]
        dsimp only at he ⊢
        rcases h2 : evaluate (y::xs,env,s1) with ⟨r2,s2⟩
        rw [h2] at he
        have q := ih2 _ _ _ ⟨h1,rfl⟩ _ _ h2
        dsimp only at q
        rcases r2 with v2 | e <;> cases he
        rcases h3 : evaluate (y::xs,env,bump k s1) with ⟨r3,s3⟩
        rw [h3] at q
        rcases r3 with _ | _ <;> exact q
      · cases he
        have q := ih1 _ _ h1
        dsimp only at q
        rcases h3 : evaluate ([x],env,bump k s) with ⟨r3,s3⟩
        rw [h3] at q
        rcases r3 with _ | _
        · dsimp only
          rcases h4 : evaluate (y::xs,env,s3) with ⟨r4,s4⟩
          have q4 := mono' _ _ _ _ _ h4
          rcases r4 with _ | _ <;> exact tr _ _ _ q q4
        · exact q
    · exact done _ _ _ _ _ he hr
  · intro n env s r s' he
    by_cases hr : r = Rerr (Rabort Rtimeout_error)
    · subst hr
      rw [eVar] at he
      split at he <;> cases he
    · exact done _ _ _ _ _ he hr
  · rintro x1 x2 x3 env s ⟨ih3,ih2,ih1⟩ r s' he
    by_cases hr : r = Rerr (Rabort Rtimeout_error)
    · subst hr
      rw [eIf] at he
      dsimp only
      rw [eIf]
      rcases h1 : evaluate ([x1],env,s) with ⟨r1,s1⟩
      rw [h1] at he
      rcases r1 with vs | e
      · rw [sim _ _ _ _ _ h1 nofun]
        dsimp only at he ⊢
        split at he
        · rename_i hb
          rw [if_pos hb]
          exact ih2 _ _ _ ⟨h1,rfl,hb⟩ _ _ he
        · rename_i hb
          rw [if_neg hb]
          split at he
          · rename_i hb2
            rw [if_pos hb2]
            exact ih3 _ _ _ ⟨h1,rfl,hb,hb2⟩ _ _ he
          · cases he
      · cases he
        have q := ih1 _ _ h1
        dsimp only at q
        rcases h3 : evaluate ([x1],env,bump k s) with ⟨r3,s3⟩
        rw [h3] at q
        rcases r3 with _ | _
        · dsimp only
          split
          · exact tr _ _ _ q (mono _ _ _)
          · split
            · exact tr _ _ _ q (mono _ _ _)
            · exact q
        · exact q
    · exact done _ _ _ _ _ he hr
  · rintro xs x2 env s ⟨ih2,ih1⟩ r s' he
    by_cases hr : r = Rerr (Rabort Rtimeout_error)
    · subst hr
      rw [eLet] at he
      dsimp only
      rw [eLet]
      rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
      rw [h1] at he
      rcases r1 with vs | e
      · rw [sim _ _ _ _ _ h1 nofun]
        exact ih2 _ _ _ ⟨h1,rfl⟩ _ _ he
      · cases he
        have q := ih1 _ _ h1
        dsimp only at q
        rcases h3 : evaluate (xs,env,bump k s) with ⟨r3,s3⟩
        rw [h3] at q
        rcases r3 with _ | _
        · exact tr _ _ _ q (mono _ _ _)
        · exact q
    · exact done _ _ _ _ _ he hr
  · intro x1 env s ih1 r s' he
    by_cases hr : r = Rerr (Rabort Rtimeout_error)
    · subst hr
      rw [eRaise] at he
      dsimp only
      rw [eRaise]
      rcases h1 : evaluate ([x1],env,s) with ⟨r1,s1⟩
      rw [h1] at he
      rcases r1 with vs | e <;> cases he
      have q := ih1 _ _ h1
      dsimp only at q
      rcases h3 : evaluate ([x1],env,bump k s) with ⟨r3,s3⟩
      rw [h3] at q
      rcases r3 with _ | _ <;> exact q
    · exact done _ _ _ _ _ he hr
  · intro xs env s ih1 r s' he
    by_cases hr : r = Rerr (Rabort Rtimeout_error)
    · subst hr
      rw [eReturn] at he
      dsimp only
      rw [eReturn]
      rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
      rw [h1] at he
      rcases r1 with vs | e <;> cases he
      have q := ih1 _ _ h1
      dsimp only at q
      rcases h3 : evaluate (xs,env,bump k s) with ⟨r3,s3⟩
      rw [h3] at q
      rcases r3 with _ | _ <;> exact q
    · exact done _ _ _ _ _ he hr
  · intro op xs env s ih1 r s' he
    by_cases hr : r = Rerr (Rabort Rtimeout_error)
    · subst hr
      have he0 := he
      rw [eOp] at he
      dsimp only
      rw [eOp]
      rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
      rw [h1] at he
      rcases r1 with vs | e
      · rw [sim _ _ _ _ _ h1 nofun]
        dsimp only at he ⊢
        have hs : s' = s1 := by
          rcases h2 : do_app op (REVERSE vs) s1 with ⟨v,s2⟩ | e <;> rw [h2] at he <;> cases he
          rfl
        subst hs
        rcases h2 : do_app op (REVERSE vs) (bump k s') with ⟨v,s2⟩ | e
        · exact tr _ _ _ (ck _ _) (app _ _ _ _ _ h2)
        · exact ck _ _
      · cases he
        have q := ih1 _ _ h1
        dsimp only at q
        rcases h3 : evaluate (xs,env,bump k s) with ⟨r3,s3⟩
        rw [h3] at q
        rcases r3 with vs | _
        · dsimp only
          rcases h2 : do_app op (REVERSE vs) s3 with ⟨v,s2⟩ | e
          · exact tr _ _ _ q (app _ _ _ _ _ h2)
          · exact q
        · exact q
    · exact done _ _ _ _ _ he hr
  · intro x env s ih r s' he
    dsimp only
    rw [eTick] at he
    split at he
    · cases he
      exact tr _ _ _ (tr _ _ _ (ck' _ _) (ck s _)) (mono _ _ _)
    · rename_i h0
      have hb : ¬ (bump k s).clock = 0 := by simp only [bump]; omega
      rw [eTick,if_neg hb,decb _ _ (by omega)]
      exact ih h0 _ _ he
  · intro loc n env s ih r s' he
    by_cases hr : r = Rerr (Rabort Rtimeout_error)
    · subst hr
      have m0 : L s (evaluate ([.Force loc n],env,bump k s)).2 := tr _ _ _ (ck s _) (mono _ _ _)
      dsimp only
      rw [eForce] at he
      by_cases hn : n < LENGTH env
      · rw [if_neg (not_not_intro hn)] at he
        dsimp only at he
        rcases hd : dest_thunk (EL n env) s.refs with _ | _ | ⟨m,f⟩
        · rw [hd] at he
          cases he
        · rw [hd] at he
          cases he
        · rw [hd] at he
          cases m
          · cases he
          · dsimp only at he
            rcases hf : bvlSem.find_code (some loc) [EL n env,f] s.code with _ | ⟨args,e⟩
            · rw [hf] at he
              cases he
            · rw [hf] at he
              dsimp only at he
              split at he
              · cases he
                exact tr _ _ _ (ck' s 0) m0
              · rename_i h0
                have ih' := ih _ _ _ _ _ _ ⟨hn,rfl,hd,rfl,hf,rfl,h0⟩
                have hb : ¬ (bump k s).clock = 0 := by simp only [bump]; omega
                have hd' : dest_thunk (EL n env) (bump k s).refs = .IsThunk .NotEvaluated f := hd
                have hf' : bvlSem.find_code (some loc) [EL n env,f] (bump k s).code =
                  some (args,e) := hf
                rw [eForce,if_neg (not_not_intro hn)]
                dsimp only
                rw [hd']
                dsimp only
                rw [hf']
                dsimp only
                rw [if_neg hb,decb _ _ (by omega)]
                rcases h1 : evaluate ([e],args,dec_clock 1 s) with ⟨r1,s1⟩
                rw [h1] at he
                have q := ih' _ _ h1
                dsimp only at q
                rcases r1 with v | (v | v) | a <;> cases he
                rcases h3 : evaluate ([e],args,bump k (dec_clock 1 s)) with ⟨r3,s3⟩
                rw [h3] at q
                rcases r3 with v | (v | v) | a <;> exact q
      · rw [if_pos hn] at he
        cases he
    · exact done _ _ _ _ _ he hr
  · rintro ticks dest xs handler env s ⟨ih3,ih2,ih1⟩ r s' he
    by_cases hr : r = Rerr (Rabort Rtimeout_error)
    · subst hr
      dsimp only
      rw [eCall] at he
      rw [eCall]
      by_cases hb : dest = none ∧ handler.isSome
      · rw [if_pos hb] at he
        cases he
      rw [if_neg hb] at he ⊢
      -- whatever happens after the arguments extends the state
      have rest : ∀ (vs : List bvlSem.v) (u : state κ φ),
          L u (match bvlSem.find_code dest vs u.code with
            | none => (Rerr (Rabort Rtype_error),u)
            | some (args,exp) =>
              if u.clock < ticks + 1 then
                ((Rerr (Rabort Rtimeout_error) : bvi_result),{u with clock := 0}) else
              match evaluate ([exp],args,dec_clock (ticks+1) u) with
              | (.Rerr (.Rraise (.Exn v)),s') =>
                match (generalizing := false) handler with
                | none => (Rerr (Rraise (.Exn v)),s')
                | some h =>
                  match evaluate ([h],v::env,s') with
                  | (.Rerr (.Rraise (.Ret _)),s2) => (Rerr (Rabort Rtype_error),s2)
                  | res => res
              | (.Rerr (.Rraise (.Ret _)),s') => (Rerr (Rabort Rtype_error),s')
              | res => res).2 := by
        intro vs u
        rcases hf : bvlSem.find_code dest vs u.code with _ | ⟨args,e⟩
        · exact re _
        · dsimp only
          split
          · exact ck _ _
          · rcases h2 : evaluate ([e],args,dec_clock (ticks+1) u) with ⟨r2,s2⟩
            have q2 := tr _ _ _ (ck u _) (mono' _ _ _ _ _ h2)
            rcases r2 with v | (v | v) | a
            · exact q2
            · rcases handler with _ | h
              · exact q2
              · dsimp only
                rcases h3 : evaluate ([h],v::env,s2) with ⟨r3,s3⟩
                have q3 := tr _ _ _ q2 (mono' _ _ _ _ _ h3)
                rcases r3 with w | (w | w) | a <;> exact q3
            · exact q2
            · exact q2
      rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
      rw [h1] at he
      rcases r1 with vs | e
      · rw [sim _ _ _ _ _ h1 nofun]
        have hrest := rest vs (bump k s1)
        dsimp only at he hrest ⊢
        rcases hf : bvlSem.find_code dest vs s1.code with _ | ⟨args,e⟩
        · rw [hf] at he
          cases he
        · rw [hf] at he
          dsimp only at he
          split at he
          · cases he
            exact tr _ _ _ (ck' _ _) (tr _ _ _ (ck s1 _) hrest)
          · rename_i h0
            clear hrest
            have hf' : bvlSem.find_code dest vs (bump k s1).code = some (args,e) := hf
            have hb' : ¬ (bump k s1).clock < ticks + 1 := by simp only [bump]; omega
            rw [hf']
            dsimp only
            rw [if_neg hb',decb _ _ (by omega)]
            have ih' := ih2 _ _ _ _ _ _ ⟨hb,h1,rfl,hf,rfl,h0⟩
            rcases h2 : evaluate ([e],args,dec_clock (ticks+1) s1) with ⟨r2,s2⟩
            rw [h2] at he
            have q := ih' _ _ h2
            dsimp only at q
            rcases r2 with v | (v | v) | a
            · cases he
            · rw [sim _ _ _ _ _ h2 nofun]
              rcases handler with _ | h
              · cases he
              · dsimp only at he ⊢
                have ih4 := ih3 _ _ _ _ _ _ _ _ _ _ _ _
                  ⟨hb,h1,rfl,hf,rfl,h0,h2,rfl,rfl,rfl,rfl⟩
                rcases h3 : evaluate ([h],v::env,s2) with ⟨r3,s3⟩
                rw [h3] at he
                have q4 := ih4 _ _ h3
                dsimp only at q4
                rcases r3 with w | (w | w) | a <;> cases he
                rcases h5 : evaluate ([h],v::env,bump k s2) with ⟨r5,s5⟩
                rw [h5] at q4
                rcases r5 with w | (w | w) | a <;> exact q4
            · cases he
            · cases he
              rcases h5 : evaluate ([e],args,bump k (dec_clock (ticks+1) s1)) with ⟨r5,s5⟩
              rw [h5] at q
              rcases r5 with w | (w | w) | a
              · exact q
              · rcases handler with _ | h
                · exact q
                · dsimp only
                  rcases h3 : evaluate ([h],w::env,s5) with ⟨r3,s3⟩
                  have q3 := tr _ _ _ q (mono' _ _ _ _ _ h3)
                  rcases r3 with w | (w | w) | a <;> exact q3
              · exact q
              · exact q
      · cases he
        have q := ih1 hb _ _ h1
        dsimp only at q
        rcases h3 : evaluate (xs,env,bump k s) with ⟨r3,s3⟩
        rw [h3] at q
        rcases r3 with vs | _
        · exact tr _ _ _ q (rest vs s3)
        · exact q
    · exact done _ _ _ _ _ he hr
  · rintro rets ticks dest xs y env s ⟨ih3,ih2,ih1⟩ r s' he
    by_cases hr : r = Rerr (Rabort Rtimeout_error)
    · subst hr
      dsimp only
      rw [eLetCall] at he
      rw [eLetCall]
      have rest : ∀ (vs : List bvlSem.v) (u : state κ φ),
          L u (match bvlSem.find_code (some dest) vs u.code with
            | none => (Rerr (Rabort Rtype_error),u)
            | some (args,exp) =>
              if u.clock < ticks + 1 then
                ((Rerr (Rabort Rtimeout_error) : bvi_result),{u with clock := 0}) else
              match evaluate ([exp],args,dec_clock (ticks+1) u) with
              | (.Rval _,s') => (Rerr (Rabort Rtype_error),s')
              | (.Rerr (.Rraise (.Exn v)),s') => (Rerr (Rraise (.Exn v)),s')
              | (.Rerr (.Rraise (.Ret ret_vs)),s') =>
                if ret_vs.length = rets then evaluate ([y],ret_vs ++ env,s')
                else (Rerr (Rabort Rtype_error),s')
              | (.Rerr (.Rabort e),s') => (Rerr (Rabort e),s')).2 := by
        intro vs u
        rcases hf : bvlSem.find_code (some dest) vs u.code with _ | ⟨args,e⟩
        · exact re _
        · dsimp only
          split
          · exact ck _ _
          · rcases h2 : evaluate ([e],args,dec_clock (ticks+1) u) with ⟨r2,s2⟩
            have q2 := tr _ _ _ (ck u _) (mono' _ _ _ _ _ h2)
            rcases r2 with v | (v | v) | a
            · exact q2
            · exact q2
            · dsimp only
              split
              · exact tr _ _ _ q2 (mono _ _ _)
              · exact q2
            · exact q2
      rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
      rw [h1] at he
      rcases r1 with vs | e
      · rw [sim _ _ _ _ _ h1 nofun]
        have hrest := rest vs (bump k s1)
        dsimp only at he hrest ⊢
        rcases hf : bvlSem.find_code (some dest) vs s1.code with _ | ⟨args,e⟩
        · rw [hf] at he
          cases he
        · rw [hf] at he
          dsimp only at he
          split at he
          · cases he
            exact tr _ _ _ (ck' _ _) (tr _ _ _ (ck s1 _) hrest)
          · rename_i h0
            clear hrest
            have hf' : bvlSem.find_code (some dest) vs (bump k s1).code = some (args,e) := hf
            have hb' : ¬ (bump k s1).clock < ticks + 1 := by simp only [bump]; omega
            rw [hf']
            dsimp only
            rw [if_neg hb',decb _ _ (by omega)]
            have ih' := ih2 _ _ _ _ _ _ ⟨h1,rfl,hf,rfl,h0⟩
            rcases h2 : evaluate ([e],args,dec_clock (ticks+1) s1) with ⟨r2,s2⟩
            rw [h2] at he
            have q := ih' _ _ h2
            dsimp only at q
            rcases r2 with v | (v | v) | a
            · cases he
            · cases he
            · rw [sim _ _ _ _ _ h2 nofun]
              dsimp only at he ⊢
              split at he
              · rename_i hl
                rw [if_pos hl]
                exact ih3 _ _ _ _ _ _ _ _ _ _ _
                  ⟨h1,rfl,hf,rfl,h0,h2,rfl,rfl,rfl,hl⟩ _ _ he
              · cases he
            · cases he
              rcases h5 : evaluate ([e],args,bump k (dec_clock (ticks+1) s1)) with ⟨r5,s5⟩
              rw [h5] at q
              rcases r5 with w | (w | w) | a
              · exact q
              · exact q
              · dsimp only
                split
                · exact tr _ _ _ q (mono _ _ _)
                · exact q
              · exact q
      · cases he
        have q := ih1 _ _ h1
        dsimp only at q
        rcases h3 : evaluate (xs,env,bump k s) with ⟨r3,s3⟩
        rw [h3] at q
        rcases r3 with vs | _
        · exact tr _ _ _ q (rest vs s3)
        · exact q
    · exact done _ _ _ _ _ he hr

end Aux.M11PartD
