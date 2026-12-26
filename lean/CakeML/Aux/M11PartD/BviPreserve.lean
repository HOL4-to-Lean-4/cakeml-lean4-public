import CakeML.Compiler.Backend.Semantics.BviSem

open Classical
noncomputable section
namespace Aux.M11PartD
open HOL bviSem
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxHeartbeats 1000000

/-- A reflexive and transitive relation that ignores the clock and holds along `do_app` holds along
`evaluate`. -/
theorem evalPreserve {κ φ : Type} (R : state κ φ → state κ φ → Prop)
    (re : ∀ s, R s s)
    (tr : ∀ s t u, R s t → R t u → R s u)
    (ck : ∀ s n, R s {s with clock := n})
    (app : ∀ op vs s x t, do_app op vs s = Rval (x,t) → R s t) :
    ∀ xs env (s : state κ φ) r s', evaluate (xs,env,s) = (r,s') → R s s' := by
  obtain ⟨eNil,eCons,eVar,eIf,eLet,eRaise,eReturn,eOp,eTick,eForce,eCall,eLetCall⟩ :=
    @evaluate_def κ φ
  refine evaluate_ind (κ := κ) (φ := φ) (fun p => ∀ r s', evaluate p = (r,s') → R p.2.2 s')
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro env s r s' he
    rw [eNil] at he
    cases he
    exact re _
  · rintro x y xs env s ⟨ih2,ih1⟩ r s' he
    rw [eCons] at he
    rcases h1 : evaluate ([x],env,s) with ⟨r1,s1⟩
    rw [h1] at he
    have q1 := ih1 _ _ h1
    rcases r1 with v1 | e
    · dsimp only at he
      rcases h2 : evaluate (y::xs,env,s1) with ⟨r2,s2⟩
      rw [h2] at he
      have q2 := tr _ _ _ q1 (ih2 _ _ _ ⟨h1,rfl⟩ _ _ h2)
      rcases r2 with v2 | e <;> cases he <;> exact q2
    · cases he
      exact q1
  · intro n env s r s' he
    rw [eVar] at he
    split at he <;> cases he <;> exact re _
  · rintro x1 x2 x3 env s ⟨ih3,ih2,ih1⟩ r s' he
    rw [eIf] at he
    rcases h1 : evaluate ([x1],env,s) with ⟨r1,s1⟩
    rw [h1] at he
    have q1 := ih1 _ _ h1
    rcases r1 with vs | e
    · dsimp only at he
      split at he
      · rename_i hb
        exact tr _ _ _ q1 (ih2 _ _ _ ⟨h1,rfl,hb⟩ _ _ he)
      · rename_i hb
        split at he
        · rename_i hb2
          exact tr _ _ _ q1 (ih3 _ _ _ ⟨h1,rfl,hb,hb2⟩ _ _ he)
        · cases he
          exact q1
    · cases he
      exact q1
  · rintro xs x2 env s ⟨ih2,ih1⟩ r s' he
    rw [eLet] at he
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    have q1 := ih1 _ _ h1
    rcases r1 with vs | e
    · exact tr _ _ _ q1 (ih2 _ _ _ ⟨h1,rfl⟩ _ _ he)
    · cases he
      exact q1
  · intro x1 env s ih1 r s' he
    rw [eRaise] at he
    rcases h1 : evaluate ([x1],env,s) with ⟨r1,s1⟩
    rw [h1] at he
    have q1 := ih1 _ _ h1
    rcases r1 with vs | e <;> cases he <;> exact q1
  · intro xs env s ih1 r s' he
    rw [eReturn] at he
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    have q1 := ih1 _ _ h1
    rcases r1 with vs | e <;> cases he <;> exact q1
  · intro op xs env s ih1 r s' he
    rw [eOp] at he
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    have q1 := ih1 _ _ h1
    rcases r1 with vs | e
    · dsimp only at he
      rcases h2 : do_app op (REVERSE vs) s1 with ⟨v,s2⟩ | e
      · rw [h2] at he
        cases he
        exact tr _ _ _ q1 (app _ _ _ _ _ h2)
      · rw [h2] at he
        cases he
        exact q1
    · cases he
      exact q1
  · intro x env s ih r s' he
    rw [eTick] at he
    split at he
    · cases he
      exact re _
    · rename_i h0
      exact tr _ _ _ (ck s _) (ih h0 _ _ he)
  · intro loc n env s ih r s' he
    rw [eForce] at he
    by_cases hn : n < LENGTH env
    · rw [if_neg (not_not_intro hn)] at he
      dsimp only at he
      rcases hd : dest_thunk (EL n env) s.refs with _ | _ | ⟨m,f⟩
      · rw [hd] at he
        cases he
        exact re _
      · rw [hd] at he
        cases he
        exact re _
      · rw [hd] at he
        cases m
        · cases he
          exact re _
        · dsimp only at he
          rcases hf : bvlSem.find_code (some loc) [EL n env,f] s.code with _ | ⟨args,e⟩
          · rw [hf] at he
            cases he
            exact re _
          · rw [hf] at he
            dsimp only at he
            split at he
            · cases he
              exact ck _ _
            · rename_i h0
              have ih' := ih _ _ _ _ _ _ ⟨hn,rfl,hd,rfl,hf,rfl,h0⟩
              rcases h1 : evaluate ([e],args,dec_clock 1 s) with ⟨r1,s1⟩
              rw [h1] at he
              have q1 := tr _ _ _ (ck s _) (ih' _ _ h1)
              rcases r1 with v | (v | v) | a <;> cases he <;> exact q1
    · rw [if_pos hn] at he
      cases he
      exact re _
  · rintro ticks dest xs handler env s ⟨ih3,ih2,ih1⟩ r s' he
    rw [eCall] at he
    by_cases hb : dest = none ∧ handler.isSome
    · rw [if_pos hb] at he
      cases he
      exact re _
    rw [if_neg hb] at he
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    have q1 := ih1 hb _ _ h1
    rcases r1 with vs | e
    · dsimp only at he
      rcases hf : bvlSem.find_code dest vs s1.code with _ | ⟨args,e⟩
      · rw [hf] at he
        cases he
        exact q1
      · rw [hf] at he
        dsimp only at he
        split at he
        · cases he
          exact tr _ _ _ q1 (ck _ _)
        · rename_i h0
          have ih' := ih2 _ _ _ _ _ _ ⟨hb,h1,rfl,hf,rfl,h0⟩
          rcases h2 : evaluate ([e],args,dec_clock (ticks+1) s1) with ⟨r2,s2⟩
          rw [h2] at he
          have q2 := tr _ _ _ q1 (tr _ _ _ (ck s1 _) (ih' _ _ h2))
          rcases r2 with v | (v | v) | a
          · cases he
            exact q2
          · rcases handler with _ | h
            · cases he
              exact q2
            · dsimp only at he
              have ih4 := ih3 _ _ _ _ _ _ _ _ _ _ _ _ ⟨hb,h1,rfl,hf,rfl,h0,h2,rfl,rfl,rfl,rfl⟩
              rcases h3 : evaluate ([h],v::env,s2) with ⟨r3,s3⟩
              rw [h3] at he
              have q3 := tr _ _ _ q2 (ih4 _ _ h3)
              rcases r3 with w | (w | w) | a <;> cases he <;> exact q3
          · cases he
            exact q2
          · cases he
            exact q2
    · cases he
      exact q1
  · rintro rets ticks dest xs y env s ⟨ih3,ih2,ih1⟩ r s' he
    rw [eLetCall] at he
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    have q1 := ih1 _ _ h1
    rcases r1 with vs | e
    · dsimp only at he
      rcases hf : bvlSem.find_code (some dest) vs s1.code with _ | ⟨args,e⟩
      · rw [hf] at he
        cases he
        exact q1
      · rw [hf] at he
        dsimp only at he
        split at he
        · cases he
          exact tr _ _ _ q1 (ck _ _)
        · rename_i h0
          have ih' := ih2 _ _ _ _ _ _ ⟨h1,rfl,hf,rfl,h0⟩
          rcases h2 : evaluate ([e],args,dec_clock (ticks+1) s1) with ⟨r2,s2⟩
          rw [h2] at he
          have q2 := tr _ _ _ q1 (tr _ _ _ (ck s1 _) (ih' _ _ h2))
          rcases r2 with v | (v | v) | a
          · cases he
            exact q2
          · cases he
            exact q2
          · dsimp only at he
            split at he
            · rename_i hl
              exact tr _ _ _ q2 (ih3 _ _ _ _ _ _ _ _ _ _ _
                ⟨h1,rfl,hf,rfl,h0,h2,rfl,rfl,rfl,hl⟩ _ _ he)
            · cases he
              exact q2
          · cases he
            exact q2
    · cases he
      exact q1

/-- Successful evaluation returns one value per expression. -/
theorem evalLength {κ φ : Type} : ∀ xs env (s : state κ φ) vs s',
    evaluate (xs,env,s) = (Rval vs,s') → xs.length = vs.length := by
  obtain ⟨eNil,eCons,eVar,eIf,eLet,eRaise,eReturn,eOp,eTick,eForce,eCall,eLetCall⟩ :=
    @evaluate_def κ φ
  refine evaluate_ind (κ := κ) (φ := φ)
    (fun p => ∀ vs s', evaluate p = (Rval vs,s') → p.1.length = vs.length)
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro env s r s' he
    rw [eNil] at he
    cases he
    rfl
  · rintro x y xs env s ⟨ih2,ih1⟩ r s' he
    rw [eCons] at he
    rcases h1 : evaluate ([x],env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with v1 | e
    · dsimp only at he
      rcases h2 : evaluate (y::xs,env,s1) with ⟨r2,s2⟩
      rw [h2] at he
      rcases r2 with v2 | e
      · cases he
        have := ih2 _ _ _ ⟨h1,rfl⟩ _ _ h2
        simp only [List.length_cons] at this ⊢
        omega
      · cases he
    · cases he
  · intro n env s r s' he
    rw [eVar] at he
    split at he <;> cases he
    rfl
  · rintro x1 x2 x3 env s ⟨ih3,ih2,ih1⟩ r s' he
    rw [eIf] at he
    rcases h1 : evaluate ([x1],env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e
    · dsimp only at he
      split at he
      · rename_i hb
        exact ih2 _ _ _ ⟨h1,rfl,hb⟩ _ _ he
      · rename_i hb
        split at he
        · rename_i hb2
          exact ih3 _ _ _ ⟨h1,rfl,hb,hb2⟩ _ _ he
        · cases he
    · cases he
  · rintro xs x2 env s ⟨ih2,ih1⟩ r s' he
    rw [eLet] at he
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e
    · exact ih2 _ _ _ ⟨h1,rfl⟩ _ _ he
    · cases he
  · intro x1 env s ih1 r s' he
    rw [eRaise] at he
    rcases h1 : evaluate ([x1],env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e <;> cases he
  · intro xs env s ih1 r s' he
    rw [eReturn] at he
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e <;> cases he
  · intro op xs env s ih1 r s' he
    rw [eOp] at he
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e
    · dsimp only at he
      rcases h2 : do_app op (REVERSE vs) s1 with ⟨v,s2⟩ | e
      · rw [h2] at he
        cases he
        rfl
      · rw [h2] at he
        cases he
    · cases he
  · intro x env s ih r s' he
    rw [eTick] at he
    split at he
    · cases he
    · rename_i h0
      exact ih h0 _ _ he
  · intro loc n env s ih r s' he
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
          rfl
        · dsimp only at he
          rcases hf : bvlSem.find_code (some loc) [EL n env,f] s.code with _ | ⟨args,e⟩
          · rw [hf] at he
            cases he
          · rw [hf] at he
            dsimp only at he
            split at he
            · cases he
            · rename_i h0
              have ih' := ih _ _ _ _ _ _ ⟨hn,rfl,hd,rfl,hf,rfl,h0⟩
              rcases h1 : evaluate ([e],args,dec_clock 1 s) with ⟨r1,s1⟩
              rw [h1] at he
              rcases r1 with v | (v | v) | a <;> cases he
              exact ih' _ _ h1
    · rw [if_pos hn] at he
      cases he
  · rintro ticks dest xs handler env s ⟨ih3,ih2,ih1⟩ r s' he
    rw [eCall] at he
    by_cases hb : dest = none ∧ handler.isSome
    · rw [if_pos hb] at he
      cases he
    rw [if_neg hb] at he
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e
    · dsimp only at he
      rcases hf : bvlSem.find_code dest vs s1.code with _ | ⟨args,e⟩
      · rw [hf] at he
        cases he
      · rw [hf] at he
        dsimp only at he
        split at he
        · cases he
        · rename_i h0
          have ih' := ih2 _ _ _ _ _ _ ⟨hb,h1,rfl,hf,rfl,h0⟩
          rcases h2 : evaluate ([e],args,dec_clock (ticks+1) s1) with ⟨r2,s2⟩
          rw [h2] at he
          rcases r2 with v | (v | v) | a
          · cases he
            exact ih' _ _ h2
          · rcases handler with _ | h
            · cases he
            · dsimp only at he
              have ih4 := ih3 _ _ _ _ _ _ _ _ _ _ _ _ ⟨hb,h1,rfl,hf,rfl,h0,h2,rfl,rfl,rfl,rfl⟩
              rcases h3 : evaluate ([h],v::env,s2) with ⟨r3,s3⟩
              rw [h3] at he
              rcases r3 with w | (w | w) | a <;> cases he
              exact ih4 _ _ h3
          · cases he
          · cases he
    · cases he
  · rintro rets ticks dest xs y env s ⟨ih3,ih2,ih1⟩ r s' he
    rw [eLetCall] at he
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e
    · dsimp only at he
      rcases hf : bvlSem.find_code (some dest) vs s1.code with _ | ⟨args,e⟩
      · rw [hf] at he
        cases he
      · rw [hf] at he
        dsimp only at he
        split at he
        · cases he
        · rename_i h0
          rcases h2 : evaluate ([e],args,dec_clock (ticks+1) s1) with ⟨r2,s2⟩
          rw [h2] at he
          rcases r2 with v | (v | v) | a
          · cases he
          · cases he
          · dsimp only at he
            split at he
            · rename_i hl
              exact ih3 _ _ _ _ _ _ _ _ _ _ _
                ⟨h1,rfl,hf,rfl,h0,h2,rfl,rfl,rfl,hl⟩ _ _ he
            · cases he
          · cases he
    · cases he

end Aux.M11PartD
