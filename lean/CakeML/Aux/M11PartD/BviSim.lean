import CakeML.Compiler.Backend.Semantics.BviSem

open Classical
noncomputable section
namespace Aux.M11PartD
open HOL bviSem
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxHeartbeats 1000000

theorem elAppend {α : Type} [Nonempty α] (n : Nat) (env extra : List α) (h : n < env.length) :
    EL n (env ++ extra) = EL n env := by
  induction n generalizing env <;> cases env <;> simp_all [EL, HD, TL]

/-- Which results a simulation has to preserve: type errors only if `pT`, timeouts only if `pO`. -/
def Ok (pT pO : Prop) (r : bvi_result) : Prop :=
  (r = Rerr (Rabort Rtype_error) → pT) ∧ (r = Rerr (Rabort Rtimeout_error) → pO)

theorem okVal {pT pO : Prop} (vs) : Ok pT pO (Rval vs) := ⟨nofun,nofun⟩
theorem okRaise {pT pO : Prop} (v) : Ok pT pO (Rerr (Rraise v)) := ⟨nofun,nofun⟩

/-- Simulation of `evaluate` by itself, over related states and a longer environment. -/
theorem evalSim {α β φ : Type} (pT pO : Prop)
    (Q : state α φ → state β φ → Prop)
    (refs : ∀ s t, Q s t → t.refs = s.refs)
    (clk : ∀ s t, Q s t → s.clock ≤ t.clock ∧ (pO → t.clock = s.clock))
    (code : ∀ s t, Q s t → ∀ d vs,
      (∀ r, bvlSem.find_code d vs s.code = some r → bvlSem.find_code d vs t.code = some r) ∧
      (pT → bvlSem.find_code d vs s.code = none → bvlSem.find_code d vs t.code = none))
    (dec : ∀ s t n, Q s t → n ≤ s.clock → Q (dec_clock n s) (dec_clock n t))
    (zero : ∀ s t, pO → Q s t → Q {s with clock := 0} {t with clock := 0})
    (val : ∀ s t op vs x s', Q s t → do_app op vs s = Rval (x,s') →
      ∃ t', do_app op vs t = Rval (x,t') ∧ Q s' t')
    (err : ∀ s t op vs e, Q s t → do_app op vs s = Rerr e →
      (e = Rabort Rtype_error → pT) → do_app op vs t = Rerr e) :
    ∀ xs env (s : state α φ) extra, (pT → extra = []) → ∀ r s' t,
      evaluate (xs,env,s) = (r,s') → Q s t → Ok pT pO r →
      ∃ t', evaluate (xs,env ++ extra,t) = (r,t') ∧ Q s' t' := by
  obtain ⟨eNil,eCons,eVar,eIf,eLet,eRaise,eReturn,eOp,eTick,eForce,eCall,eLetCall⟩ :=
    @evaluate_def α φ
  obtain ⟨fNil,fCons,fVar,fIf,fLet,fRaise,fReturn,fOp,fTick,fForce,fCall,fLetCall⟩ :=
    @evaluate_def β φ
  refine evaluate_ind (κ := α) (φ := φ) (fun p => ∀ extra, (pT → extra = []) → ∀ r s' t,
    evaluate p = (r,s') → Q p.2.2 t → Ok pT pO r →
    ∃ t', evaluate (p.1,p.2.1 ++ extra,t) = (r,t') ∧ Q s' t')
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro env s extra hx r s' t he hq _
    rw [eNil] at he
    cases he
    exact ⟨t,fNil _ _,hq⟩
  · rintro x y xs env s ⟨ih2,ih1⟩ extra hx r s' t he hq hok
    dsimp only at hq ⊢
    rw [eCons] at he
    rw [fCons]
    rcases h1 : evaluate ([x],env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with v1 | e
    · obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq (okVal _)
      rw [e1]
      dsimp only at he ⊢
      rcases h2 : evaluate (y::xs,env,s1) with ⟨r2,s2⟩
      rw [h2] at he
      rcases r2 with v2 | e
      · obtain ⟨t2,e2,q2⟩ := ih2 _ _ _ ⟨h1,rfl⟩ extra hx _ _ _ h2 q1 (okVal _)
        dsimp only at e2
        rw [e2]
        cases he
        exact ⟨_,rfl,q2⟩
      · cases he
        obtain ⟨t2,e2,q2⟩ := ih2 _ _ _ ⟨h1,rfl⟩ extra hx _ _ _ h2 q1 hok
        dsimp only at e2
        rw [e2]
        exact ⟨_,rfl,q2⟩
    · cases he
      obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq hok
      rw [e1]
      exact ⟨_,rfl,q1⟩
  · intro n env s extra hx r s' t he hq hok
    dsimp only at hq ⊢
    rw [eVar] at he
    rw [fVar]
    split at he
    · rename_i hn
      cases he
      have hn' : n < env.length := hn
      rw [if_pos (show n < LENGTH (env ++ extra) by simp only [LENGTH,List.length_append]; omega),
        elAppend _ _ _ hn']
      exact ⟨_,rfl,hq⟩
    · rename_i hn
      cases he
      rw [hx (hok.1 rfl),List.append_nil,if_neg hn]
      exact ⟨_,rfl,hq⟩
  · rintro x1 x2 x3 env s ⟨ih3,ih2,ih1⟩ extra hx r s' t he hq hok
    dsimp only at hq ⊢
    rw [eIf] at he
    rw [fIf]
    rcases h1 : evaluate ([x1],env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e
    · obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq (okVal _)
      rw [e1]
      dsimp only at he ⊢
      split at he
      · rename_i hb
        rw [if_pos hb]
        exact ih2 _ _ _ ⟨h1,rfl,hb⟩ extra hx _ _ _ he q1 hok
      · rename_i hb
        rw [if_neg hb]
        split at he
        · rename_i hb2
          rw [if_pos hb2]
          exact ih3 _ _ _ ⟨h1,rfl,hb,hb2⟩ extra hx _ _ _ he q1 hok
        · rename_i hb2
          rw [if_neg hb2]
          cases he
          exact ⟨_,rfl,q1⟩
    · cases he
      obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq hok
      rw [e1]
      exact ⟨_,rfl,q1⟩
  · rintro xs x2 env s ⟨ih2,ih1⟩ extra hx r s' t he hq hok
    dsimp only at hq ⊢
    rw [eLet] at he
    rw [fLet]
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e
    · obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq (okVal _)
      rw [e1]
      dsimp only at he ⊢
      rw [← List.append_assoc]
      exact ih2 _ _ _ ⟨h1,rfl⟩ extra hx _ _ _ he q1 hok
    · cases he
      obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq hok
      rw [e1]
      exact ⟨_,rfl,q1⟩
  · intro x1 env s ih1 extra hx r s' t he hq hok
    dsimp only at hq ⊢
    rw [eRaise] at he
    rw [fRaise]
    rcases h1 : evaluate ([x1],env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e
    · obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq (okVal _)
      rw [e1]
      cases he
      exact ⟨_,rfl,q1⟩
    · cases he
      obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq hok
      rw [e1]
      exact ⟨_,rfl,q1⟩
  · intro xs env s ih1 extra hx r s' t he hq hok
    dsimp only at hq ⊢
    rw [eReturn] at he
    rw [fReturn]
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e
    · obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq (okVal _)
      rw [e1]
      cases he
      exact ⟨_,rfl,q1⟩
    · cases he
      obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq hok
      rw [e1]
      exact ⟨_,rfl,q1⟩
  · intro op xs env s ih1 extra hx r s' t he hq hok
    dsimp only at hq ⊢
    rw [eOp] at he
    rw [fOp]
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e
    · obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq (okVal _)
      rw [e1]
      dsimp only at he ⊢
      rcases h2 : do_app op (REVERSE vs) s1 with ⟨v,s2⟩ | e
      · rw [h2] at he
        cases he
        obtain ⟨t2,e2,q2⟩ := val _ _ _ _ _ _ q1 h2
        rw [e2]
        exact ⟨_,rfl,q2⟩
      · rw [h2] at he
        cases he
        rw [err _ _ _ _ _ q1 h2 (fun h => hok.1 (by rw [h]))]
        exact ⟨_,rfl,q1⟩
    · cases he
      obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq hok
      rw [e1]
      exact ⟨_,rfl,q1⟩
  · intro x env s ih extra hx r s' t he hq hok
    dsimp only at hq ⊢
    rw [eTick] at he
    rw [fTick]
    have hc := clk _ _ hq
    split at he
    · rename_i h0
      cases he
      rw [if_pos (by rw [hc.2 (hok.2 rfl)]; exact h0)]
      exact ⟨_,rfl,hq⟩
    · rename_i h0
      rw [if_neg (by omega)]
      exact ih h0 extra hx _ _ _ he (dec _ _ _ hq (by omega)) hok
  · intro loc n env s ih extra hx r s' t he hq hok
    dsimp only at hq ⊢
    rw [eForce] at he
    rw [fForce]
    have hc := clk _ _ hq
    by_cases hn : n < LENGTH env
    · have hn' : n < env.length := hn
      rw [if_neg (not_not_intro hn)] at he
      rw [if_neg (not_not_intro
        (show n < LENGTH (env ++ extra) by simp only [LENGTH,List.length_append]; omega)),
        elAppend _ _ _ hn',refs _ _ hq]
      dsimp only at he ⊢
      rcases hd : dest_thunk (EL n env) s.refs with _ | _ | ⟨m,f⟩
      · rw [hd] at he
        cases he
        exact ⟨_,rfl,hq⟩
      · rw [hd] at he
        cases he
        exact ⟨_,rfl,hq⟩
      · rw [hd] at he
        cases m
        · cases he
          exact ⟨_,rfl,hq⟩
        · dsimp only at he ⊢
          have hcode := code _ _ hq (some loc) [EL n env,f]
          rcases hf : bvlSem.find_code (some loc) [EL n env,f] s.code with _ | ⟨args,e⟩
          · rw [hf] at he
            cases he
            rw [hcode.2 (hok.1 rfl) hf]
            exact ⟨_,rfl,hq⟩
          · rw [hf] at he
            rw [hcode.1 _ hf]
            dsimp only at he ⊢
            split at he
            · rename_i h0
              cases he
              rw [if_pos (by rw [hc.2 (hok.2 rfl)]; exact h0)]
              have hz := zero _ _ (hok.2 rfl) hq
              rw [refs _ _ hq] at hz
              exact ⟨_,rfl,hz⟩
            · rename_i h0
              rw [if_neg (by omega)]
              have ih' := ih _ _ _ _ _ _ ⟨hn,rfl,hd,rfl,hf,rfl,h0⟩ [] (fun _ => rfl)
              dsimp only at ih'
              rw [List.append_nil] at ih'
              have q1 := dec _ _ 1 hq (by omega)
              rcases h1 : evaluate ([e],args,dec_clock 1 s) with ⟨r1,s1⟩
              rw [h1] at he
              rcases r1 with v | (v | v) | a
              · cases he
                obtain ⟨t1,e1,q2⟩ := ih' _ _ _ h1 q1 hok
                rw [e1]
                exact ⟨_,rfl,q2⟩
              · cases he
                obtain ⟨t1,e1,q2⟩ := ih' _ _ _ h1 q1 hok
                rw [e1]
                exact ⟨_,rfl,q2⟩
              · cases he
                obtain ⟨t1,e1,q2⟩ := ih' _ _ _ h1 q1 (okRaise _)
                rw [e1]
                exact ⟨_,rfl,q2⟩
              · cases he
                obtain ⟨t1,e1,q2⟩ := ih' _ _ _ h1 q1 hok
                rw [e1]
                exact ⟨_,rfl,q2⟩
    · rw [if_pos hn] at he
      cases he
      rw [hx (hok.1 rfl),List.append_nil,if_pos hn]
      exact ⟨_,rfl,hq⟩
  · rintro ticks dest xs handler env s ⟨ih3,ih2,ih1⟩ extra hx r s' t he hq hok
    dsimp only at hq ⊢
    rw [eCall] at he
    rw [fCall]
    by_cases hb : dest = none ∧ handler.isSome
    · rw [if_pos hb] at he ⊢
      cases he
      exact ⟨_,rfl,hq⟩
    rw [if_neg hb] at he ⊢
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e
    · obtain ⟨t1,e1,q1⟩ := ih1 hb extra hx _ _ _ h1 hq (okVal _)
      rw [e1]
      dsimp only at he ⊢
      have hcode := code _ _ q1 dest vs
      have hc := clk _ _ q1
      rcases hf : bvlSem.find_code dest vs s1.code with _ | ⟨args,e⟩
      · rw [hf] at he
        cases he
        rw [hcode.2 (hok.1 rfl) hf]
        exact ⟨_,rfl,q1⟩
      · rw [hf] at he
        rw [hcode.1 _ hf]
        dsimp only at he ⊢
        split at he
        · rename_i h0
          cases he
          rw [if_pos (by rw [hc.2 (hok.2 rfl)]; exact h0)]
          exact ⟨_,rfl,zero _ _ (hok.2 rfl) q1⟩
        · rename_i h0
          rw [if_neg (by omega)]
          have ih' := ih2 _ _ _ _ _ _ ⟨hb,h1,rfl,hf,rfl,h0⟩ [] (fun _ => rfl)
          dsimp only at ih'
          rw [List.append_nil] at ih'
          have q2 := dec _ _ (ticks+1) q1 (by omega)
          rcases h2 : evaluate ([e],args,dec_clock (ticks+1) s1) with ⟨r2,s2⟩
          rw [h2] at he
          rcases r2 with v | (v | v) | a
          · cases he
            obtain ⟨t2,e2,q3⟩ := ih' _ _ _ h2 q2 hok
            rw [e2]
            exact ⟨_,rfl,q3⟩
          · obtain ⟨t2,e2,q3⟩ := ih' _ _ _ h2 q2 (okRaise _)
            rw [e2]
            rcases handler with _ | h
            · cases he
              exact ⟨_,rfl,q3⟩
            · dsimp only at he ⊢
              have ih4 := ih3 _ _ _ _ _ _ _ _ _ _ _ _ ⟨hb,h1,rfl,hf,rfl,h0,h2,rfl,rfl,rfl,rfl⟩
                extra hx
              dsimp only at ih4
              rw [List.cons_append] at ih4
              rcases h3 : evaluate ([h],v::env,s2) with ⟨r3,s3⟩
              rw [h3] at he
              rcases r3 with w | (w | w) | a
              · cases he
                obtain ⟨t3,e3,q4⟩ := ih4 _ _ _ h3 q3 hok
                rw [e3]
                exact ⟨_,rfl,q4⟩
              · cases he
                obtain ⟨t3,e3,q4⟩ := ih4 _ _ _ h3 q3 hok
                rw [e3]
                exact ⟨_,rfl,q4⟩
              · cases he
                obtain ⟨t3,e3,q4⟩ := ih4 _ _ _ h3 q3 (okRaise _)
                rw [e3]
                exact ⟨_,rfl,q4⟩
              · cases he
                obtain ⟨t3,e3,q4⟩ := ih4 _ _ _ h3 q3 hok
                rw [e3]
                exact ⟨_,rfl,q4⟩
          · cases he
            obtain ⟨t2,e2,q3⟩ := ih' _ _ _ h2 q2 (okRaise _)
            rw [e2]
            exact ⟨_,rfl,q3⟩
          · cases he
            obtain ⟨t2,e2,q3⟩ := ih' _ _ _ h2 q2 hok
            rw [e2]
            exact ⟨_,rfl,q3⟩
    · cases he
      obtain ⟨t1,e1,q1⟩ := ih1 hb extra hx _ _ _ h1 hq hok
      rw [e1]
      exact ⟨_,rfl,q1⟩
  · rintro rets ticks dest xs y env s ⟨ih3,ih2,ih1⟩ extra hx r s' t he hq hok
    dsimp only at hq ⊢
    rw [eLetCall] at he
    rw [fLetCall]
    rcases h1 : evaluate (xs,env,s) with ⟨r1,s1⟩
    rw [h1] at he
    rcases r1 with vs | e
    · obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq (okVal _)
      rw [e1]
      dsimp only at he ⊢
      have hcode := code _ _ q1 (some dest) vs
      have hc := clk _ _ q1
      rcases hf : bvlSem.find_code (some dest) vs s1.code with _ | ⟨args,e⟩
      · rw [hf] at he
        cases he
        rw [hcode.2 (hok.1 rfl) hf]
        exact ⟨_,rfl,q1⟩
      · rw [hf] at he
        rw [hcode.1 _ hf]
        dsimp only at he ⊢
        split at he
        · rename_i h0
          cases he
          rw [if_pos (by rw [hc.2 (hok.2 rfl)]; exact h0)]
          exact ⟨_,rfl,zero _ _ (hok.2 rfl) q1⟩
        · rename_i h0
          rw [if_neg (by omega)]
          have ih' := ih2 _ _ _ _ _ _ ⟨h1,rfl,hf,rfl,h0⟩ [] (fun _ => rfl)
          dsimp only at ih'
          rw [List.append_nil] at ih'
          have q2 := dec _ _ (ticks+1) q1 (by omega)
          rcases h2 : evaluate ([e],args,dec_clock (ticks+1) s1) with ⟨r2,s2⟩
          rw [h2] at he
          rcases r2 with v | (v | v) | a
          · cases he
            obtain ⟨t2,e2,q3⟩ := ih' _ _ _ h2 q2 (okVal _)
            rw [e2]
            exact ⟨_,rfl,q3⟩
          · cases he
            obtain ⟨t2,e2,q3⟩ := ih' _ _ _ h2 q2 hok
            rw [e2]
            exact ⟨_,rfl,q3⟩
          · obtain ⟨t2,e2,q3⟩ := ih' _ _ _ h2 q2 (okRaise _)
            rw [e2]
            dsimp only at he ⊢
            split at he
            · rename_i hl
              rw [if_pos hl,← List.append_assoc]
              exact ih3 _ _ _ _ _ _ _ _ _ _ _ ⟨h1,rfl,hf,rfl,h0,h2,rfl,rfl,rfl,hl⟩
                extra hx _ _ _ he q3 hok
            · rename_i hl
              rw [if_neg hl]
              cases he
              exact ⟨_,rfl,q3⟩
          · cases he
            obtain ⟨t2,e2,q3⟩ := ih' _ _ _ h2 q2 hok
            rw [e2]
            exact ⟨_,rfl,q3⟩
    · cases he
      obtain ⟨t1,e1,q1⟩ := ih1 extra hx _ _ _ h1 hq hok
      rw [e1]
      exact ⟨_,rfl,q1⟩

end Aux.M11PartD
