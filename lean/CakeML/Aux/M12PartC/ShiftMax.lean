import CakeML.Aux.M12PartC.Const

/-! A larger clock gives a larger `stack_max`. -/

open Classical
noncomputable section
namespace Aux.M12PartC
open wordSem wordLang

theorem mR_sh {α C F : Type} (k : Nat) (s : state α C F) : mR s (sh k 0 s) := ole_refl _

theorem ev_shift_max {α C F : Type} (p : prog) (s : state α C F) :
    ∀ k, mR (evaluate (p,s)).2 (evaluate (p,sh k 0 s)).2 := by
  have easy : ∀ (p : prog) (s : state α C F) k, (evaluate (p,s)).1 ≠ some .TimeOut →
      mR (evaluate (p,s)).2 (evaluate (p,sh k 0 s)).2 := by
    intro p s k h
    rw [ev_shift p s k 0 (Nat.zero_le _) (fun h' => (h h').elim)]
    exact mR_sh _ _
  induction p, s using ev_ind with
  | leaf p s h =>
    intro k
    rw [leaf_form p s h, leaf_form p (sh k 0 s) h]
    exact ole_refl _
  | tick s =>
    intro k
    by_cases h0 : s.clock = 0
    · have e : (evaluate (.Tick,s)).2.stack_max = s.stack_max := by
        simp only [evaluate, if_pos h0, flush_true]
      unfold mR; rw [e]
      exact ev_mR .Tick (sh k 0 s)
    · apply easy; simp only [evaluate, if_neg h0]; intro h; cases h
  | locv r l s =>
    intro k; apply easy; simp only [evaluate]; split <;> (intro h; cases h)
  | install a b c d e n s =>
    intro k; apply easy; simp only [evaluate]; repeat' split
    all_goals (intro h; cases h)
  | ptreq a b c d e s =>
    intro k; apply easy; simp only [evaluate]; repeat' split
    all_goals (intro h; cases h)
  | mt p s ih =>
    intro k
    apply easy
    rw [ev_MT]
    split
    · intro h; cases h
    · split
      · intro h; cases h
      · rename_i h; exact h
  | seq p q s ih1 ih2 =>
    intro k
    have ck := evaluate_ck p s
    have hseq : ∀ s : state α C F, mR (evaluate (p,s)).2 (evaluate (.Seq p q,s)).2 := by
      intro s; rw [ev_Seq]; split
      · exact ev_mR _ _
      · exact mR_refl _
    by_cases h1 : (evaluate (p,s)).1 = none
    · have e := ev_shift p s k 0 (Nat.zero_le _) (by rw [h1]; intro h; cases h)
      rw [ev_Seq, ev_Seq p q (sh k 0 s), e]
      simp only [if_pos h1]
      exact ih2 _ ck.2 ck.1 k
    · have := mR_trans (ih1 k) (hseq (sh k 0 s))
      rw [ev_Seq p q s, if_neg h1]
      exact this
  | ite c r ri p q s ih1 ih2 =>
    intro k
    rw [ev_If, ev_If c r ri p q (sh k 0 s)]
    have e1 : get_var r (sh k 0 s) = get_var r s := rfl
    have e2 : get_var_imm ri (sh k 0 s) = get_var_imm ri s := by cases ri <;> rfl
    rw [e1, e2]
    split
    · split
      · split
        · exact ih1 k
        · exact ih2 k
      · exact ole_refl _
    · exact ole_refl _
  | loop names body exits s ih1 ih2 =>
    intro k
    have hloop : ∀ (s : state α C F) env, cut_env (names,HOL.LN) s.locals = some env →
        mR (evaluate (body,{s with locals := env})).2 (evaluate (.Loop names body exits,s)).2 := by
      intro s env he
      rw [ev_Loop]
      simp only [he]
      split
      · split
        · rw [flush_true]; exact ole_refl _
        · exact ev_mR _ (dec_clock _)
      · split
        · unfold cut_state
          cases cut_env (exits,HOL.LN) (evaluate (body,{s with locals := env})).2.locals <;>
            exact ole_refl _
        · exact ole_refl _
    cases hc : cut_env (names,HOL.LN) s.locals with
    | none =>
      apply easy
      rw [ev_Loop, hc]
      intro h; cases h
    | some env =>
      by_cases hall : (evaluate (.Loop names body exits,s)).1 = some .TimeOut
      · have ck := evaluate_ck body {s with locals := env}
        have h1 := mR_trans (ih1 env k) (hloop (sh k 0 s) env hc)
        by_cases hr : (evaluate (body,{s with locals := env})).1 = some .TimeOut
        · rw [ev_Loop _ _ _ s, hc]
          simp only [hr, cont_loop, if_false, exit_loop]
          rw [if_neg (by intro h; cases h)]
          exact h1
        · by_cases hcl : cont_loop (evaluate (body,{s with locals := env})).1
          · by_cases h0 : (evaluate (body,{s with locals := env})).2.clock = 0
            · rw [ev_Loop _ _ _ s, hc]
              simp only [if_pos hcl, if_pos h0, flush_true]
              exact h1
            · have e := ev_shift body {s with locals := env} k 0 (Nat.zero_le _) (fun h => (hr h).elim)
              rw [ev_Loop _ _ _ s, ev_Loop _ _ _ (sh k 0 s)]
              rw [show (sh k 0 s).locals = s.locals from rfl, hc]
              simp only
              rw [show ({sh k 0 s with locals := env} : state α C F) = sh k 0 {s with locals := env} from rfl, e]
              simp only [if_pos hcl, if_neg h0,
                if_neg (sh_ne k 0 (evaluate (body,{s with locals := env})).2 h0 (Nat.zero_le _)),
                sh_dec k 0 (evaluate (body,{s with locals := env})).2 h0 (Nat.zero_le _)]
              have ck1 : (evaluate (body,{s with locals := env})).2.clock ≤ s.clock := ck.1
              exact ih2 _ (dec_clock (evaluate (body,{s with locals := env})).2) ck.2
                (by show (evaluate (body,{s with locals := env})).2.clock - 1 < s.clock; omega) k
          · exfalso
            rw [ev_Loop, hc] at hall
            simp only [if_neg hcl] at hall
            split at hall
            · split at hall <;> cases hall
            · revert hall hr
              generalize (evaluate (body,{s with locals := env})).1 = r
              intro h1 h2
              rcases r with _ | r
              · cases h2
              · cases r <;> simp_all [exit_loop]
      · exact easy _ _ k hall
  | call ret dest args handler s ih =>
    intro k
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · rw [ev_Call_none, ev_Call_none _ _ _ (sh k 0 s)]
      rw [get_vars_sh, show (sh k 0 s).code = s.code from rfl,
        show (sh k 0 s).stack_size = s.stack_size from rfl]
      split
      · exact ole_refl _
      · split
        · exact ole_refl _
        · split
          · exact ole_refl _
          · rename_i args1 callee ss _
            split
            · have hio : ∀ t : state α C F, mR t
                  (if bad_fun_return (evaluate (callee,call_env args1 ss (dec_clock t))).1
                    then (some .Error,(evaluate (callee,call_env args1 ss (dec_clock t))).2)
                    else evaluate (callee,call_env args1 ss (dec_clock t))).2 := by
                intro t
                have := mR_trans (mR_call_env args1 ss (dec_clock t))
                  (ev_mR callee (call_env args1 ss (dec_clock t)))
                split <;> exact this
              by_cases h0 : s.clock = 0
              · simp only [if_pos h0, flush_true]
                split
                · exact ole_refl _
                · exact hio (sh k 0 s)
              · rw [if_neg h0, if_neg (sh_ne k 0 s h0 (Nat.zero_le _)), sh_dec k 0 s h0 (Nat.zero_le _)]
                have := ih callee (call_env args1 ss (dec_clock s)) rfl
                  (by show s.clock - 1 < s.clock; omega) k
                split <;> split <;> exact this
            · exact ole_refl _
    · rw [ev_Call_some, ev_Call_some _ _ _ _ _ _ _ _ (sh k 0 s)]
      rw [get_vars_sh, show (sh k 0 s).code = s.code from rfl,
        show (sh k 0 s).stack_size = s.stack_size from rfl, show (sh k 0 s).locals = s.locals from rfl]
      split
      · exact ole_refl _
      · split
        · exact ole_refl _
        · split
          · exact ole_refl _
          · rename_i args1 callee ss _
            split
            · exact ole_refl _
            · split
              · exact ole_refl _
              · rename_i envs _
                by_cases h0 : s.clock = 0
                · simp only [if_pos h0, flush_true]
                  split
                  · exact ole_refl _
                  · exact ole_trans (ev_mR callee (callSt args1 ss envs handler (sh k 0 s)))
                      (callRet_mR _ _ _ _ _ _ _)
                · rw [if_neg h0, if_neg (sh_ne k 0 s h0 (Nat.zero_le _)),
                    callSt_sh k 0 _ _ _ _ s h0 (Nat.zero_le _)]
                  have i1 := ih callee (callSt args1 ss envs handler s) rfl
                    (by show s.clock - 1 < s.clock; omega) k
                  have ck := evaluate_ck callee (callSt args1 ss envs handler s)
                  have ck1 : (evaluate (callee,callSt args1 ss envs handler s)).2.clock ≤ s.clock - 1 := ck.1
                  have ck2 : (evaluate (callee,callSt args1 ss envs handler s)).2.termdep = s.termdep := ck.2
                  by_cases hr : (evaluate (callee,callSt args1 ss envs handler s)).1 = some .TimeOut
                  · have := mR_trans i1 (callRet_mR ns envs rh l1 l2 handler
                      (evaluate (callee,sh k 0 (callSt args1 ss envs handler s))))
                    revert hr this
                    generalize evaluate (callee,callSt args1 ss envs handler s) = r
                    obtain ⟨r, t⟩ := r
                    intro hr this
                    simp only at hr
                    subst hr
                    exact this
                  · rw [ev_shift callee (callSt args1 ss envs handler s) k 0 (Nat.zero_le _) (fun h => (hr h).elim)]
                    revert ck1 ck2
                    generalize evaluate (callee,callSt args1 ss envs handler s) = r
                    obtain ⟨r, t⟩ := r
                    intro ck1 ck2
                    simp only at ck1 ck2 ⊢
                    rcases r with _ | r
                    · exact ole_refl _
                    · cases r with
                      | Result v ys =>
                        simp only [callRet, pop_env_sh]
                        split
                        · exact ole_refl _
                        · cases hp : pop_env t with
                          | none => exact ole_refl _
                          | some s1 =>
                            obtain ⟨c1, c2⟩ := pop_env_clock hp
                            simp only [Option.map_some, show (sh k 0 s1).locals = s1.locals from rfl]
                            split
                            · exact ih rh (set_vars ns ys s1) (c2.trans ck2)
                                (by show s1.clock < s.clock; omega) k
                            · exact ole_refl _
                      | Exception v w =>
                        simp only [callRet, show (sh k 0 t).locals = t.locals from rfl]
                        split
                        · exact ole_refl _
                        · split
                          · exact ole_refl _
                          · split
                            · exact ih _ (set_var _ w t) ck2
                                (by show t.clock < s.clock; omega) k
                            · exact ole_refl _
                      | _ => exact ole_refl _

end Aux.M12PartC
