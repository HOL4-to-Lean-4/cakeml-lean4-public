import CakeML.Aux.M17PartO.Relation

noncomputable section
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
namespace Aux.M17PartO

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

theorem eval_rel {α β : Type} (fl : Bool) (c : dataLang.prog) (s t : state α β)
    (h : Rel fl s t) : EvalRel fl (evaluate (c, s)) (evaluate (c, t)) := by
  induction hn : s.clock using Nat.strongRecOn generalizing c s t with
  | ind n ih =>
  subst hn
  have ih1 : ∀ c' (s' t' : state α β), s'.clock < s.clock → Rel fl s' t' →
      EvalRel fl (evaluate (c', s')) (evaluate (c', t')) :=
    fun c' s' t' hc hr => ih _ hc c' s' t' hr rfl
  clear ih
  induction hp : sizeOf c using Nat.strongRecOn generalizing c s t with
  | ind m ih =>
  subst hp
  have ih2 : ∀ c' (s' t' : state α β), s'.clock ≤ s.clock → sizeOf c' < sizeOf c →
      Rel fl s' t' → EvalRel fl (evaluate (c', s')) (evaluate (c', t')) := by
    intro c' s' t' hc hp hr
    rcases Nat.lt_or_eq_of_le hc with hc | hc
    · exact ih1 c' s' t' hc hr
    · exact ih _ hp c' s' t' hr
        (fun a b d hb hd => ih1 a b d (hc ▸ hb) hd) rfl
  clear ih
  have tail (args : List v) (ss : Option Nat) (body : dataLang.prog)
      (hc : ¬s.clock = 0) :
      EvalRel fl (evaluate (body, call_env args ss (dec_clock s)))
        (evaluate (body, call_env args ss (dec_clock t))) := by
    apply ih1
    · exact Nat.sub_lt (by omega) (by omega)
    · exact h.dec.call args ss
  have pushed (env : spt v) (b : Prop) (args : List v) (ss : Option Nat)
      (body : dataLang.prog) (hc : ¬s.clock = 0) :
      EvalRel fl (evaluate (body, call_env args ss (push_env env b (dec_clock s))))
        (evaluate (body, call_env args ss (push_env env b (dec_clock t)))) := by
    apply ih1
    · simpa only [call_env, evaluateAux_push_env_clock, dec_clock] using
        (Nat.sub_lt (by omega : 0 < s.clock) (by omega : 0 < 1))
    · exact (h.dec.push env b).call args ss
  cases c with
  | Skip => simpa only [evaluate] using (show EvalRel fl (none, s) (none, t) from ⟨rfl, h⟩)
  | Move dest src =>
    simp only [evaluate, h.locals]
    cases get_var src s.locals with
    | none => exact ⟨rfl, h⟩
    | some q => exact ⟨rfl, h.set_var dest q⟩
  | Assign dest op args names =>
    simp only [evaluate, h.locals]
    split
    · exact ⟨rfl, h⟩
    · cases get_vars args s.locals with
      | none => exact ⟨rfl, h⟩
      | some vs =>
        dsimp only
        have hcut := h.cut names
        generalize cut_state_opt names s = cs at hcut ⊢
        generalize cut_state_opt names t = ct at hcut ⊢
        cases hcut with
        | none => exact ⟨rfl, h⟩
        | some hc =>
          dsimp only
          have happ := hc.app op vs
          generalize do_app op vs _ = rs at happ ⊢
          generalize do_app op vs _ = rt at happ ⊢
          cases happ with
          | err e => exact ⟨rfl, (hc.install op).flush True⟩
          | val ha => exact ⟨rfl, (ha.install op).set_var dest _⟩
  | Tick =>
    simp only [evaluate, h.clock]
    split
    · exact ⟨rfl, h.flush True⟩
    · exact ⟨rfl, h.dec⟩
  | MakeSpace k names =>
    simp only [evaluate, h.locals]
    cases cut_env names s.locals with
    | none => exact ⟨rfl, h⟩
    | some env => exact ⟨rfl, (h.with_locals env).add_space k⟩
  | Raise n =>
    simp only [evaluate, h.locals]
    cases get_var n s.locals with
    | none => exact ⟨rfl, h⟩
    | some q =>
      dsimp only
      have hjump := h.jump
      generalize jump_exc s = js at hjump ⊢
      generalize jump_exc t = jt at hjump ⊢
      cases hjump with
      | none => exact ⟨rfl, h⟩
      | some hj => exact ⟨rfl, hj⟩
  | Return ns =>
    simp only [evaluate, h.locals]
    cases get_vars ns s.locals with
    | none => exact ⟨rfl, h⟩
    | some vs => exact ⟨rfl, h.flush False⟩
  | Seq c1 c2 =>
    simp only [evaluate, evaluateAux_fix_clock]
    obtain ⟨rr, s1, t1, es, et, hr⟩ := (ih2 c1 s t (Nat.le_refl _)
      (by simp only [dataLang.prog.Seq.sizeOf_spec]; omega) h).decompose
    rw [es, et]
    split
    · apply ih2 c2 s1 t1
      · have hc := evaluateAux_clock c1 s
        simpa only [es] using hc
      · simp only [dataLang.prog.Seq.sizeOf_spec]; omega
      · exact hr
    · exact ⟨rfl, hr⟩
  | If n c1 c2 =>
    simp only [evaluate, h.locals]
    cases get_var n s.locals with
    | none => exact ⟨rfl, h⟩
    | some q =>
      dsimp only
      split
      · exact ih2 c1 s t (Nat.le_refl _) (by simp only [dataLang.prog.If.sizeOf_spec]; omega) h
      · split
        · exact ih2 c2 s t (Nat.le_refl _) (by simp only [dataLang.prog.If.sizeOf_spec]; omega) h
        · exact ⟨rfl, h⟩
  | Force ret loc src =>
    simp only [evaluate, evaluateAux_fix_clock, h.locals, h.refs, h.code, h.frames, h.clock]
    cases get_var src s.locals with
    | none => exact ⟨rfl, h⟩
    | some thunk =>
      dsimp only
      cases dest_thunk thunk s.refs with
      | IsThunk mode q =>
        cases mode with
        | Evaluated =>
          dsimp only
          cases ret with
          | none => exact ⟨rfl, h.flush False⟩
          | some ret =>
            obtain ⟨dest, names⟩ := ret
            dsimp only
            cases cut_env names s.locals with
            | none => exact ⟨rfl, h⟩
            | some env =>
              refine ⟨rfl, ?_⟩
              simpa only [set_var, h.frames, h.refs, h.clock, h.code] using
                (h.with_locals env).set_var dest q
        | NotEvaluated =>
          dsimp only
          cases find_code (some loc) [thunk, q] s.code s.stack_frame_sizes with
          | none => exact ⟨rfl, h⟩
          | some found =>
            obtain ⟨args, body, ss⟩ := found
            dsimp only
            cases ret with
            | none =>
              dsimp only
              split
              · refine ⟨rfl, ?_⟩
                simpa only [h.frames, h.refs, h.clock, h.code] using h.clear
              next hc =>
                obtain ⟨rr, s2, t2, es, et, hr⟩ := (tail args ss body hc).decompose
                rw [es, et]
                cases rr <;> exact ⟨rfl, hr⟩
            | some ret =>
              obtain ⟨dest, names⟩ := ret
              dsimp only
              cases cut_env names s.locals with
              | none => exact ⟨rfl, h⟩
              | some env =>
                dsimp only
                split
                · exact ⟨rfl, ((h.dec.push env False).call args ss).clear⟩
                next hc =>
                  obtain ⟨rr, s2, t2, es, et, hr⟩ := (pushed env False args ss body hc).decompose
                  have fs := evaluateAux_fix_clock body (call_env args ss (push_env env False (dec_clock s)))
                  have ft := evaluateAux_fix_clock body (call_env args ss (push_env env False (dec_clock t)))
                  rw [es] at fs
                  rw [et] at ft
                  rw [es, et, fs, ft]
                  cases rr with
                  | none => exact ⟨rfl, hr⟩
                  | some res =>
                    cases res with
                    | Rerr e => exact ⟨rfl, hr⟩
                    | Rval xs =>
                      try dsimp only
                      split
                      · have hpop := hr.pop
                        generalize pop_env s2 = ps at hpop ⊢
                        generalize pop_env t2 = pt at hpop ⊢
                        cases hpop with
                        | none => exact ⟨rfl, hr⟩
                        | some hp => exact ⟨rfl, hp.set_var dest (HD xs)⟩
                      · exact ⟨rfl, hr⟩
      | _ => exact ⟨rfl, h⟩
  | Call ret dest args handler =>
    simp only [evaluate, evaluateAux_fix_clock, h.locals, h.code, h.frames, h.clock]
    cases get_vars args s.locals with
    | none => exact ⟨rfl, h⟩
    | some vs =>
      dsimp only
      cases find_code dest vs s.code s.stack_frame_sizes with
      | none => exact ⟨rfl, h⟩
      | some found =>
        obtain ⟨args1, body, ss⟩ := found
        dsimp only
        cases ret with
        | none =>
          dsimp only
          split
          · split
            · exact ⟨rfl, h.flush True⟩
            next hc =>
              obtain ⟨rr, s2, t2, es, et, hr⟩ := (tail args1 ss body hc).decompose
              rw [es, et]
              cases rr <;> exact ⟨rfl, hr⟩
          · exact ⟨rfl, h⟩
        | some ret =>
          obtain ⟨ns, names⟩ := ret
          dsimp only
          split
          · exact ⟨rfl, h⟩
          · cases cut_env names s.locals with
            | none => exact ⟨rfl, h⟩
            | some env =>
              dsimp only
              split
              · exact ⟨rfl, ((h.dec.push env (IS_SOME handler)).call args1 ss).clear⟩
              next hc =>
                obtain ⟨rr, s2, t2, es, et, hr⟩ := (pushed env (IS_SOME handler) args1 ss body hc).decompose
                have fs := evaluateAux_fix_clock body (call_env args1 ss (push_env env (IS_SOME handler) (dec_clock s)))
                have ft := evaluateAux_fix_clock body (call_env args1 ss (push_env env (IS_SOME handler) (dec_clock t)))
                rw [es] at fs
                rw [et] at ft
                rw [es, et, fs, ft]
                cases rr with
                | none => exact ⟨rfl, hr⟩
                | some res =>
                  cases res with
                  | Rval xs =>
                    try dsimp only
                    split
                    · have hpop := hr.pop
                      generalize pop_env s2 = ps at hpop ⊢
                      generalize pop_env t2 = pt at hpop ⊢
                      cases hpop with
                      | none => exact ⟨rfl, hr⟩
                      | some hp => exact ⟨rfl, hp.set_vars ns xs⟩
                    · exact ⟨rfl, hr⟩
                  | Rerr err =>
                    cases err with
                    | Rabort a => exact ⟨rfl, hr⟩
                    | Rraise q =>
                      cases handler with
                      | none => exact ⟨rfl, hr⟩
                      | some hand =>
                        obtain ⟨n, body'⟩ := hand
                        dsimp only
                        apply ih1 body' (set_var n q s2) (set_var n q t2)
                        · have hclk := evaluateAux_clock body
                            (call_env args1 ss (push_env env (IS_SOME (some (n, body'))) (dec_clock s)))
                          rw [es] at hclk
                          simp only [call_env, evaluateAux_push_env_clock, dec_clock, set_var] at hclk ⊢
                          omega
                        · exact hr.set_var n q

end Aux.M17PartO
