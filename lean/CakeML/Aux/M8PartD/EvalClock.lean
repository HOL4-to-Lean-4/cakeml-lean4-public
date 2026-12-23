import CakeML.Compiler.Backend.Semantics.EvalSem

/-! Extra clock does not change a run of `evalSem.evaluate` that does not time out. -/

noncomputable section
open Classical
namespace Aux.M8PartD
open HOL misc ast «namespace» ffi fpSem mlstring evalSem
open semanticPrimitives hiding state declare_env do_eval do_eval_init reset_env_generation
open evaluate (list_result)
set_option maxHeartbeats 4000000

/-- Add `k` to the clock. -/
def addc {φ : Type} (s : evalSem.state φ) (k : Nat) : evalSem.state φ := { s with clock := s.clock + k }

theorem addc_dec {φ : Type} (s : evalSem.state φ) (k : Nat) (h : s.clock ≠ 0) :
    dec_clock (addc s k) = addc (dec_clock s) k := by
  simp only [dec_clock, addc]
  congr 1
  omega

theorem addc_clock {φ : Type} (s : evalSem.state φ) (k : Nat) (h : s.clock ≠ 0) :
    ¬ (addc s k).clock = 0 := by
  simp only [addc]; omega

theorem addc_do_eval_res {φ : Type} (vs : List v) (s : evalSem.state φ) (k : Nat) :
    do_eval_res vs (addc s k) = (addc (do_eval_res vs s).1 k, (do_eval_res vs s).2) := by
  unfold do_eval_res
  simp only [show (addc s k).eval_state = s.eval_state from rfl]
  rcases do_eval vs s.eval_state with _ | ⟨env, ds, es⟩
  · rcases s.eval_state with _ | _ | _ | _ | _ <;> try rfl
    rename_i r
    simp only
    rcases do_eval_run vs r with _ | _ | ⟨env, ds, r'⟩ <;> rfl
  · rfl

theorem eval_addc {φ : Type} [Nonempty φ] :
    (∀ (st : evalSem.state φ) (env : sem_env v) es,
      (evaluate st env es).2 ≠ Rerr (Rabort Rtimeout_error) → ∀ k,
      evaluate (addc st k) env es = (addc (evaluate st env es).1 k, (evaluate st env es).2)) ∧
    (∀ (st : evalSem.state φ) (env : sem_env v) x pes err,
      (evaluate_match st env x pes err).2 ≠ Rerr (Rabort Rtimeout_error) → ∀ k,
      evaluate_match (addc st k) env x pes err =
        (addc (evaluate_match st env x pes err).1 k, (evaluate_match st env x pes err).2)) ∧
    (∀ (st : evalSem.state φ) (env : sem_env v) ds,
      (evaluate_decs st env ds).2 ≠ Rerr (Rabort Rtimeout_error) → ∀ k,
      evaluate_decs (addc st k) env ds =
        (addc (evaluate_decs st env ds).1 k, (evaluate_decs st env ds).2)) := by
  obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20⟩ :=
    @evalSem.evaluate_def φ _
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩ := @evalSem.evaluate_decs_def φ _
  apply full_evaluate_ind
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro st env _ k; simp only [c1]
  · intro st env e1 e2 es ⟨i2, i1⟩ hn k
    simp only [c2] at hn ⊢
    rcases he : evaluate st env [e1] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · rw [i1 (by simp) k]
      have i2 := i2 _ _ _ ⟨he, rfl⟩
      simp only
      rcases he2 : evaluate st1 env (e2 :: es) with ⟨st2, v2 | er⟩ <;> simp only [he2] at i2 hn ⊢
      · rw [i2 (by simp) k]
      · rw [i2 hn k]
    · rw [i1 hn k]
  · intro st env l _ k; simp only [c3]
  · intro st env e i1 hn k
    simp only [c4] at hn ⊢
    rcases he : evaluate st env [e] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · rw [i1 (by simp) k]
    · rw [i1 hn k]
  · intro st env e pes ⟨i2, i1⟩ hn k
    simp only [c5] at hn ⊢
    rcases he : evaluate st env [e] with ⟨st1, v1 | (x | a)⟩ <;> simp only [he] at i1 hn ⊢
    · rw [i1 (by simp) k]
    · rw [i1 (by simp) k]
      simp only [show (addc st1 k).refs = st1.refs from rfl]
      by_cases hc : can_pmatch_all env.c st1.refs (MAP Prod.fst pes) x
      · simp only [hc, if_true] at hn ⊢
        exact i2 _ _ _ _ ⟨he, rfl, rfl, hc⟩ hn k
      · simp only [hc, if_false] at hn ⊢
    · rw [i1 hn k]
  · intro st env cn es i1 hn k
    simp only [c6] at hn ⊢
    by_cases hc : do_con_check env.c cn (LENGTH es)
    · have i1 := i1 hc
      simp only [hc, if_true] at hn ⊢
      rcases he : evaluate st env (REVERSE es) with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
      · rw [i1 (by simp) k]
        simp only
        split <;> rfl
      · rw [i1 hn k]
    · simp only [hc, if_false]
  · intro st env n _ k
    simp only [c7]; split <;> rfl
  · intro st env x e _ k; simp only [c8]
  · intro st env op es ⟨i2, i3, i4, i1⟩ hn k
    simp only [c9] at hn ⊢
    rcases he : evaluate st env (REVERSE es) with ⟨st1, vs | er⟩ <;> simp only [he] at i1 hn ⊢
    · rw [i1 (by simp) k]
      simp only [show (addc st1 k).refs = st1.refs from rfl, show (addc st1 k).ffi = st1.ffi from rfl,
        show (addc st1 k).eval_state = st1.eval_state from rfl,
        show (addc st1 k).ptr_eq_oracle = st1.ptr_eq_oracle from rfl]
      by_cases h1 : op = Opapp
      · simp only [h1, if_true] at hn ⊢
        rcases ha : do_opapp (REVERSE vs) with _ | ⟨env', e⟩ <;> simp only [ha] at hn ⊢
        by_cases hc : st1.clock = 0
        · simp [hc] at hn
        · simp only [hc, if_false, addc_clock _ _ hc, addc_dec _ _ hc] at hn ⊢
          exact i2 _ _ _ _ _ _ ⟨he, rfl, h1, ha, rfl, hc⟩ hn k
      simp only [h1, if_false] at hn ⊢
      by_cases h2 : op = ThunkOp ForceThunk
      · simp only [h2, if_true] at hn ⊢
        rcases ht : dest_thunk (REVERSE vs) st1.refs with _ | _ | ⟨m, x⟩ <;>
          simp only [ht] at hn ⊢
        cases m <;> simp only at hn ⊢
        rcases ha : do_opapp [x, Conv none []] with _ | ⟨env', e⟩ <;> simp only [ha] at hn ⊢
        by_cases hc : st1.clock = 0
        · simp [hc] at hn
        · simp only [hc, if_false, addc_clock _ _ hc, addc_dec _ _ hc] at hn ⊢
          have i4 := i4 _ _ _ _ _ _ _ _ ⟨he, rfl, h1, h2, ht, rfl, ha, rfl, hc⟩
          rcases he2 : evaluate (dec_clock st1) env' [e] with ⟨st2, v2 | er⟩ <;>
            simp only [he2] at i4 hn ⊢
          · rw [i4 (by simp) k]
            simp only [show (addc st2 k).refs = st2.refs from rfl]
            split <;> rfl
          · rw [i4 hn k]
      simp only [h2, if_false] at hn ⊢
      by_cases h3 : op = Eval
      · simp only [h3, if_true] at hn ⊢
        rcases hi : do_eval_init (REVERSE vs) st1.eval_state (itself.the_value : itself φ) with _ | es' <;>
          simp only [hi] at hn ⊢
        · rcases hf : do_eval_fail (REVERSE vs) st1.eval_state with _ | x <;> simp only [hf] at hn ⊢
          · rw [addc_do_eval_res]
            rcases hd : do_eval_res (REVERSE vs) st1 with ⟨st2, ⟨env1, ds⟩ | er⟩ <;>
              simp only [hd] at hn ⊢
            by_cases hc : st2.clock = 0
            · simp [hc] at hn
            · simp only [hc, if_false, addc_clock _ _ hc, addc_dec _ _ hc] at hn ⊢
              have i3 := i3 _ _ _ _ _ _ _ _ ⟨he, rfl, h1, h2, h3, hi, hf, hd, rfl, rfl, hc⟩
              rcases he2 : evaluate_decs (dec_clock st2) env1 ds with ⟨st3, v2 | (x | a)⟩ <;>
                simp only [he2] at i3 hn ⊢
              · rw [i3 (by simp) k]
                simp only [show (addc st3 k).eval_state = st3.eval_state from rfl]
                split <;> rfl
              · rw [i3 (by simp) k]
                rfl
              · rw [i3 (by simpa using hn) k]
          · rfl
        · rfl
      simp only [h3, if_false] at hn ⊢
      by_cases h4 : op = PtrEq
      · simp only [h4, if_true] at hn ⊢
        rcases hr : REVERSE vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp only
        split <;> rfl
      simp only [h4, if_false] at hn ⊢
      split <;> rfl
    · rw [i1 hn k]
  · intro st env lop e1 e2 ⟨i2, i1⟩ hn k
    simp only [c10] at hn ⊢
    rcases he : evaluate st env [e1] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · rw [i1 (by simp) k]
      rcases hl : do_log lop (HD v1) e2 with _ | ⟨e⟩ | ⟨x⟩ <;> simp only [hl] at hn ⊢
      exact i2 _ _ _ _ _ ⟨he, rfl, hl, rfl⟩ hn k
    · rw [i1 hn k]
  · intro st env e1 e2 e3 ⟨i2, i1⟩ hn k
    simp only [c11] at hn ⊢
    rcases he : evaluate st env [e1] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · rw [i1 (by simp) k]
      rcases hl : do_if (HD v1) e2 e3 with _ | e <;> simp only [hl] at hn ⊢
      exact i2 _ _ _ _ ⟨he, rfl, hl⟩ hn k
    · rw [i1 hn k]
  · intro st env e pes ⟨i2, i1⟩ hn k
    simp only [c12] at hn ⊢
    rcases he : evaluate st env [e] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · rw [i1 (by simp) k]
      simp only [show (addc st1 k).refs = st1.refs from rfl]
      by_cases hc : can_pmatch_all env.c st1.refs (MAP Prod.fst pes) (HD v1)
      · simp only [hc, if_true] at hn ⊢
        exact i2 _ _ _ ⟨he, rfl, hc⟩ hn k
      · simp only [hc, if_false]
    · rw [i1 hn k]
  · intro st env xo e1 e2 ⟨i2, i1⟩ hn k
    simp only [c13] at hn ⊢
    rcases he : evaluate st env [e1] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · rw [i1 (by simp) k]
      exact i2 _ _ _ ⟨he, rfl⟩ hn k
    · rw [i1 hn k]
  · intro st env funs e i1 hn k
    simp only [c14] at hn ⊢
    by_cases hc : ALL_DISTINCT (MAP (fun (x,_,_) => x) funs)
    · simp only [hc, if_true] at hn ⊢
      exact i1 hc hn k
    · simp only [hc, if_false]
  · intro st env e t i1 hn k
    simp only [c15] at hn ⊢; exact i1 hn k
  · intro st env e l i1 hn k
    simp only [c16] at hn ⊢; exact i1 hn k
  · intro st env path e i1 hn k
    simp only [c17] at hn ⊢
    rcases ho : open_dec_env path env with _ | o <;> simp only [ho] at hn ⊢
    exact i1 _ ho hn k
  · intro st env e sa i1 hn k
    simp only [c18] at hn ⊢
    rcases he : evaluate st env [e] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · rw [i1 (by simp) k]
      simp only
      split <;> rfl
    · rw [i1 hn k]
  · intro st env x err _ k; simp only [c19]
  · intro st env x p e pes err ⟨i1, i2⟩ hn k
    simp only [c20, show (addc st k).refs = st.refs from rfl] at hn ⊢
    by_cases hc : ALL_DISTINCT (pat_bindings p)
    · simp only [hc, if_true] at hn ⊢
      rcases hp : pmatch env.c st.refs p x [] with _ | _ | m <;> simp only [hp] at hn ⊢
      · exact i2 ⟨hc, hp⟩ hn k
      · exact i1 _ ⟨hc, hp⟩ hn k
    · simp only [hc, if_false]
  · intro st env _ k; simp only [d1]
  · intro st env x1 x2 ds ⟨i2, i1⟩ hn k
    simp only [d2] at hn ⊢
    rcases he : evaluate_decs st env [x1] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · rw [i1 (by simp) k]
      have i2 := i2 _ _ _ ⟨he, rfl⟩
      simp only
      rw [i2 (by
        intro q; rw [q] at hn; exact hn rfl) k]
    · rw [i1 hn k]
  · intro st env locs p e i1 hn k
    simp only [d3] at hn ⊢
    by_cases hc : ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e
    · have i1 := i1 hc
      simp only [hc, and_self, if_true] at hn ⊢
      rcases he : evaluate st env [e] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
      · rw [i1 (by simp) k]
        rfl
      · rw [i1 (by simpa using hn) k]
    · simp only [hc, if_false]
  · intro st env locs funs _ k; simp only [d4]
  · intro st env locs tds _ k
    simp only [d5]
    split <;> rfl
  · intro st env locs tvs tn t _ k; simp only [d6]
  · intro st env n _ k
    simp only [d7, show (addc st k).eval_state = st.eval_state from rfl]
    split <;> rfl
  · intro st env locs cn ts _ k; simp only [d8]; rfl
  · intro st env locs path _ k
    simp only [d9]; split <;> rfl
  · intro st env mn ds i1 hn k
    simp only [d10] at hn ⊢
    rw [i1 (by
      intro q; rw [q] at hn; exact hn rfl) k]
  · intro st env lds ds ⟨i2, i1⟩ hn k
    simp only [d11] at hn ⊢
    rcases he : evaluate_decs st env lds with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · rw [i1 (by simp) k]
      exact i2 _ _ _ ⟨he, rfl⟩ hn k
    · rw [i1 hn k]

end Aux.M8PartD
