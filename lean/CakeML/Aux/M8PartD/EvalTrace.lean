import CakeML.Aux.M8PartD.EvalClock
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Proofs.SemanticsProps
noncomputable section
open Classical
namespace Aux.M8PartD
open HOL misc ast «namespace» ffi fpSem mlstring evalSem
open semanticPrimitives hiding state declare_env do_eval do_eval_init reset_env_generation
open evaluate (list_result)
set_option maxHeartbeats 4000000
open evaluateProps.Aux (isPREFIX_refl isPREFIX_trans)

theorem ffiResD {φ : Type} (vs) (st : evalSem.state φ) :
    (do_eval_res vs st).1.ffi = st.ffi := by
  unfold do_eval_res
  repeat' split
  all_goals rfl

/-- Evaluation only appends to the initial I/O trace. -/
theorem runPrefixD {φ : Type} [Nonempty φ] :
    (∀ (st : evalSem.state φ) (env : sem_env v) es, isPREFIX st.ffi.io_events (evaluate st env es).1.ffi.io_events) ∧
    (∀ (st : evalSem.state φ) (env : sem_env v) x ps err, isPREFIX st.ffi.io_events (evaluate_match st env x ps err).1.ffi.io_events) ∧
    (∀ (st : evalSem.state φ) (env : sem_env v) ds, isPREFIX st.ffi.io_events (evaluate_decs st env ds).1.ffi.io_events) := by
  obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20⟩ :=
    @evalSem.evaluate_def φ _
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩ := @evalSem.evaluate_decs_def φ _
  apply full_evaluate_ind
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro st env
    rw [c1]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env e1 e2 es ⟨i2, i1⟩
    rw [c2]
    rcases he : evaluate st env [e1] with ⟨m,vs | err⟩ <;>
      simp only [he] at i1 ⊢ <;> try exact i1
    apply isPREFIX_trans i1

    have g := i2 _ _ _ ⟨he,rfl⟩
    split <;> rename_i l <;> rw [l] at g <;> exact g
  · intro st env l
    rw [c3]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env e i1
    rw [c4]
    rcases he : evaluate st env [e] with ⟨m,vs | err⟩ <;>
      simp only [he] at i1 ⊢ <;> try exact i1
    repeat' split
    all_goals try exact i1
  · intro st env e pes ⟨i2, i1⟩
    rw [c5]
    rcases he : evaluate st env [e] with ⟨m,vs | (x | err)⟩ <;>
      simp only [he] at i1 ⊢ <;> try exact i1
    apply isPREFIX_trans i1
    repeat' split
    all_goals try exact isPREFIX_refl _
    exact i2 _ _ _ _ ⟨he,rfl,rfl,by assumption⟩
  · intro st env cn es i1
    rw [c6]
    split <;> try exact isPREFIX_refl _
    specialize i1 (by assumption)
    rcases he : evaluate st env (REVERSE es) with ⟨m,vs | err⟩ <;>
      simp only [he] at i1 ⊢ <;> try exact i1
    repeat' split
    all_goals try exact i1
  · intro st env n
    rw [c7]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env x e
    rw [c8]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env op es ⟨i2, i3, i4, i1⟩
    rw [c9]
    rcases he : evaluate st env (REVERSE es) with ⟨m,vs | err⟩ <;>
      simp only [he] at i1 ⊢ <;> try exact i1
    apply isPREFIX_trans i1
    split
    · split <;> try exact isPREFIX_refl _
      split <;> try exact isPREFIX_refl _
      exact i2 _ _ _ _ _ _ ⟨he,rfl,by assumption,by assumption,rfl,by assumption⟩
    split
    · split <;> try exact isPREFIX_refl _
      split <;> try exact isPREFIX_refl _
      split <;> try exact isPREFIX_refl _
      have k := i4 _ _ _ _ _ _ _ _ ⟨he,rfl,by assumption,by assumption,by assumption,rfl,by assumption,rfl,by assumption⟩
      split <;> rename_i g <;> rw [g] at k <;> try exact k
      split <;> exact k
    split
    · split <;> try exact isPREFIX_refl _
      split <;> try exact isPREFIX_refl _
      have same := ffiResD (REVERSE vs) m
      split <;> rename_i hd <;> rw [hd] at same <;> simp only at same
      · split
        · rw [same]; exact isPREFIX_refl _
        have k := i3 _ _ _ _ _ _ _ _ ⟨he,rfl,by assumption,by assumption,by assumption,
          by assumption,by assumption,hd,rfl,rfl,by assumption⟩
        rw [← same]
        split <;> rename_i g <;> rw [g] at k <;> try exact k
        split <;> exact k
      · rw [← same]; exact isPREFIX_refl _
    split
    · repeat' split
      all_goals exact isPREFIX_refl _
    split
    · exact isPREFIX_refl _
    · rename_i g; exact (evaluateProps.do_app_io_events_mono _ _ _ _ _ _ _ g).1
  · intro st env lop e1 e2 ⟨i2, i1⟩
    rw [c10]
    rcases he : evaluate st env [e1] with ⟨m,vs | err⟩ <;>
      simp only [he] at i1 ⊢ <;> try exact i1
    apply isPREFIX_trans i1
    repeat' split
    all_goals try exact isPREFIX_refl _
    exact i2 _ _ _ _ _ ⟨he,rfl,by assumption,rfl⟩
  · intro st env e1 e2 e3 ⟨i2, i1⟩
    rw [c11]
    rcases he : evaluate st env [e1] with ⟨m,vs | err⟩ <;>
      simp only [he] at i1 ⊢ <;> try exact i1
    apply isPREFIX_trans i1
    repeat' split
    all_goals try exact isPREFIX_refl _
    exact i2 _ _ _ _ ⟨he,rfl,by assumption⟩
  · intro st env e pes ⟨i2, i1⟩
    rw [c12]
    rcases he : evaluate st env [e] with ⟨m,vs | err⟩ <;>
      simp only [he] at i1 ⊢ <;> try exact i1
    apply isPREFIX_trans i1
    repeat' split
    all_goals try exact isPREFIX_refl _
    exact i2 _ _ _ ⟨he,rfl,by assumption⟩
  · intro st env xo e1 e2 ⟨i2, i1⟩
    rw [c13]
    rcases he : evaluate st env [e1] with ⟨m,vs | err⟩ <;>
      simp only [he] at i1 ⊢ <;> try exact i1
    apply isPREFIX_trans i1

    exact i2 _ _ _ ⟨he,rfl⟩
  · intro st env funs e i1
    rw [c14]
    repeat' split
    all_goals try exact isPREFIX_refl _
    exact i1 (by assumption)
  · intro st env e t i1
    rw [c15]
    exact i1
  · intro st env e l i1
    rw [c16]
    exact i1
  · intro st env path e i1
    rw [c17]
    repeat' split
    all_goals try exact isPREFIX_refl _
    exact i1 _ (by assumption)
  · intro st env e sa i1
    rw [c18]
    rcases he : evaluate st env [e] with ⟨m,vs | err⟩ <;>
      simp only [he] at i1 ⊢ <;> try exact i1
    repeat' split
    all_goals try exact i1
  · intro st env x err
    rw [c19]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env x p e pes err ⟨i1, i2⟩
    rw [c20]
    repeat' split
    all_goals try exact isPREFIX_refl _
    · exact i2 ⟨by assumption,by assumption⟩
    · exact i1 _ ⟨by assumption,by assumption⟩
  · intro st env
    rw [d1]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env x1 x2 ds ⟨i2, i1⟩
    rw [d2]
    rcases he : evaluate_decs st env [x1] with ⟨m,vs | err⟩ <;>
      simp only [he] at i1 ⊢ <;> try exact i1
    apply isPREFIX_trans i1

    exact i2 _ _ _ ⟨he,rfl⟩
  · intro st env locs p e i1
    rw [d3]
    split <;> try exact isPREFIX_refl _
    specialize i1 (by assumption)
    rcases he : evaluate st env [e] with ⟨m,vs | err⟩ <;>
      simp only [he] at i1 ⊢ <;> try exact i1
    repeat' split
    all_goals try exact i1
  · intro st env locs funs
    rw [d4]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env locs tds
    rw [d5]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env locs tvs tn t
    rw [d6]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env n
    rw [d7]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env locs cn ts
    rw [d8]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env locs path
    rw [d9]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env mn ds i1
    rw [d10]
    exact i1
  · intro st env lds ds ⟨i2, i1⟩
    rw [d11]
    rcases he : evaluate_decs st env lds with ⟨m,vs | err⟩ <;>
      simp only [he] at i1 ⊢ <;> try exact i1
    apply isPREFIX_trans i1

    exact i2 _ _ _ ⟨he,rfl⟩

/-- An extended clock preserves all events observed before the shorter run stopped. -/
theorem morePrefixD {φ : Type} [Nonempty φ] :
    (∀ (st : evalSem.state φ) (env : sem_env v) es, ∀ k, isPREFIX (evaluate st env es).1.ffi.io_events (evaluate (addc st k) env es).1.ffi.io_events) ∧
    (∀ (st : evalSem.state φ) (env : sem_env v) x ps err, ∀ k, isPREFIX (evaluate_match st env x ps err).1.ffi.io_events (evaluate_match (addc st k) env x ps err).1.ffi.io_events) ∧
    (∀ (st : evalSem.state φ) (env : sem_env v) ds, ∀ k, isPREFIX (evaluate_decs st env ds).1.ffi.io_events (evaluate_decs (addc st k) env ds).1.ffi.io_events) := by
  obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20⟩ :=
    @evalSem.evaluate_def φ _
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩ := @evalSem.evaluate_decs_def φ _
  apply full_evaluate_ind
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro st env k
    simp only [c1]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env e1 e2 es ⟨i2, i1⟩ k
    simp only [c2]
    specialize i1 k
    rcases he : evaluate st env [e1] with ⟨u,vs | err⟩ <;> simp only [he] at i1 ⊢
    · have eq := eval_addc.1 st env [e1] (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq]
      have q := i2 _ _ _ ⟨he,rfl⟩ k
      split <;> rename_i g <;> rw [g] at q <;> split <;> rename_i l <;> rw [l] at q <;> exact q
    · apply isPREFIX_trans i1
      rcases he' : evaluate (addc st k) env [e1] with ⟨m,vs | err'⟩ <;> simp only
      · have q := runPrefixD.1 m env (e2::es)
        split <;> rename_i g <;> rw [g] at q <;> exact q
      · exact isPREFIX_refl _
  · intro st env l k
    simp only [c3]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env e i1 k
    simp only [c4]
    specialize i1 k
    rcases he : evaluate st env [e] with ⟨u,vs | err⟩ <;> simp only [he] at i1 ⊢
    · have eq := eval_addc.1 st env [e] (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq]
      repeat' split
      all_goals exact isPREFIX_refl _
    · apply isPREFIX_trans i1
      rcases he' : evaluate (addc st k) env [e] with ⟨m,vs | err'⟩ <;> simp only
      all_goals repeat' split
      all_goals exact isPREFIX_refl _
  · intro st env e pes ⟨i2, i1⟩ k
    simp only [c5]
    specialize i1 k
    rcases he : evaluate st env [e] with ⟨u,vs | (x | err)⟩ <;> simp only [he] at i1 ⊢
    · have eq := eval_addc.1 st env [e] (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq]
      exact isPREFIX_refl _
    · have eq := eval_addc.1 st env [e] (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq,show (addc u k).refs = u.refs from rfl]
      split
      · exact i2 _ _ _ _ ⟨he,rfl,rfl,by assumption⟩ k
      · exact isPREFIX_refl _
    · apply isPREFIX_trans i1
      rcases he' : evaluate (addc st k) env [e] with ⟨m,vs | (w | err')⟩ <;> simp only
      all_goals repeat' split
      all_goals first | exact isPREFIX_refl _ | exact runPrefixD.2.1 m _ _ _ _
  · intro st env cn es i1 k
    simp only [c6]
    split <;> try exact isPREFIX_refl _
    specialize i1 (by assumption)
    specialize i1 k
    rcases he : evaluate st env (REVERSE es) with ⟨u,vs | err⟩ <;> simp only [he] at i1 ⊢
    · have eq := eval_addc.1 st env (REVERSE es) (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq]
      repeat' split
      all_goals exact isPREFIX_refl _
    · apply isPREFIX_trans i1
      rcases he' : evaluate (addc st k) env (REVERSE es) with ⟨m,vs | err'⟩ <;> simp only
      all_goals repeat' split
      all_goals exact isPREFIX_refl _
  · intro st env n k
    simp only [c7]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env x e k
    simp only [c8]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env op es ⟨i2, i3, i4, i1⟩ k
    simp only [c9]
    specialize i1 k
    rcases he : evaluate st env (REVERSE es) with ⟨u,vs | err⟩ <;> simp only [he] at i1 ⊢
    · have eq := eval_addc.1 st env (REVERSE es) (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq,show (addc u k).refs = u.refs from rfl]
      simp only [show (addc u k).ffi = u.ffi from rfl,show (addc u k).eval_state = u.eval_state from rfl,
        show (addc u k).ptr_eq_oracle = u.ptr_eq_oracle from rfl]
      split
      · split <;> try exact isPREFIX_refl _
        split
        · split <;> first | exact isPREFIX_refl _ | exact runPrefixD.1 (dec_clock (addc u k)) _ _
        · rename_i hc
          rw [if_neg (addc_clock _ _ hc),addc_dec _ _ hc]
          exact i2 _ _ _ _ _ _ ⟨he,rfl,by assumption,by assumption,rfl,hc⟩ k
      split
      · split <;> try exact isPREFIX_refl _
        split <;> try exact isPREFIX_refl _
        split
        · split <;> try exact isPREFIX_refl _
          rename_i a e g _ _
          have q := runPrefixD.1 (dec_clock (addc u k)) a [e]
          split <;> rename_i l <;> rw [l] at q <;> try exact q
          split <;> exact q
        · rename_i hc
          rw [if_neg (addc_clock _ _ hc),addc_dec _ _ hc]
          have q := i4 _ _ _ _ _ _ _ _ ⟨he,rfl,by assumption,by assumption,by assumption,rfl,by assumption,rfl,hc⟩ k
          split <;> rename_i g <;> rw [g] at q
          all_goals repeat' first | exact q | split <;> rename_i l <;> try rw [l] at q
      split
      · split <;> try exact isPREFIX_refl _
        split <;> try exact isPREFIX_refl _
        rw [addc_do_eval_res]
        rcases hd : do_eval_res (REVERSE vs) u with ⟨m,⟨a,ds⟩|err⟩ <;> simp only <;> try exact isPREFIX_refl _
        split
        · split <;> try exact isPREFIX_refl _
          have q := runPrefixD.2.2 (dec_clock (addc m k)) a ds
          split <;> rename_i l <;> rw [l] at q <;> try exact q
          split <;> exact q
        · rename_i hc
          rw [if_neg (addc_clock _ _ hc),addc_dec _ _ hc]
          have q := i3 _ _ _ _ _ _ _ _ ⟨he,rfl,by assumption,by assumption,by assumption,
            by assumption,by assumption,hd,rfl,rfl,hc⟩ k
          split <;> rename_i g <;> rw [g] at q
          all_goals repeat' first | exact q | split <;> rename_i l <;> try rw [l] at q
      repeat' split
      all_goals exact isPREFIX_refl _
    · apply isPREFIX_trans i1
      rcases he' : evaluate (addc st k) env (REVERSE es) with ⟨m,vs | err'⟩ <;> simp only
      ·
        split
        · split <;> try exact isPREFIX_refl _
          split <;> try exact isPREFIX_refl _
          exact runPrefixD.1 (dec_clock _) _ _
        split
        · split <;> try exact isPREFIX_refl _
          split <;> try exact isPREFIX_refl _
          split <;> try exact isPREFIX_refl _
          rename_i n a e g hc
          have k := runPrefixD.1 (dec_clock m) a [e]
          split <;> rename_i g <;> rw [g] at k <;> try exact k
          split <;> exact k
        split
        · split <;> try exact isPREFIX_refl _
          split <;> try exact isPREFIX_refl _
          have same := ffiResD (REVERSE vs) m
          split <;> rename_i hd <;> rw [hd] at same <;> simp only at same
          · split
            · rw [same]; exact isPREFIX_refl _
            rename_i n a ds hc
            have k := runPrefixD.2.2 (dec_clock n) a ds
            rw [← same]
            split <;> rename_i g <;> rw [g] at k <;> try exact k
            split <;> exact k
          · rw [← same]; exact isPREFIX_refl _
        split
        · repeat' split
          all_goals exact isPREFIX_refl _
        split
        · exact isPREFIX_refl _
        · rename_i g; exact (evaluateProps.do_app_io_events_mono _ _ _ _ _ _ _ g).1
      · exact isPREFIX_refl _
  · intro st env lop e1 e2 ⟨i2, i1⟩ k
    simp only [c10]
    specialize i1 k
    rcases he : evaluate st env [e1] with ⟨u,vs | err⟩ <;> simp only [he] at i1 ⊢
    · have eq := eval_addc.1 st env [e1] (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq]
      split <;> first | exact isPREFIX_refl _ | exact i2 _ _ _ _ _ ⟨he,rfl,by assumption,rfl⟩ k
    · apply isPREFIX_trans i1
      rcases he' : evaluate (addc st k) env [e1] with ⟨m,vs | err'⟩ <;> simp only
      all_goals repeat' split
      all_goals first | exact isPREFIX_refl _ | exact runPrefixD.1 m _ _
  · intro st env e1 e2 e3 ⟨i2, i1⟩ k
    simp only [c11]
    specialize i1 k
    rcases he : evaluate st env [e1] with ⟨u,vs | err⟩ <;> simp only [he] at i1 ⊢
    · have eq := eval_addc.1 st env [e1] (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq]
      split <;> first | exact isPREFIX_refl _ | exact i2 _ _ _ _ ⟨he,rfl,by assumption⟩ k
    · apply isPREFIX_trans i1
      rcases he' : evaluate (addc st k) env [e1] with ⟨m,vs | err'⟩ <;> simp only
      all_goals repeat' split
      all_goals first | exact isPREFIX_refl _ | exact runPrefixD.1 m _ _
  · intro st env e pes ⟨i2, i1⟩ k
    simp only [c12]
    specialize i1 k
    rcases he : evaluate st env [e] with ⟨u,vs | err⟩ <;> simp only [he] at i1 ⊢
    · have eq := eval_addc.1 st env [e] (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq,show (addc u k).refs = u.refs from rfl]
      split <;> first | exact isPREFIX_refl _ | exact i2 _ _ _ ⟨he,rfl,by assumption⟩ k
    · apply isPREFIX_trans i1
      rcases he' : evaluate (addc st k) env [e] with ⟨m,vs | err'⟩ <;> simp only
      all_goals repeat' split
      all_goals first | exact isPREFIX_refl _ | exact runPrefixD.2.1 m _ _ _ _
  · intro st env xo e1 e2 ⟨i2, i1⟩ k
    simp only [c13]
    specialize i1 k
    rcases he : evaluate st env [e1] with ⟨u,vs | err⟩ <;> simp only [he] at i1 ⊢
    · have eq := eval_addc.1 st env [e1] (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq]
      exact i2 _ _ _ ⟨he,rfl⟩ k
    · apply isPREFIX_trans i1
      rcases he' : evaluate (addc st k) env [e1] with ⟨m,vs | err'⟩ <;> simp only
      all_goals first | exact isPREFIX_refl _ | exact runPrefixD.1 m _ _
  · intro st env funs e i1 k
    simp only [c14]
    repeat' split
    all_goals try exact isPREFIX_refl _
    exact i1 (by assumption) k
  · intro st env e t i1 k
    simp only [c15]
    exact i1 k
  · intro st env e l i1 k
    simp only [c16]
    exact i1 k
  · intro st env path e i1 k
    simp only [c17]
    repeat' split
    all_goals try exact isPREFIX_refl _
    exact i1 _ (by assumption) k
  · intro st env e sa i1 k
    simp only [c18]
    specialize i1 k
    rcases he : evaluate st env [e] with ⟨u,vs | err⟩ <;> simp only [he] at i1 ⊢
    · have eq := eval_addc.1 st env [e] (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq]
      repeat' split
      all_goals exact isPREFIX_refl _
    · apply isPREFIX_trans i1
      rcases he' : evaluate (addc st k) env [e] with ⟨m,vs | err'⟩ <;> simp only
      all_goals repeat' split
      all_goals exact isPREFIX_refl _
  · intro st env x err k
    simp only [c19]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env x p e pes err ⟨i1, i2⟩ k
    simp only [c20, show (addc st k).refs = st.refs from rfl]
    repeat' split
    all_goals try exact isPREFIX_refl _
    · exact i2 ⟨by assumption,by assumption⟩ k
    · exact i1 _ ⟨by assumption,by assumption⟩ k
  · intro st env k
    simp only [d1]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env x1 x2 ds ⟨i2, i1⟩ k
    simp only [d2]
    specialize i1 k
    rcases he : evaluate_decs st env [x1] with ⟨u,vs | err⟩ <;> simp only [he] at i1 ⊢
    · have eq := eval_addc.2.2 st env [x1] (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq]
      exact i2 _ _ _ ⟨he,rfl⟩ k
    · apply isPREFIX_trans i1
      rcases he' : evaluate_decs (addc st k) env [x1] with ⟨m,vs | err'⟩ <;> simp only
      all_goals first | exact isPREFIX_refl _ | exact runPrefixD.2.2 m _ _
  · intro st env locs p e i1 k
    simp only [d3]
    split <;> try exact isPREFIX_refl _
    specialize i1 (by assumption)
    specialize i1 k
    rcases he : evaluate st env [e] with ⟨u,vs | err⟩ <;> simp only [he] at i1 ⊢
    · have eq := eval_addc.1 st env [e] (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq,show (addc u k).refs = u.refs from rfl]
      repeat' split
      all_goals exact isPREFIX_refl _
    · apply isPREFIX_trans i1
      rcases he' : evaluate (addc st k) env [e] with ⟨m,vs | err'⟩ <;> simp only
      all_goals repeat' split
      all_goals exact isPREFIX_refl _
  · intro st env locs funs k
    simp only [d4]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env locs tds k
    simp only [d5]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env locs tvs tn t k
    simp only [d6]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env n k
    simp only [d7, show (addc st k).eval_state = st.eval_state from rfl]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env locs cn ts k
    simp only [d8]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env locs path k
    simp only [d9]
    repeat' split
    all_goals try exact isPREFIX_refl _
  · intro st env mn ds i1 k
    simp only [d10]
    exact i1 k
  · intro st env lds ds ⟨i2, i1⟩ k
    simp only [d11]
    specialize i1 k
    rcases he : evaluate_decs st env lds with ⟨u,vs | err⟩ <;> simp only [he] at i1 ⊢
    · have eq := eval_addc.2.2 st env lds (by rw [he]; simp) k
      rw [he] at eq
      simp only [eq]
      exact i2 _ _ _ ⟨he,rfl⟩ k
    · apply isPREFIX_trans i1
      rcases he' : evaluate_decs (addc st k) env lds with ⟨m,vs | err'⟩ <;> simp only
      all_goals first | exact isPREFIX_refl _ | exact runPrefixD.2.2 m _ _
/-- Transfer termination witnesses and the least upper bound of timeout traces. -/
theorem liftOutcomeD {φ : Type} [Nonempty φ] (s t : evalSem.state φ) env prog outcome
    (sim : ∀ k, (evaluate_prog_with_clock s env k prog).2 ≠ Rerr (Rabort Rtype_error) →
       ∃ extra, evaluate_prog_with_clock t env (k + extra) prog = evaluate_prog_with_clock s env k prog)
    (ok : ¬semantics_determ s env prog Fail) (h : semantics_determ s env prog outcome) :
    semantics_determ t env prog outcome := by
  cases outcome with
  | Fail => exact (ok h).elim
  | Terminate oc io =>
    rw [semantics_determ] at h ⊢
    obtain ⟨k,f,r,g,c,d,e⟩ := h
    obtain ⟨n,l⟩ := sim k (by rw [g]; exact e)
    exact ⟨_,_,_,l.trans g,c,d,e⟩
  | Diverge trace =>
    rw [semantics_determ] at h ⊢
    have link (k : Nat) : ∃ n f, evaluate_prog_with_clock t env (k+n) prog =
        (f,Rerr (Rabort Rtimeout_error)) ∧ evaluate_prog_with_clock s env k prog =
        (f,Rerr (Rabort Rtimeout_error)) := by
      obtain ⟨f,g⟩ := h.1 k
      obtain ⟨n,l⟩ := sim k (by rw [g]; simp)
      exact ⟨n,f,l.trans g,g⟩
    constructor
    · intro k
      obtain ⟨n,f,l,_⟩ := link k
      unfold evaluate_prog_with_clock at l ⊢
      generalize e : evaluate_decs {t with clock := k} env prog = out
      obtain ⟨u,r⟩ := out
      by_cases b : r = Rerr (Rabort Rtimeout_error)
      · exact ⟨_,by rw [b]⟩
      have g := eval_addc.2.2 {t with clock := k} env prog (by rw [e]; exact b) n
      rw [e] at g
      change evaluate_decs {t with clock := k+n} env prog = (addc u n,r) at g
      rw [g] at l
      exact (b (congrArg Prod.snd l)).elim
    · constructor
      · rintro _ ⟨k,rfl,_⟩
        obtain ⟨n,f,l,g⟩ := link k
        have top := h.2.1 _ ⟨k,rfl,True.intro⟩
        dsimp only at top
        rw [g,← l] at top
        have p := morePrefixD.2.2 {t with clock := k} env prog n
        have q := semanticsProps.isPREFIX_IMP_LPREFIX _ _ p
        rw [Aux.M5PartC.belowIff] at q top ⊢
        exact fun i a hi => top i a (q i a hi)
      · intro ub bound
        apply h.2.2 ub
        rintro _ ⟨k,rfl,_⟩
        obtain ⟨n,f,l,g⟩ := link k
        dsimp only
        rw [g,← l]
        exact bound _ ⟨k+n,rfl,True.intro⟩
end Aux.M8PartD
