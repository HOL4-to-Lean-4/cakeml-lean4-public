import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.AltSemantics.Proofs.Interp
import CakeML.Aux.M3PartC.EvaluatorAgreement

namespace funBigStepEquiv

open HOL ast semanticPrimitives interp evaluate

set_option autoImplicit false

/- HOL4: list_result x = list_result y <=>
  x = y -/
theorem list_result_INJ {α β : Type} :
    ∀ (x : result α β) y, list_result x = list_result y ↔ x = y := by
  intro x y
  cases x <;> cases y <;> simp [list_result]

/- HOL4: (∀^s env e.
    s.eval_state = NONE ⇒
    evaluate s env e = run_eval_list env e s) ∧
  (∀^s env v e errv.
    s.eval_state = NONE ⇒
    evaluate_match s env v e errv =
    (I ## list_result) (run_eval_match env v e errv s)) -/
theorem evaluate_eq_run_eval_list {φ : Type} :
    (∀ (s : state φ) env e, s.eval_state = none → evaluate.evaluate (φ := φ) s env e = run_eval_list (φ := φ) env
      e s) ∧ (∀ (s : state φ) env v e errv, s.eval_state = none → evaluate.evaluate_match (φ := φ) s env v
      e errv = HOL.PAIR_MAP id list_result (run_eval_match (φ := φ) env v e errv s)) := by
  constructor
  · intro s env es hn
    exact Aux.M3PartC.evaluator_agreement.1 _ _ _ _ (run_eval_spec.2.1 env es s) hn
  · intro s env v ps err hn
    exact Aux.M3PartC.evaluator_agreement.2 _ _ _ _ _ _ (run_eval_spec.2.2 env v ps err s) hn

/- HOL4: s.eval_state = NONE ⇒
  (evaluate s env es = (s',r) ⇔ evaluate_list T env s es (s',r)) -/
theorem functional_evaluate_list {φ : Type} :
    ∀ s env es s' r, s.eval_state = none → (evaluate.evaluate (φ := φ) s env es = (s', r) ↔
      bigStep.evaluate_list (φ := φ) True env s es (s', r)) := by
  intro s env es s' r h
  rw [evaluate_eq_run_eval_list.1 s env es h, evaluate_run_eval_list]

/- HOL4: s.eval_state = NONE ⇒
  (evaluate_match s env v pes errv = (s',list_result r) ⇔
     evaluate_match T env s v pes errv (s',r)) -/
theorem functional_evaluate_match {φ : Type} :
    ∀ s env v pes errv s' r, s.eval_state = none → (evaluate.evaluate_match (φ := φ) s env v pes errv = (s', list_result
      r) ↔ bigStep.evaluate_match (φ := φ) True env s v pes errv (s', r)) := by
  intro s env v pes err s' r h
  rw [evaluate_eq_run_eval_list.2 s env v pes err h, evaluate_run_eval_match]
  rcases run_eval_match env v pes err s with ⟨st,res⟩
  simp [PAIR_MAP, list_result_INJ]

/- HOL4: ∀s env decs r tds s'.
    (s.eval_state = NONE ⇒
     evaluate_decs s env decs = run_eval_decs env s decs) -/
theorem evaluate_decs_eq_run_eval_decs {φ α β γ : Type} :
    ∀ s env decs (r : α) (tds : β) (s' : γ), s.eval_state = none → evaluate.evaluate_decs (φ := φ) s env decs =
      run_eval_decs (φ := φ) env s decs := by
  have single (s : state φ) (env : sem_env v) (d : dec) :
      run_eval_decs env s [d] = run_eval_dec env s d := by
    rw [run_eval_decs]
    rcases h : run_eval_dec env s d with ⟨sf,ok | err⟩
    · rcases ok with ⟨⟨v,m⟩,⟨c,n⟩⟩
      simp [run_eval_decs,combine_dec_result,«namespace».nsEmpty,«namespace».nsAppend]
    · rfl
  have expr (s : state φ) (env : sem_env v) (e : exp) (hn : s.eval_state = none) :
      evaluate.evaluate s env [e] = PAIR_MAP id list_result (run_eval env e s) := by
    have he := run_eval_spec.1 env e s
    rcases k : run_eval env e s with ⟨sf,v | err⟩ <;> rw [k] at he
    · exact (functional_evaluate_list _ _ _ _ _ hn).2 (.cons he .nil)
    · exact (functional_evaluate_list _ _ _ _ _ hn).2 (.headError he)
  have go (k : Nat) (ds : List dec) (bound : sizeOf ds < k) (s : state φ) (env : sem_env v) (hn : s.eval_state = none) :
      evaluate.evaluate_decs s env ds = run_eval_decs env s ds := by
    induction k generalizing ds s env with
    | zero => omega
    | succ k ih =>
      cases ds with
      | nil => rw [evaluate.evaluate_decs,run_eval_decs]
      | cons d ds =>
        cases ds with
        | nil =>
          rw [single]
          cases d <;> rw [evaluate.evaluate_decs,run_eval_dec] <;> try rfl
          all_goals try simp only [Aux.fix_clock_eval_decs]
          case Dlet loc pat e =>
            rw [expr _ _ _ hn]
            split <;> try rfl
            rcases hr : run_eval env e s with ⟨sf,v | err⟩
            · simp only [PAIR_MAP,list_result,HD,id_eq]
              split <;> simp_all
            · rfl
          case Dmod mn ds =>
            rw [ih ds (by simp only [List.cons.sizeOf_spec,List.nil.sizeOf_spec,dec.Dmod.sizeOf_spec,dec.Dlocal.sizeOf_spec] at bound ⊢; omega) _ _ hn]
            rcases run_eval_decs env s ds with ⟨st,v | err⟩ <;> rfl
          case Dlocal left right =>
            rw [Aux.fix_clock_eval_decs]
            rw [← ih left (by simp only [List.cons.sizeOf_spec,List.nil.sizeOf_spec,dec.Dmod.sizeOf_spec,dec.Dlocal.sizeOf_spec] at bound ⊢; omega) s env hn]
            rcases hl : evaluate.evaluate_decs s env left with ⟨sf,v | err⟩
            · apply ih right (by simp only [List.cons.sizeOf_spec,List.nil.sizeOf_spec,dec.Dmod.sizeOf_spec,dec.Dlocal.sizeOf_spec] at bound ⊢; omega)
              exact ((evaluateProps.eval_no_eval_oracle s.eval_oracle).2.2 _ _ _ _ _ ⟨hl,hn⟩).1
            · rfl
          all_goals split <;> simp_all [MAP]
        | cons d' ds =>
          have pos : 0 < sizeOf ds := by cases ds <;> simp +arith
          rw [evaluate.evaluate_decs,run_eval_decs,Aux.fix_clock_eval_decs,← single]
          rw [← ih [d] (by simp only [List.cons.sizeOf_spec,List.nil.sizeOf_spec,dec.Dmod.sizeOf_spec,dec.Dlocal.sizeOf_spec] at bound ⊢; omega) s env hn]
          rcases hl : evaluate.evaluate_decs s env [d] with ⟨sf,v | err⟩
          · dsimp only
            rw [ih (d'::ds) (by simp only [List.cons.sizeOf_spec,List.nil.sizeOf_spec,dec.Dmod.sizeOf_spec,dec.Dlocal.sizeOf_spec] at bound ⊢; omega) sf _ ((evaluateProps.eval_no_eval_oracle s.eval_oracle).2.2 _ _ _ _ _ ⟨hl,hn⟩).1]
          · rfl
  intro s env ds _ _ _ hn
  exact go (sizeOf ds + 1) ds (by omega) s env hn

/- HOL4: s.eval_state = NONE ⇒
  (evaluate_decs s env decs = (s',r) ⇔
   evaluate_decs T env s decs (s',r)) -/
theorem functional_evaluate_decs {φ : Type} :
    ∀ s env decs s' r, s.eval_state = none → (evaluate.evaluate_decs (φ := φ) s env decs = (s', r) ↔
      bigStep.evaluate_decs (φ := φ) True env s decs (s', r)) := by
  intro s env ds st r h
  rw [evaluate_decs_eq_run_eval_decs s env ds () () () h, evaluate_decs_run_eval_decs]

/- HOL4: s.eval_state = NONE ⇒
  (evaluate T env s e (s',r) ⇔ evaluate s env [e] = (s',list_result r)) -/
theorem functional_evaluate {φ : Type} :
    ∀ s env e s' r, s.eval_state = none → (bigStep.evaluate (φ := φ) True env s e (s', r) ↔
      evaluate.evaluate (φ := φ) s env [e] = (s', list_result r)) := by
  intro s env e st r h
  rw [functional_evaluate_list _ _ _ _ _ h]
  cases r with
  | Rval v =>
    constructor
    · intro he; exact .cons he .nil
    · intro he
      cases he with
      | cons h k => cases k; exact h
  | Rerr err =>
    constructor
    · intro he; exact .headError he
    · intro he
      cases he with
      | headError h => exact h
      | tailError _ k => cases k

end funBigStepEquiv
