import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.AltSemantics.Proofs.BigStepProps

namespace Aux.M3PartC
open HOL ast semanticPrimitives bigStep evaluate

set_option maxHeartbeats 4500000 in
theorem evaluator_agreement {φ : Type} :
    (∀ env (s : state φ) es r, bigStep.evaluate_list True env s es r → s.eval_state = none →
      evaluate.evaluate s env es = r) ∧
    (∀ env (s : state φ) v ps err r, bigStep.evaluate_match True env s v ps err r → s.eval_state = none →
      evaluate.evaluate_match s env v ps err = (r.1,list_result r.2)) := by
  let E := fun en (s : state φ) e (r : state φ × result v v) => s.eval_state = none →
    evaluate.evaluate s en [e] = (r.1,list_result r.2)
  let L := fun en (s : state φ) es (r : state φ × result (List v) v) => s.eval_state = none →
    evaluate.evaluate s en es = r
  let M := fun en (s : state φ) v ps err (r : state φ × result semanticPrimitives.v semanticPrimitives.v) =>
    s.eval_state = none → evaluate.evaluate_match s en v ps err = (r.1,list_result r.2)
  rcases evaluate.evaluate_def (φ := φ) with ⟨evNil,evTwo,evLit,evRaise,evHandle,evCon,evIdent,evFun,evApp,evLog,evIf,evMat,evLet,evRec,evTann,evLann,evOpen,evAssert,evMatchNil,evMatchCons⟩
  constructor
  all_goals first
    | apply bigStep.evaluate_list.rec (motive_1 := fun en s e r _ => E en s e r)
        (motive_2 := fun en s e r _ => L en s e r) (motive_3 := fun en s v ps err r _ => M en s v ps err r)
    | apply bigStep.evaluate_match.rec (motive_1 := fun en s e r _ => E en s e r)
        (motive_2 := fun en s e r _ => L en s e r) (motive_3 := fun en s v ps err r _ => M en s v ps err r)
  all_goals dsimp only [E,L,M]; intros
  all_goals try
    have nextState := (bigStepProps.evaluate_no_new_types_exns (φ := φ)).1 True _ _ _ _ (by assumption) |>.2.2.1
  all_goals try
    have nextList := (bigStepProps.evaluate_no_new_types_exns (φ := φ)).2.1 True _ _ _ _ (by assumption) |>.2.2.1
  all_goals try
    have intermediate := (bigStepProps.evaluate_no_new_types_exns (φ := φ)).1 True _ _ _ (_,Rval _) (by assumption) |>.2.2.1
  all_goals first
    | (case' cons => rw [evaluateProps.evaluate_cons])
    | (case' headError => rw [evaluateProps.evaluate_cons])
    | (case' tailError => rw [evaluateProps.evaluate_cons])
    | simp only [evNil,evLit,evRaise,evHandle,evCon,evIdent,evFun,evApp,evLog,evIf,evMat,evLet,evRec,evTann,evLann,evOpen,evAssert,evMatchNil,evMatchCons]
  all_goals clear evNil evTwo evLit evRaise evHandle evCon evIdent evFun evApp evLog evIf evMat evLet evRec evTann evLann evOpen evAssert evMatchNil evMatchCons
  all_goals simp_all (config := {zetaDelta := false}) [Aux.fix_clock_eval,evaluate.dec_clock,HD,list_result]
  case left.appFailure | right.appFailure =>
    intro _
    simp_all [do_eval_init,evaluate.do_eval_res,do_eval]
  case left.ptrEqArity | right.ptrEqArity =>
    split <;> try rfl
    rename_i h
    have len := congrArg List.length h
    simp_all [REVERSE,LENGTH]

end Aux.M3PartC
