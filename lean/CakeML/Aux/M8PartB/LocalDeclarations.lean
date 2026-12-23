import CakeML.Semantics.AltSemantics.Proofs.BigSmallEquiv

namespace Aux.M8PartB
open semanticPrimitives smallStep smallStepProps ast

theorem empty_local {φ : Type} (env : sem_env v) (st : state φ) (prog : List dec) :
    small_eval_dec env (st, Decl (Dlocal [] prog), []) = small_eval_decs env st prog := by
  funext r
  apply propext
  rw [← bigSmallEquiv.small_big_dec_equiv, ← bigSmallEquiv.small_big_decs_equiv prog env st ()]
  constructor
  · intro h
    cases h with
    | localVal hl hg =>
      cases hl
      change bigStep.evaluate_decs False (extend_dec_env empty_dec_env env) st prog r at hg
      rwa [extend_dec_env_empty_dec_env.2] at hg
    | localErr hl => cases hl
  · intro h
    apply bigStep.evaluate_dec.localVal bigStep.evaluate_decs.nil
    change bigStep.evaluate_decs False (extend_dec_env empty_dec_env env) st prog r
    rwa [extend_dec_env_empty_dec_env.2]

end Aux.M8PartB
