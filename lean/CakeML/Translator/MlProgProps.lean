import CakeML.Prelude.M25Library
import CakeML.Translator.MlProg
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.SemanticPrimitives
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ml_progProps
set_option autoImplicit false
open HOL
open ast (Dmod dec)
open ml_prog (Prog empty_env write_mod)
open mlstring (mlstring)
open semanticPrimitives (extend_dec_env sem_env state v)

/- HOL4: Prog env st ds envA stA ∧ Prog env st ds envB stB ⇒ envA = envB ∧ stA = stB -/
theorem Prog_deterministic {ffi : Type} [Nonempty ffi] (env : sem_env v) (st : state ffi) (ds : List dec) (envA : sem_env v) (stA : state ffi) (envB : sem_env v) (stB : state ffi) :
    Prog env st ds envA stA ∧ Prog env st ds envB stB → envA = envB ∧ stA = stB := by
  replayed

/- HOL4: Prog env st (ds1 ++ ds2) result_env result_st ⇒
  ∃envA envB mid_st.
    Prog env st ds1 envA mid_st ∧ Prog (envA +++ env) mid_st ds2 envB result_st ∧ result_env = envB +++ envA -/
theorem Prog_append_split {ffi : Type} [Nonempty ffi] (env : sem_env v) (st : state ffi) (ds1 : List dec) (ds2 : List dec) (result_env : sem_env v) (result_st : state ffi) :
    Prog env st (APPEND ds1 ds2) result_env result_st →
      ∃ envA envB mid_st,
        Prog env st ds1 envA mid_st ∧
          Prog (extend_dec_env envA env) mid_st ds2 envB result_st ∧ result_env = extend_dec_env envB envA := by
  replayed

/- HOL4: Prog env st [Dmod mn ds] result_env result_st ⇒
  ∃body_env. Prog env st ds body_env result_st ∧ result_env = write_mod mn body_env empty_env -/
theorem Prog_module_split {ffi : Type} [Nonempty ffi] (env : sem_env v) (st : state ffi) (mn : mlstring) (ds : List dec) (result_env : sem_env v) (result_st : state ffi) :
    Prog env st [Dmod mn ds] result_env result_st →
      ∃ body_env, Prog env st ds body_env result_st ∧ result_env = write_mod mn body_env empty_env := by
  replayed

end ml_progProps
