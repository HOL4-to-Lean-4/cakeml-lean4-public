import CakeML.Prelude.M25Library
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Translator.MlProg
import CakeML.Compiler.Repl.EvaluateSkipDefs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace evaluate_init
open HOL
open evaluate_skip (env_rel ref_rel stamp_rel state_rel v_rel)
open semanticPrimitives (sem_env stamp state store_v v)

/- HOL4: ∀s. state_ok s ⇔
      state_rel (LENGTH s.refs) (FUN_FMAP I (count (LENGTH s.refs))) (FUN_FMAP I (count s.next_type_stamp))
        (FUN_FMAP I (count s.next_exn_stamp)) s s -/
def state_ok {ffi : Type} (s : state ffi) : Prop :=
  state_rel (LENGTH (state.refs s)) (FUN_FMAP I (count (LENGTH (state.refs s))))
    (FUN_FMAP I (count (state.next_type_stamp s))) (FUN_FMAP I (count (state.next_exn_stamp s))) s s

/- HOL4: ∀s env.
    env_ok s env ⇔
    env_rel (FUN_FMAP I (count (LENGTH s.refs))) (FUN_FMAP I (count s.next_type_stamp))
      (FUN_FMAP I (count s.next_exn_stamp)) env env -/
def env_ok {ffi : Type} (s : state ffi) (env : sem_env v) : Prop :=
  env_rel (FUN_FMAP I (count (LENGTH (state.refs s)))) (FUN_FMAP I (count (state.next_type_stamp s)))
    (FUN_FMAP I (count (state.next_exn_stamp s))) env env

/- HOL4: ∀s v.
    v_ok s v ⇔
    v_rel (FUN_FMAP I (count (LENGTH s.refs))) (FUN_FMAP I (count s.next_type_stamp))
      (FUN_FMAP I (count s.next_exn_stamp)) v v -/
def v_ok {ffi : Type} (s : state ffi) (v : semanticPrimitives.v) : Prop :=
  v_rel (FUN_FMAP I (count (LENGTH (state.refs s)))) (FUN_FMAP I (count (state.next_type_stamp s)))
    (FUN_FMAP I (count (state.next_exn_stamp s))) v v

/- HOL4: ∀s v.
    ref_ok s v ⇔
    ref_rel
      (v_rel (FUN_FMAP I (count (LENGTH s.refs))) (FUN_FMAP I (count s.next_type_stamp))
         (FUN_FMAP I (count s.next_exn_stamp))) v v -/
def ref_ok {ffi : Type} (s : state ffi) (v : store_v semanticPrimitives.v) : Prop :=
  ref_rel
    (v_rel (FUN_FMAP I (count (LENGTH (state.refs s)))) (FUN_FMAP I (count (state.next_type_stamp s)))
      (FUN_FMAP I (count (state.next_exn_stamp s))))
    v v

/- HOL4: ∀s st. stamp_ok s st ⇔ stamp_rel (FUN_FMAP I (count s.next_type_stamp)) (FUN_FMAP I (count s.next_exn_stamp)) st st -/
def stamp_ok {ffi : Type} (s : state ffi) (st : stamp) : Prop :=
  stamp_rel (FUN_FMAP I (count (state.next_type_stamp s))) (FUN_FMAP I (count (state.next_exn_stamp s))) st st

end evaluate_init
