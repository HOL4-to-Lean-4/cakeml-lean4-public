import CakeML.Translator.Monadic.Examples.AssertShapeProg
import CakeML.Aux.MCUPartA.ExAssert

namespace assert_shapeProg
open HOL mlstring semanticPrimitives
open ml_translator hiding Eq And
open ast «namespace» ml_prog cfHeapsBase set_sep ml_monadBase ml_monad_translatorBase
open ml_monad_translator (EvalM MONAD PURE EqSt ArrowP ArrowM)

/- HOL4: ⊢ ∀e1 _expr1 a H.
  lookup_cons $var$(%%assert_shapeProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  Eval env _expr1 (LIST_TYPE CHAR e1) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%assert_shapeProg%%state_exn%%Fail%%)) [_expr1]))
    (MONAD a STATE_EXN_TYPE (failwith e1)) H -/
theorem EvalM_raise_Fail {α δ : Type} [Nonempty α] [Nonempty δ] (ctor : «namespace».id modN conN)
    (env : sem_env v) (ro : Prop) (st : Unit) :
    ∀ (e1 : HOL.string) (_expr1 : ast.exp) (a : α → v → Prop) (H : (Unit → hprop) × ffi_proj δ),
    lookup_cons ctor env = some (1, ExnStamp 4) →
    Eval env _expr1 (LIST_TYPE CHAR e1) →
    EvalM ro env st (Raise (Con (some ctor) [_expr1]))
      (MONAD a STATE_EXN_TYPE (failwith e1)) H :=
  fun e1 e a _ hc he => Aux.MCUPartA.as_raise e1 e a hc he

/- HOL4: ⊢ ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 1 ⇒
  lookup_cons $var$(%%assert_shapeProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st' e1 v1.
     LIST_TYPE CHAR e1 v1 ⇒
     a2 st' e1 ⇒
     EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
  (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1),st')) ⇒ a2 st' e1)) ⇒
  EvalM ro env st
    (Handle exp1 [(Pcon (SOME $var$(%%assert_shapeProg%%state_exn%%Fail%%)) (MAP (λx. Pvar x) bind_names),exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H -/
theorem EvalM_handle_Fail {α δ : Type} [Nonempty α] [Nonempty δ] (ctor : «namespace».id modN conN)
    (env : sem_env v) (ro : Prop) (st : Unit) (exp1 exp2 : ast.exp) (x1 : M Unit α state_exn)
    (x2 : HOL.string → M Unit α state_exn) (a1 : Prop) (a2 : Unit → HOL.string → Prop) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop) (H : (Unit → hprop) × ffi_proj δ),
    ALL_DISTINCT bind_names →
    LENGTH bind_names = 1 →
    lookup_cons ctor env = some (1, ExnStamp 4) →
    (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
    (∀ st' e1 v1,
       LIST_TYPE CHAR e1 v1 →
       a2 st' e1 →
       EvalM ro (ml_monad_translator.write_list bind_names [v1] env) st' exp2
         (MONAD a STATE_EXN_TYPE (fun state => x2 e1 state)) H) →
    (∀ st' e1, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1), st')) → a2 st' e1)) →
    EvalM ro env st
      (Handle exp1 [(Pcon (some ctor) (MAP (fun x => Pvar x) bind_names), exp2)])
      (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H :=
  fun _ _ _ hd hl hc h1 h2 h3 => Aux.MCUPartA.as_handle hd hl hc h1 h2 h3

/- HOL4: ⊢ ArrowP F (STATE_STORE,p) (PURE NUM)
  (ArrowM F (STATE_STORE,p) (PURE (LIST_TYPE (PAIR_TYPE INT STRING_TYPE))) (MONAD NUM STATE_EXN_TYPE)) check_args
  check_args_v -/
theorem check_args_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_STORE, p) (PURE NUM)
      (ArrowM False (STATE_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE INT STRING_TYPE)))
      (MONAD NUM STATE_EXN_TYPE))
      check_args check_args_v := Aux.MCUPartA.as_check p

end assert_shapeProg
