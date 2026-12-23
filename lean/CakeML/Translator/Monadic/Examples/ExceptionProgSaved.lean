import CakeML.Translator.Monadic.Examples.ExceptionProg
import CakeML.Aux.MCUPartD.ExceptionCerts

namespace exceptionProg
open HOL mlstring ast «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And write_list
open cfHeapsBase ml_monadBase ml_monad_translator

/- HOL4: [PRECONDITION (handle_decrease_side st1 v2)] ⊢ ArrowP F (STATE_STORE,p) (EqSt (PURE (Eq NUM v2)) st1) (MONAD NUM STATE_EXN_TYPE) handle_decrease handle_decrease_v -/
theorem handle_decrease_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ)
    (st1 : Unit) (v2 : Nat) :
    PRECONDITION (handle_decrease_side st1 v2) →
    ArrowP False (STATE_STORE,p) (EqSt (PURE (ml_translator.Eq NUM v2)) st1) (MONAD NUM STATE_EXN_TYPE) handle_decrease handle_decrease_v :=
  fun h => Aux.MCUPartD.exc_handle_decrease p st1 h

/- HOL4: ∀e1 _expr1 a H.
  lookup_cons $var$(%%exceptionProg%%state_exn%%Fail2%%) env = SOME (1,ExnStamp 5) ⇒
  Eval env _expr1 (INT e1) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%exceptionProg%%state_exn%%Fail2%%)) [_expr1]))
    (MONAD a STATE_EXN_TYPE (raise_Fail2 e1)) H -/
theorem EvalM_raise_Fail2 {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : Unit) (cons_name : «namespace».id modN conN) :
    ∀ e1 _expr1 (a : α → v → Prop) (H : (Unit → hprop) × ffi_proj δ),
      lookup_cons cons_name env = some (1,ExnStamp 5) →
      Eval env _expr1 (INT e1) →
      EvalM ro env st (Raise (Con (some cons_name) [_expr1]))
        (MONAD a STATE_EXN_TYPE (raise_Fail2 e1)) H :=
  fun _ _ _ _ hc h => Aux.MCUPartD.exc_raise_Fail2 hc h

/- HOL4: ∀e1 _expr1 a H.
  lookup_cons $var$(%%exceptionProg%%state_exn%%Fail1%%) env = SOME (1,ExnStamp 4) ⇒
  Eval env _expr1 (LIST_TYPE CHAR e1) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%exceptionProg%%state_exn%%Fail1%%)) [_expr1]))
    (MONAD a STATE_EXN_TYPE (failwith e1)) H -/
theorem EvalM_raise_Fail1 {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : Unit) (cons_name : «namespace».id modN conN) :
    ∀ e1 _expr1 (a : α → v → Prop) (H : (Unit → hprop) × ffi_proj δ),
      lookup_cons cons_name env = some (1,ExnStamp 4) →
      Eval env _expr1 (LIST_TYPE CHAR e1) →
      EvalM ro env st (Raise (Con (some cons_name) [_expr1]))
        (MONAD a STATE_EXN_TYPE (failwith e1)) H :=
  fun _ _ _ _ hc h => Aux.MCUPartD.exc_raise_Fail1 hc h

/- HOL4: ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 1 ⇒
  lookup_cons $var$(%%exceptionProg%%state_exn%%Fail2%%) env = SOME (1,ExnStamp 5) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st' e1 v1.
     INT e1 v1 ⇒
     a2 st' e1 ⇒
     EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
  (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail2 e1),st')) ⇒ a2 st' e1)) ⇒
  EvalM ro env st
    (Handle exp1 [(Pcon (SOME $var$(%%exceptionProg%%state_exn%%Fail2%%)) (MAP (λx. Pvar x) bind_names),exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Fail2 x1 x2)) H -/
theorem EvalM_handle_Fail2 {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : Unit) (cons_name : «namespace».id modN conN)
    (exp1 exp2 : exp) (a1 : Prop) (a2 : Unit → Int → Prop)
    (x1 : M Unit α state_exn) (x2 : Int → M Unit α state_exn) :
    ∀ bind_names (a : α → v → Prop) (H : (Unit → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      LENGTH bind_names = 1 →
      lookup_cons cons_name env = some (1,ExnStamp 5) →
      (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
      (∀ st' e1 v1,
         INT e1 v1 →
         a2 st' e1 →
         EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun state => x2 e1 state)) H) →
      (∀ st' e1, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail2 e1),st')) → a2 st' e1)) →
      EvalM ro env st
        (Handle exp1 [(Pcon (some cons_name) (MAP (fun x => Pvar x) bind_names),exp2)])
        (MONAD a STATE_EXN_TYPE (handle_Fail2 x1 x2)) H :=
  fun _ _ _ hd hl hc h1 h2 h3 => Aux.MCUPartD.exc_handle_Fail2 hd hl hc h1 h2 h3

/- HOL4: ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 1 ⇒
  lookup_cons $var$(%%exceptionProg%%state_exn%%Fail1%%) env = SOME (1,ExnStamp 4) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st' e1 v1.
     LIST_TYPE CHAR e1 v1 ⇒
     a2 st' e1 ⇒
     EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
  (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail1 e1),st')) ⇒ a2 st' e1)) ⇒
  EvalM ro env st
    (Handle exp1 [(Pcon (SOME $var$(%%exceptionProg%%state_exn%%Fail1%%)) (MAP (λx. Pvar x) bind_names),exp2)])
    (MONAD a STATE_EXN_TYPE (handle_fail x1 x2)) H -/
theorem EvalM_handle_Fail1 {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : Unit) (cons_name : «namespace».id modN conN)
    (exp1 exp2 : exp) (a1 : Prop) (a2 : Unit → HOL.string → Prop)
    (x1 : M Unit α state_exn) (x2 : HOL.string → M Unit α state_exn) :
    ∀ bind_names (a : α → v → Prop) (H : (Unit → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      LENGTH bind_names = 1 →
      lookup_cons cons_name env = some (1,ExnStamp 4) →
      (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
      (∀ st' e1 v1,
         LIST_TYPE CHAR e1 v1 →
         a2 st' e1 →
         EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun state => x2 e1 state)) H) →
      (∀ st' e1, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail1 e1),st')) → a2 st' e1)) →
      EvalM ro env st
        (Handle exp1 [(Pcon (some cons_name) (MAP (fun x => Pvar x) bind_names),exp2)])
        (MONAD a STATE_EXN_TYPE (handle_fail x1 x2)) H :=
  fun _ _ _ hd hl hc h1 h2 h3 => Aux.MCUPartD.exc_handle_Fail1 hd hl hc h1 h2 h3

/- HOL4: [PRECONDITION (decrease_side st1 v2)] ⊢ ArrowP F (STATE_STORE,p) (EqSt (PURE (Eq NUM v2)) st1) (MONAD NUM STATE_EXN_TYPE) decrease decrease_v -/
theorem decrease_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ)
    (st1 : Unit) (v2 : Nat) :
    PRECONDITION (decrease_side st1 v2) →
    ArrowP False (STATE_STORE,p) (EqSt (PURE (ml_translator.Eq NUM v2)) st1) (MONAD NUM STATE_EXN_TYPE) decrease decrease_v :=
  fun h => Aux.MCUPartD.exc_decrease p st1 h

/- HOL4: ArrowP F (STATE_STORE,p) (PURE BOOL) (MONAD UNIT_TYPE STATE_EXN_TYPE) assert assert_v -/
theorem assert_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_STORE,p) (PURE BOOL) (MONAD UNIT_TYPE STATE_EXN_TYPE) «assert» assert_v :=
  Aux.MCUPartD.exc_assert p

end exceptionProg
