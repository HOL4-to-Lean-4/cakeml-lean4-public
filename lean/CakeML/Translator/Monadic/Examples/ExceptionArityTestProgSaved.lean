import CakeML.Translator.Monadic.Examples.ExceptionArityTestProg
import CakeML.Aux.MCUPartD.ArityCerts

namespace exception_arity_testProg
open HOL mlstring ast «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And write_list
open cfHeapsBase ml_monadBase ml_monad_translator

/- HOL4: ArrowP F (STATE_STORE,p) (PURE INT)
  (ArrowM F (STATE_STORE,p) (PURE NUM) (ArrowM F (STATE_STORE,p) (PURE (LIST_TYPE CHAR)) (MONAD a STATE_EXN_TYPE)))
  raise4 raise4_v -/
theorem raise4_v_thm {α : Type} [Nonempty α]
    (a : α → v → Prop) {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_STORE,p) (PURE INT)
      (ArrowM False (STATE_STORE,p) (PURE NUM) (ArrowM False (STATE_STORE,p) (PURE (LIST_TYPE CHAR)) (MONAD a STATE_EXN_TYPE)))
      raise4 raise4_v := Aux.MCUPartD.ari_raise4 p

/- HOL4: ArrowP F (STATE_STORE,p) (PURE (LIST_TYPE CHAR)) (ArrowM F (STATE_STORE,p) (PURE BOOL) (MONAD a STATE_EXN_TYPE)) raise3
  raise3_v -/
theorem raise3_v_thm {α : Type} [Nonempty α]
    (a : α → v → Prop) {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_STORE,p) (PURE (LIST_TYPE CHAR)) (ArrowM False (STATE_STORE,p) (PURE BOOL) (MONAD a STATE_EXN_TYPE)) raise3
      raise3_v := Aux.MCUPartD.ari_raise3 p

/- HOL4: ArrowP F (STATE_STORE,p) (PURE INT) (MONAD a STATE_EXN_TYPE) raise2 raise2_v -/
theorem raise2_v_thm {α : Type} [Nonempty α]
    (a : α → v → Prop) {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_STORE,p) (PURE INT) (MONAD a STATE_EXN_TYPE) raise2 raise2_v := Aux.MCUPartD.ari_raise2 p

/- HOL4: ArrowP F (STATE_STORE,p) (PURE BOOL) (MONAD NUM STATE_EXN_TYPE) raise1 raise1_v -/
theorem raise1_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_STORE,p) (PURE BOOL) (MONAD NUM STATE_EXN_TYPE) raise1 raise1_v := Aux.MCUPartD.ari_raise1 p

/- HOL4: ArrowP F (STATE_STORE,p) (PURE a) (MONAD a STATE_EXN_TYPE) handle4 handle4_v -/
theorem handle4_v_thm {α : Type} [Nonempty α]
    (a : α → v → Prop) {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_STORE,p) (PURE a) (MONAD a STATE_EXN_TYPE) handle4 handle4_v := Aux.MCUPartD.ari_handle4 p

/- HOL4: ArrowP F (STATE_STORE,p) (PURE a) (MONAD a STATE_EXN_TYPE) handle3 handle3_v -/
theorem handle3_v_thm {α : Type} [Nonempty α]
    (a : α → v → Prop) {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_STORE,p) (PURE a) (MONAD a STATE_EXN_TYPE) handle3 handle3_v := Aux.MCUPartD.ari_handle3 p

/- HOL4: ArrowP F (STATE_STORE,p) (PURE a) (MONAD a STATE_EXN_TYPE) handle2 handle2_v -/
theorem handle2_v_thm {α : Type} [Nonempty α]
    (a : α → v → Prop) {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_STORE,p) (PURE a) (MONAD a STATE_EXN_TYPE) handle2 handle2_v := Aux.MCUPartD.ari_handle2 p

/- HOL4: ArrowP F (STATE_STORE,p) (PURE a) (MONAD a STATE_EXN_TYPE) handle1 handle1_v -/
theorem handle1_v_thm {α : Type} [Nonempty α]
    (a : α → v → Prop) {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_STORE,p) (PURE a) (MONAD a STATE_EXN_TYPE) handle1 handle1_v := Aux.MCUPartD.ari_handle1 p

/- HOL4: ∀e1 _expr1 e2 _expr2 e3 _expr3 a H.
  lookup_cons $var$(%%exception_arity_testProg%%state_exn%%Fail4%%) env = SOME (3,ExnStamp 7) ⇒
  Eval env _expr1 (INT e1) ⇒
  Eval env _expr2 (NUM e2) ⇒
  Eval env _expr3 (LIST_TYPE CHAR e3) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%exception_arity_testProg%%state_exn%%Fail4%%)) [_expr1; _expr2; _expr3]))
    (MONAD a STATE_EXN_TYPE (raise_Fail4 e1 e2 e3)) H -/
theorem EvalM_raise_Fail4 {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : Unit) (cons_name : «namespace».id modN conN) :
    ∀ e1 _expr1 e2 _expr2 e3 _expr3 (a : α → v → Prop) (H : (Unit → hprop) × ffi_proj δ),
      lookup_cons cons_name env = some (3,ExnStamp 7) →
      Eval env _expr1 (INT e1) →
      Eval env _expr2 (NUM e2) →
      Eval env _expr3 (LIST_TYPE CHAR e3) →
      EvalM ro env st (Raise (Con (some cons_name) [_expr1, _expr2, _expr3]))
        (MONAD a STATE_EXN_TYPE (raise_Fail4 e1 e2 e3)) H :=
  fun _ _ _ _ _ _ _ _ hc h1 h2 h3 => Aux.MCUPartD.ari_raise_Fail4 hc h1 h2 h3

/- HOL4: ∀e1 _expr1 e2 _expr2 a H.
  lookup_cons $var$(%%exception_arity_testProg%%state_exn%%Fail3%%) env = SOME (2,ExnStamp 6) ⇒
  Eval env _expr1 (LIST_TYPE CHAR e1) ⇒
  Eval env _expr2 (BOOL e2) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%exception_arity_testProg%%state_exn%%Fail3%%)) [_expr1; _expr2]))
    (MONAD a STATE_EXN_TYPE (raise_Fail3 e1 e2)) H -/
theorem EvalM_raise_Fail3 {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : Unit) (cons_name : «namespace».id modN conN) :
    ∀ e1 _expr1 e2 _expr2 (a : α → v → Prop) (H : (Unit → hprop) × ffi_proj δ),
      lookup_cons cons_name env = some (2,ExnStamp 6) →
      Eval env _expr1 (LIST_TYPE CHAR e1) →
      Eval env _expr2 (BOOL e2) →
      EvalM ro env st (Raise (Con (some cons_name) [_expr1, _expr2]))
        (MONAD a STATE_EXN_TYPE (raise_Fail3 e1 e2)) H :=
  fun _ _ _ _ _ _ hc h1 h2 => Aux.MCUPartD.ari_raise_Fail3 hc h1 h2

/- HOL4: ∀e1 _expr1 a H.
  lookup_cons $var$(%%exception_arity_testProg%%state_exn%%Fail2%%) env = SOME (1,ExnStamp 5) ⇒
  Eval env _expr1 (INT e1) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%exception_arity_testProg%%state_exn%%Fail2%%)) [_expr1]))
    (MONAD a STATE_EXN_TYPE (raise_Fail2 e1)) H -/
theorem EvalM_raise_Fail2 {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : Unit) (cons_name : «namespace».id modN conN) :
    ∀ e1 _expr1 (a : α → v → Prop) (H : (Unit → hprop) × ffi_proj δ),
      lookup_cons cons_name env = some (1,ExnStamp 5) →
      Eval env _expr1 (INT e1) →
      EvalM ro env st (Raise (Con (some cons_name) [_expr1]))
        (MONAD a STATE_EXN_TYPE (raise_Fail2 e1)) H :=
  fun _ _ _ _ hc h => Aux.MCUPartD.ari_raise_Fail2 hc h

/- HOL4: ∀a H.
  lookup_cons $var$(%%exception_arity_testProg%%state_exn%%Fail1%%) env = SOME (0,ExnStamp 4) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%exception_arity_testProg%%state_exn%%Fail1%%)) []))
    (MONAD a STATE_EXN_TYPE failwith) H -/
theorem EvalM_raise_Fail1 {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : Unit) (cons_name : «namespace».id modN conN) :
    ∀ (a : α → v → Prop) (H : (Unit → hprop) × ffi_proj δ),
      lookup_cons cons_name env = some (0,ExnStamp 4) →
      EvalM ro env st (Raise (Con (some cons_name) []))
        (MONAD a STATE_EXN_TYPE failwith) H :=
  fun _ _ hc => Aux.MCUPartD.ari_raise_Fail1 hc

/- HOL4: ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 3 ⇒
  lookup_cons $var$(%%exception_arity_testProg%%state_exn%%Fail4%%) env = SOME (3,ExnStamp 7) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st' e1 e2 e3 v1 v2 v3.
     INT e1 v1 ⇒
     NUM e2 v2 ⇒
     LIST_TYPE CHAR e3 v3 ⇒
     a2 st' e1 e2 e3 ⇒
     EvalM ro (write_list bind_names [v1; v2; v3] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 e1 e2 e3 state)) H) ⇒
  (∀st' e1 e2 e3. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail4 e1 e2 e3),st')) ⇒ a2 st' e1 e2 e3)) ⇒
  EvalM ro env st
    (Handle exp1
       [(Pcon (SOME $var$(%%exception_arity_testProg%%state_exn%%Fail4%%)) (MAP (λx. Pvar x) bind_names),exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Fail4 x1 x2)) H -/
theorem EvalM_handle_Fail4 {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : Unit) (cons_name : «namespace».id modN conN)
    (exp1 exp2 : exp) (a1 : Prop) (a2 : Unit → Int → Nat → HOL.string → Prop)
    (x1 : M Unit α state_exn) (x2 : Int → Nat → HOL.string → M Unit α state_exn) :
    ∀ bind_names (a : α → v → Prop) (H : (Unit → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      LENGTH bind_names = 3 →
      lookup_cons cons_name env = some (3,ExnStamp 7) →
      (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
      (∀ st' e1 e2 e3 v1 v2 v3,
         INT e1 v1 →
         NUM e2 v2 →
         LIST_TYPE CHAR e3 v3 →
         a2 st' e1 e2 e3 →
         EvalM ro (write_list bind_names [v1, v2, v3] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun state => x2 e1 e2 e3 state)) H) →
      (∀ st' e1 e2 e3, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail4 e1 e2 e3),st')) → a2 st' e1 e2 e3)) →
      EvalM ro env st
        (Handle exp1
           [(Pcon (some cons_name) (MAP (fun x => Pvar x) bind_names),exp2)])
        (MONAD a STATE_EXN_TYPE (handle_Fail4 x1 x2)) H :=
  fun _ _ _ hd hl hc h1 h2 h3 => Aux.MCUPartD.ari_handle_Fail4 hd hl hc h1 h2 h3

/- HOL4: ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 2 ⇒
  lookup_cons $var$(%%exception_arity_testProg%%state_exn%%Fail3%%) env = SOME (2,ExnStamp 6) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st' e1 e2 v1 v2.
     LIST_TYPE CHAR e1 v1 ⇒
     BOOL e2 v2 ⇒
     a2 st' e1 e2 ⇒
     EvalM ro (write_list bind_names [v1; v2] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 e1 e2 state)) H) ⇒
  (∀st' e1 e2. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail3 e1 e2),st')) ⇒ a2 st' e1 e2)) ⇒
  EvalM ro env st
    (Handle exp1
       [(Pcon (SOME $var$(%%exception_arity_testProg%%state_exn%%Fail3%%)) (MAP (λx. Pvar x) bind_names),exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Fail3 x1 x2)) H -/
theorem EvalM_handle_Fail3 {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : Unit) (cons_name : «namespace».id modN conN)
    (exp1 exp2 : exp) (a1 : Prop) (a2 : Unit → HOL.string → Prop → Prop)
    (x1 : M Unit α state_exn) (x2 : HOL.string → Prop → M Unit α state_exn) :
    ∀ bind_names (a : α → v → Prop) (H : (Unit → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      LENGTH bind_names = 2 →
      lookup_cons cons_name env = some (2,ExnStamp 6) →
      (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
      (∀ st' e1 e2 v1 v2,
         LIST_TYPE CHAR e1 v1 →
         BOOL e2 v2 →
         a2 st' e1 e2 →
         EvalM ro (write_list bind_names [v1, v2] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun state => x2 e1 e2 state)) H) →
      (∀ st' e1 e2, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail3 e1 e2),st')) → a2 st' e1 e2)) →
      EvalM ro env st
        (Handle exp1
           [(Pcon (some cons_name) (MAP (fun x => Pvar x) bind_names),exp2)])
        (MONAD a STATE_EXN_TYPE (handle_Fail3 x1 x2)) H :=
  fun _ _ _ hd hl hc h1 h2 h3 => Aux.MCUPartD.ari_handle_Fail3 hd hl hc h1 h2 h3

/- HOL4: ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 1 ⇒
  lookup_cons $var$(%%exception_arity_testProg%%state_exn%%Fail2%%) env = SOME (1,ExnStamp 5) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st' e1 v1.
     INT e1 v1 ⇒
     a2 st' e1 ⇒
     EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
  (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail2 e1),st')) ⇒ a2 st' e1)) ⇒
  EvalM ro env st
    (Handle exp1
       [(Pcon (SOME $var$(%%exception_arity_testProg%%state_exn%%Fail2%%)) (MAP (λx. Pvar x) bind_names),exp2)])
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
        (Handle exp1
           [(Pcon (some cons_name) (MAP (fun x => Pvar x) bind_names),exp2)])
        (MONAD a STATE_EXN_TYPE (handle_Fail2 x1 x2)) H :=
  fun _ _ _ hd hl hc h1 h2 h3 => Aux.MCUPartD.ari_handle_Fail2 hd hl hc h1 h2 h3

/- HOL4: ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  bind_names = [] ⇒
  lookup_cons $var$(%%exception_arity_testProg%%state_exn%%Fail1%%) env = SOME (0,ExnStamp 4) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st'. a2 st' ⇒ EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 state)) H) ⇒
  (∀st'. a1 ∧ (CONTAINER (x1 st = (M_failure Fail1,st')) ⇒ a2 st')) ⇒
  EvalM ro env st (Handle exp1 [(Pcon (SOME $var$(%%exception_arity_testProg%%state_exn%%Fail1%%)) [],exp2)])
    (MONAD a STATE_EXN_TYPE (handle_fail x1 x2)) H -/
theorem EvalM_handle_Fail1 {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : Unit) (cons_name : «namespace».id modN conN)
    (exp1 exp2 : exp) (a1 : Prop) (a2 : Unit → Prop)
    (x1 : M Unit α state_exn) (x2 : M Unit α state_exn) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop) (H : (Unit → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      bind_names = [] →
      lookup_cons cons_name env = some (0,ExnStamp 4) →
      (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
      (∀ st', a2 st' → EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun state => x2 state)) H) →
      (∀ st', a1 ∧ (CONTAINER (x1 st = (M_failure Fail1,st')) → a2 st')) →
      EvalM ro env st (Handle exp1 [(Pcon (some cons_name) [],exp2)])
        (MONAD a STATE_EXN_TYPE (handle_fail x1 x2)) H :=
  fun _ _ _ _ _ hc h1 h2 h3 => Aux.MCUPartD.ari_handle_Fail1 hc h1 h2 h3

end exception_arity_testProg
