import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace exception_arity_testProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfHeapsBase set_sep ml_monadBase
open ml_monad_translator (handle_all)
open ml_monad_translatorBase
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: (∀t_'a_v. OPTION_v t_'a_v NONE = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀t_'a_v a. OPTION_v t_'a_v (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [t_'a_v a] -/
def OPTION_v (a : α → v) : Option α → v
  | none => Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x => Conv (some (TypeStamp (mlit "Some") 2 1)) [a x]
/- HOL4: (∀a v. OPTION_TYPE a NONE v ⇔ v = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀a x_1_x2_1_ v.
    OPTION_TYPE a (SOME x_1_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Some» 2 1)) [v1_1] ∧ a x_1_x2_1_ v1_1 -/
def OPTION_TYPE (a : α → v → Prop) : Option α → v → Prop
  | none, w => w = Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x, w => ∃ u, w = Conv (some (TypeStamp (mlit "Some") 2 1)) [u] ∧ a x u
/- HOL4: Datatype:
  state_exn = Fail1
            | Fail2 int
            | Fail3 string bool
            | Fail4 int num string
End -/
inductive state_exn where
  | Fail1 : state_exn
  | Fail2 : Int → state_exn
  | Fail3 : string → Prop → state_exn
  | Fail4 : Int → Nat → string → state_exn
  deriving Nonempty
export state_exn (Fail1 Fail2 Fail3 Fail4)
/- HOL4: failwith = (λstate. (M_failure Fail1,state)) -/
def raise_Fail1  : M Unit β state_exn := fun s => (M_failure (Fail1 ),s)
/- HOL4: ∀x f.
    handle_fail x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure Fail1,state) => f state
       | (M_failure (Fail2 e1),state) => (M_failure (Fail2 e1),state)
       | (M_failure (Fail3 e1 e2),state) => (M_failure (Fail3 e1 e2),state)
       | (M_failure (Fail4 e1 e2 e3),state) => (M_failure (Fail4 e1 e2 e3),state)) -/
def handle_Fail1 (x : M Unit β state_exn) (f : M Unit β state_exn) : M Unit β state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail1 ),t) => f  t
  | r => r
/- HOL4: ∀e1. raise_Fail2 e1 = (λstate. (M_failure (Fail2 e1),state)) -/
def raise_Fail2 (x0 : Int) : M Unit β state_exn := fun s => (M_failure (Fail2 x0),s)
/- HOL4: ∀x f.
    handle_Fail2 x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure Fail1,state) => (M_failure Fail1,state)
       | (M_failure (Fail2 e1),state) => f e1 state
       | (M_failure (Fail3 e1 e2),state) => (M_failure (Fail3 e1 e2),state)
       | (M_failure (Fail4 e1 e2 e3),state) => (M_failure (Fail4 e1 e2 e3),state)) -/
def handle_Fail2 (x : M Unit β state_exn) (f : Int → M Unit β state_exn) : M Unit β state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail2 x0),t) => f x0 t
  | r => r
/- HOL4: ∀e1 e2. raise_Fail3 e1 e2 = (λstate. (M_failure (Fail3 e1 e2),state)) -/
def raise_Fail3 (x0 : string) (x1 : Prop) : M Unit β state_exn := fun s => (M_failure (Fail3 x0 x1),s)
/- HOL4: ∀x f.
    handle_Fail3 x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure Fail1,state) => (M_failure Fail1,state)
       | (M_failure (Fail2 e1),state) => (M_failure (Fail2 e1),state)
       | (M_failure (Fail3 e1 e2),state) => f e1 e2 state
       | (M_failure (Fail4 e1 e2 e3),state) => (M_failure (Fail4 e1 e2 e3),state)) -/
def handle_Fail3 (x : M Unit β state_exn) (f : string → Prop → M Unit β state_exn) : M Unit β state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail3 x0 x1),t) => f x0 x1 t
  | r => r
/- HOL4: ∀e1 e2 e3. raise_Fail4 e1 e2 e3 = (λstate. (M_failure (Fail4 e1 e2 e3),state)) -/
def raise_Fail4 (x0 : Int) (x1 : Nat) (x2 : string) : M Unit β state_exn := fun s => (M_failure (Fail4 x0 x1 x2),s)
/- HOL4: ∀x f.
    handle_Fail4 x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure Fail1,state) => (M_failure Fail1,state)
       | (M_failure (Fail2 e1),state) => (M_failure (Fail2 e1),state)
       | (M_failure (Fail3 e1 e2),state) => (M_failure (Fail3 e1 e2),state)
       | (M_failure (Fail4 e1 e2 e3),state) => f e1 e2 e3 state) -/
def handle_Fail4 (x : M Unit β state_exn) (f : Int → Nat → string → M Unit β state_exn) : M Unit β state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail4 x0 x1 x2),t) => f x0 x1 x2 t
  | r => r
/- HOL4: STATE_EXN_v Fail1 = Conv (SOME (ExnStamp 4)) [] ∧ (∀i. STATE_EXN_v (Fail2 i) = Conv (SOME (ExnStamp 5)) [INT_v i]) ∧
  (∀s b. STATE_EXN_v (Fail3 s b) = Conv (SOME (ExnStamp 6)) [LIST_v CHAR_v s; BOOL_v b]) ∧
  ∀i n s. STATE_EXN_v (Fail4 i n s) = Conv (SOME (ExnStamp 7)) [INT_v i; NUM_v n; LIST_v CHAR_v s] -/
def STATE_EXN_v : state_exn → v
  | .Fail1  => Conv (some (ExnStamp 4)) []
  | .Fail2 x0 => Conv (some (ExnStamp 5)) [INT_v x0]
  | .Fail3 x0 x1 => Conv (some (ExnStamp 6)) [LIST_v CHAR_v x0,BOOL_v x1]
  | .Fail4 x0 x1 x2 => Conv (some (ExnStamp 7)) [INT_v x0,NUM_v x1,LIST_v CHAR_v x2]
/- HOL4: (∀v. STATE_EXN_TYPE Fail1 v ⇔ v = Conv (SOME (ExnStamp 4)) []) ∧
  (∀x_1_x2_1_ v. STATE_EXN_TYPE (Fail2 x_1_x2_1_) v ⇔ ∃v3_1. v = Conv (SOME (ExnStamp 5)) [v3_1] ∧ INT x_1_x2_1_ v3_1) ∧
  (∀x_3_x3_1_ x_2_x3_2_ v.
     STATE_EXN_TYPE (Fail3 x_3_x3_1_ x_2_x3_2_) v ⇔
     ∃v2_1 v2_2. v = Conv (SOME (ExnStamp 6)) [v2_1; v2_2] ∧ LIST_TYPE CHAR x_3_x3_1_ v2_1 ∧ BOOL x_2_x3_2_ v2_2) ∧
  ∀x_6_x4_1_ x_5_x4_2_ x_4_x4_3_ v.
    STATE_EXN_TYPE (Fail4 x_6_x4_1_ x_5_x4_2_ x_4_x4_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (ExnStamp 7)) [v1_1; v1_2; v1_3] ∧ INT x_6_x4_1_ v1_1 ∧ NUM x_5_x4_2_ v1_2 ∧
      LIST_TYPE CHAR x_4_x4_3_ v1_3 -/
def STATE_EXN_TYPE : state_exn → v → Prop
  | .Fail1 ,w => w = Conv (some (ExnStamp 4)) []
  | .Fail2 x0,w => ∃ u0, w = Conv (some (ExnStamp 5)) [u0] ∧ INT x0 u0
  | .Fail3 x0 x1,w => ∃ u0 u1, w = Conv (some (ExnStamp 6)) [u0,u1] ∧ LIST_TYPE CHAR x0 u0 ∧ BOOL x1 u1
  | .Fail4 x0 x1 x2,w => ∃ u0 u1 u2, w = Conv (some (ExnStamp 7)) [u0,u1,u2] ∧ INT x0 u0 ∧ NUM x1 u1 ∧ LIST_TYPE CHAR x2 u2
/- HOL4: ∀x. raise1 x = if x then st_ex_return 1 else failwith -/
def raise1 (p : Prop) : M Unit Nat state_exn := if p then st_ex_return 1 else raise_Fail1
/- HOL4: ∀x. raise2 x = raise_Fail2 x -/
def raise2 (x : Int) : M Unit α state_exn := raise_Fail2 x
/- HOL4: ∀x y. raise3 x y = raise_Fail3 x y -/
def raise3 (x : string) (y : Prop) : M Unit α state_exn := raise_Fail3 x y
/- HOL4: ∀x y z. raise4 x y z = raise_Fail4 x y z -/
def raise4 (x : Int) (y : Nat) (z : string) : M Unit α state_exn := raise_Fail4 x y z
/- HOL4: ∀n. handle1 n = handle_fail (st_ex_return n) (st_ex_return n) -/
def handle1 (n : α) := handle_Fail1 (st_ex_return n) (st_ex_return n)
/- HOL4: ∀n. handle2 n = handle_Fail2 (st_ex_return n) (λx. st_ex_return n) -/
def handle2 (n : α) := handle_Fail2 (st_ex_return n) (fun _ => st_ex_return n)
/- HOL4: ∀n. handle3 n = handle_Fail3 (st_ex_return n) (λx y. st_ex_return n) -/
def handle3 (n : α) := handle_Fail3 (st_ex_return n) (fun _ _ => st_ex_return n)
/- HOL4: ∀n. handle4 n = handle_Fail4 (st_ex_return n) (λx y z. st_ex_return n) -/
def handle4 (n : α) := handle_Fail4 (st_ex_return n) (fun _ _ _ => st_ex_return n)
/- HOL4: exception_arity_testProg_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def exception_arity_testProg_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: exception_arity_testProg_env_0 = write_cons «Fail1» (LENGTH [],ExnStamp 4) exception_arity_testProg_env -/
def exception_arity_testProg_env_0 : sem_env v :=
  write_cons (mlit "Fail1") (0,ExnStamp 4) exception_arity_testProg_env
/- HOL4: exception_arity_testProg_env_1 =
  write_cons «Fail2» (LENGTH [Atapp [] (Short «int»)],ExnStamp 5) exception_arity_testProg_env_0 -/
def exception_arity_testProg_env_1 : sem_env v :=
  write_cons (mlit "Fail2") (LENGTH [ast.Atapp [] (Short (mlit "int"))],ExnStamp 5) exception_arity_testProg_env_0
/- HOL4: exception_arity_testProg_env_2 =
  write_cons «Fail3» (LENGTH [Atapp [Atapp [] (Short «char»)] (Short «list»); Atapp [] (Short «bool»)],ExnStamp 6)
    exception_arity_testProg_env_1 -/
def exception_arity_testProg_env_2 : sem_env v :=
  write_cons (mlit "Fail3") (LENGTH [ast.Atapp [ast.Atapp [] (Short (mlit "char"))] (Short (mlit "list")), ast.Atapp [] (Short (mlit "bool"))],ExnStamp 6) exception_arity_testProg_env_1
/- HOL4: exception_arity_testProg_env_3 =
  write_cons «Fail4»
    (LENGTH [Atapp [] (Short «int»); Atapp [] (Short «int»); Atapp [Atapp [] (Short «char»)] (Short «list»)],ExnStamp 7)
    exception_arity_testProg_env_2 -/
def exception_arity_testProg_env_3 : sem_env v :=
  write_cons (mlit "Fail4") (LENGTH [ast.Atapp [] (Short (mlit "int")), ast.Atapp [] (Short (mlit "int")), ast.Atapp [ast.Atapp [] (Short (mlit "char"))] (Short (mlit "list"))],ExnStamp 7) exception_arity_testProg_env_2
/- HOL4: raise1_v =
  Closure (merge_env exception_arity_testProg_env_3 init_env) «v1»
    (If (Var (Short «v1»)) (Lit (IntLit 1)) (Raise (Con (SOME (Short «Fail1»)) []))) -/
def raise1_v : v :=
  Closure (merge_env exception_arity_testProg_env_3 init_env) (mlit "v1") (ast.If (ast.Var (Short (mlit "v1"))) (ast.Lit (ast.IntLit 1)) (ast.Raise (ast.Con (some (Short (mlit "Fail1"))) [])))
/- HOL4: exception_arity_testProg_env_4 = write «raise1» raise1_v exception_arity_testProg_env_3 -/
def exception_arity_testProg_env_4 : sem_env v :=
  write (mlit "raise1") raise1_v exception_arity_testProg_env_3
/- HOL4: raise2_v =
  Closure (merge_env exception_arity_testProg_env_4 init_env) «v1»
    (Raise (Con (SOME (Short «Fail2»)) [Var (Short «v1»)])) -/
def raise2_v : v :=
  Closure (merge_env exception_arity_testProg_env_4 init_env) (mlit "v1") (ast.Raise (ast.Con (some (Short (mlit "Fail2"))) [ast.Var (Short (mlit "v1"))]))
/- HOL4: exception_arity_testProg_env_5 = write «raise2» raise2_v exception_arity_testProg_env_4 -/
def exception_arity_testProg_env_5 : sem_env v :=
  write (mlit "raise2") raise2_v exception_arity_testProg_env_4
/- HOL4: raise3_v =
  Closure (merge_env exception_arity_testProg_env_5 init_env) «v1»
    (Fun «v2» (Raise (Con (SOME (Short «Fail3»)) [Var (Short «v1»); Var (Short «v2»)]))) -/
def raise3_v : v :=
  Closure (merge_env exception_arity_testProg_env_5 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Raise (ast.Con (some (Short (mlit "Fail3"))) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))])))
/- HOL4: exception_arity_testProg_env_6 = write «raise3» raise3_v exception_arity_testProg_env_5 -/
def exception_arity_testProg_env_6 : sem_env v :=
  write (mlit "raise3") raise3_v exception_arity_testProg_env_5
/- HOL4: raise4_v =
  Closure (merge_env exception_arity_testProg_env_6 init_env) «v1»
    (Fun «v2» (Fun «v3» (Raise (Con (SOME (Short «Fail4»)) [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)])))) -/
def raise4_v : v :=
  Closure (merge_env exception_arity_testProg_env_6 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Raise (ast.Con (some (Short (mlit "Fail4"))) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]))))
/- HOL4: exception_arity_testProg_env_7 = write «raise4» raise4_v exception_arity_testProg_env_6 -/
def exception_arity_testProg_env_7 : sem_env v :=
  write (mlit "raise4") raise4_v exception_arity_testProg_env_6
/- HOL4: handle1_v =
  Closure (merge_env exception_arity_testProg_env_7 init_env) «v1»
    (Handle (Var (Short «v1»)) [(Pcon (SOME (Short «Fail1»)) [],Var (Short «v1»))]) -/
def handle1_v : v :=
  Closure (merge_env exception_arity_testProg_env_7 init_env) (mlit "v1") (ast.Handle (ast.Var (Short (mlit "v1"))) [(ast.Pcon (some (Short (mlit "Fail1"))) [],ast.Var (Short (mlit "v1")))])
/- HOL4: exception_arity_testProg_env_8 = write «handle1» handle1_v exception_arity_testProg_env_7 -/
def exception_arity_testProg_env_8 : sem_env v :=
  write (mlit "handle1") handle1_v exception_arity_testProg_env_7
/- HOL4: handle2_v =
  Closure (merge_env exception_arity_testProg_env_8 init_env) «v2»
    (Handle (Var (Short «v2»)) [(Pcon (SOME (Short «Fail2»)) [Pvar «v1»],Var (Short «v2»))]) -/
def handle2_v : v :=
  Closure (merge_env exception_arity_testProg_env_8 init_env) (mlit "v2") (ast.Handle (ast.Var (Short (mlit "v2"))) [(ast.Pcon (some (Short (mlit "Fail2"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])
/- HOL4: exception_arity_testProg_env_9 = write «handle2» handle2_v exception_arity_testProg_env_8 -/
def exception_arity_testProg_env_9 : sem_env v :=
  write (mlit "handle2") handle2_v exception_arity_testProg_env_8
/- HOL4: handle3_v =
  Closure (merge_env exception_arity_testProg_env_9 init_env) «v3»
    (Handle (Var (Short «v3»)) [(Pcon (SOME (Short «Fail3»)) [Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def handle3_v : v :=
  Closure (merge_env exception_arity_testProg_env_9 init_env) (mlit "v3") (ast.Handle (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Fail3"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v3")))])
/- HOL4: exception_arity_testProg_env_10 = write «handle3» handle3_v exception_arity_testProg_env_9 -/
def exception_arity_testProg_env_10 : sem_env v :=
  write (mlit "handle3") handle3_v exception_arity_testProg_env_9
/- HOL4: handle4_v =
  Closure (merge_env exception_arity_testProg_env_10 init_env) «v4»
    (Handle (Var (Short «v4»)) [(Pcon (SOME (Short «Fail4»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def handle4_v : v :=
  Closure (merge_env exception_arity_testProg_env_10 init_env) (mlit "v4") (ast.Handle (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Fail4"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v4")))])
/- HOL4: exception_arity_testProg_env_11 = write «handle4» handle4_v exception_arity_testProg_env_10 -/
def exception_arity_testProg_env_11 : sem_env v :=
  write (mlit "handle4") handle4_v exception_arity_testProg_env_10
/- HOL4: ∀ffi po.
    exception_arity_testProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def exception_arity_testProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    exception_arity_testProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def exception_arity_testProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    exception_arity_testProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 6; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def exception_arity_testProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 6, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    exception_arity_testProg_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 7; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def exception_arity_testProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 7, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    exception_arity_testProg_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 8; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def exception_arity_testProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 8, ptr_eq_oracle := x.2}

private structure TemporaryCode where
  temp_raise4_code : ast.exp
  temp_raise3_code : ast.exp
  temp_raise2_code : ast.exp
  temp_raise1_code : ast.exp
  temp_handle4_code : ast.exp
  temp_handle3_code : ast.exp
  temp_handle2_code : ast.exp
  temp_handle1_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: exception_arity_testProg$@temp____raise4_code____ : exp -/
def temp_raise4_code : ast.exp := temporaryCode.temp_raise4_code
/- HOL4: exception_arity_testProg$@temp____raise3_code____ : exp -/
def temp_raise3_code : ast.exp := temporaryCode.temp_raise3_code
/- HOL4: exception_arity_testProg$@temp____raise2_code____ : exp -/
def temp_raise2_code : ast.exp := temporaryCode.temp_raise2_code
/- HOL4: exception_arity_testProg$@temp____raise1_code____ : exp -/
def temp_raise1_code : ast.exp := temporaryCode.temp_raise1_code
/- HOL4: exception_arity_testProg$@temp____handle4_code____ : exp -/
def temp_handle4_code : ast.exp := temporaryCode.temp_handle4_code
/- HOL4: exception_arity_testProg$@temp____handle3_code____ : exp -/
def temp_handle3_code : ast.exp := temporaryCode.temp_handle3_code
/- HOL4: exception_arity_testProg$@temp____handle2_code____ : exp -/
def temp_handle2_code : ast.exp := temporaryCode.temp_handle2_code
/- HOL4: exception_arity_testProg$@temp____handle1_code____ : exp -/
def temp_handle1_code : ast.exp := temporaryCode.temp_handle1_code
/- HOL4: STATE_STORE = (λstate. emp) -/
/- HOL4: STATE_STORE = (λstate. emp) -/
def STATE_STORE (_ : Unit) : hprop := emp
/- HOL4: (∀v f f0 f1. state_exn_CASE Fail1 v f f0 f1 = v) ∧ (∀a0 v f f0 f1. state_exn_CASE (Fail2 a0) v f f0 f1 = f a0) ∧
  (∀a0 a1 v f f0 f1. state_exn_CASE (Fail3 a0 a1) v f f0 f1 = f0 a0 a1) ∧
  ∀a0 a1 a2 v f f0 f1. state_exn_CASE (Fail4 a0 a1 a2) v f f0 f1 = f1 a0 a1 a2 -/
def state_exn_CASE {ρ : Type} (z : state_exn) (h0 : ρ) (h1 : (Int) → ρ) (h2 : (string) → (Prop) → ρ) (h3 : (Int) → (Nat) → (string) → ρ) : ρ :=
  match z with
  | .Fail1  => h0 
  | .Fail2 x0 => h1 x0
  | .Fail3 x0 x1 => h2 x0 x1
  | .Fail4 x0 x1 x2 => h3 x0 x1 x2
/- HOL4: state_exn_size Fail1 = 0 ∧ (∀a0. state_exn_size (Fail2 a0) = 1) ∧
  (∀a0 a1. state_exn_size (Fail3 a0 a1) = 1 + (list_size char_size a0 + bool_size a1)) ∧
  ∀a0 a1 a2. state_exn_size (Fail4 a0 a1 a2) = 1 + (a1 + list_size char_size a2) -/
/- HOL4: state_exn_size Fail1 = 0 ∧ (∀a0. state_exn_size (Fail2 a0) = 1) ∧
  (∀a0 a1. state_exn_size (Fail3 a0 a1) = 1 + (list_size char_size a0 + bool_size a1)) ∧
  ∀a0 a1 a2. state_exn_size (Fail4 a0 a1 a2) = 1 + (a1 + list_size char_size a2) -/
def state_exn_size : state_exn → Nat
  | .Fail1  => 0
  | .Fail2 x0 => 1
  | .Fail3 x0 x1 => 1 + list_size char_size x0
  | .Fail4 x0 x1 x2 => 1 + x1 + list_size char_size x2
/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
private structure state_exnBij where
  abs : Unit ⊕ ((Int)) ⊕ ((string) × (Prop)) ⊕ ((Int) × (Nat) × (string)) → state_exn
  rep : state_exn → Unit ⊕ ((Int)) ⊕ ((string) × (Prop)) ⊕ ((Int) × (Nat) × (string))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_exnFrom : Unit ⊕ ((Int)) ⊕ ((string) × (Prop)) ⊕ ((Int) × (Nat) × (string)) → state_exn
  | Sum.inl () => .Fail1 
  | Sum.inr (Sum.inl (x0)) => .Fail2 x0
  | Sum.inr (Sum.inr (Sum.inl (x0,x1))) => .Fail3 x0 x1
  | Sum.inr (Sum.inr (Sum.inr ((x0,x1,x2)))) => .Fail4 x0 x1 x2
private def state_exnTo : state_exn → Unit ⊕ ((Int)) ⊕ ((string) × (Prop)) ⊕ ((Int) × (Nat) × (string))
  | .Fail1  => Sum.inl ()
  | .Fail2 x0 => Sum.inr (Sum.inl (x0))
  | .Fail3 x0 x1 => Sum.inr (Sum.inr (Sum.inl (x0,x1)))
  | .Fail4 x0 x1 x2 => Sum.inr (Sum.inr (Sum.inr ((x0,x1,x2))))
private def state_exnChoice : state_exnBij  :=
  Classical.choice ⟨⟨state_exnFrom, state_exnTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
def state_exn_ABS := (state_exnChoice ).abs
/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
def state_exn_REP := (state_exnChoice ).rep
/- HOL4: state_exn_CONS = state_exn_ABS -/
/- HOL4: state_exn_CONS = state_exn_ABS -/
def state_exn_CONS := (state_exnChoice ).abs

/- HOL4: Overload failwith = ``raise_Fail1`` -/
abbrev failwith : M Unit β state_exn := raise_Fail1
/- HOL4: Overload handle_fail = ``handle_Fail1`` -/
abbrev handle_fail (x : M Unit β state_exn) (f : M Unit β state_exn) := handle_Fail1 x f

end exception_arity_testProg
