import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace exceptionProg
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
  state_exn = Fail1 string | Fail2 int
End -/
inductive state_exn where
  | Fail1 : string → state_exn
  | Fail2 : Int → state_exn
  deriving Nonempty
export state_exn (Fail1 Fail2)
/- HOL4: ∀e1. failwith e1 = (λstate. (M_failure (Fail1 e1),state)) -/
def raise_Fail1 (x0 : string) : M Unit β state_exn := fun s => (M_failure (Fail1 x0),s)
/- HOL4: ∀x f.
    handle_fail x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail1 e1),state) => f e1 state
       | (M_failure (Fail2 e1),state) => (M_failure (Fail2 e1),state)) -/
def handle_Fail1 (x : M Unit β state_exn) (f : string → M Unit β state_exn) : M Unit β state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail1 x0),t) => f x0 t
  | r => r
/- HOL4: ∀e1. raise_Fail2 e1 = (λstate. (M_failure (Fail2 e1),state)) -/
def raise_Fail2 (x0 : Int) : M Unit β state_exn := fun s => (M_failure (Fail2 x0),s)
/- HOL4: ∀x f.
    handle_Fail2 x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail1 e1),state) => (M_failure (Fail1 e1),state)
       | (M_failure (Fail2 e1),state) => f e1 state) -/
def handle_Fail2 (x : M Unit β state_exn) (f : Int → M Unit β state_exn) : M Unit β state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail2 x0),t) => f x0 t
  | r => r
/- HOL4: (∀s. STATE_EXN_v (Fail1 s) = Conv (SOME (ExnStamp 4)) [LIST_v CHAR_v s]) ∧
  ∀i. STATE_EXN_v (Fail2 i) = Conv (SOME (ExnStamp 5)) [INT_v i] -/
def STATE_EXN_v : state_exn → v
  | .Fail1 x0 => Conv (some (ExnStamp 4)) [LIST_v CHAR_v x0]
  | .Fail2 x0 => Conv (some (ExnStamp 5)) [INT_v x0]
/- HOL4: (∀x_1_x1_1_ v.
     STATE_EXN_TYPE (Fail1 x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (ExnStamp 4)) [v2_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v2_1) ∧
  ∀x_2_x2_1_ v. STATE_EXN_TYPE (Fail2 x_2_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (ExnStamp 5)) [v1_1] ∧ INT x_2_x2_1_ v1_1 -/
def STATE_EXN_TYPE : state_exn → v → Prop
  | .Fail1 x0,w => ∃ u0, w = Conv (some (ExnStamp 4)) [u0] ∧ LIST_TYPE CHAR x0 u0
  | .Fail2 x0,w => ∃ u0, w = Conv (some (ExnStamp 5)) [u0] ∧ INT x0 u0
/- HOL4: ∀b. assert b = if b then failwith "assert" else st_ex_return () -/
def «assert» (b : Prop) : M Unit Unit state_exn := if b then raise_Fail1 (HOL.lit "assert") else st_ex_return ()
/- HOL4: ∀n. decrease n = st_ex_ignore_bind (assert (n > 0)) (st_ex_return (n − 1)) -/
def decrease (n : Nat) := st_ex_ignore_bind («assert» (n > 0)) (st_ex_return (n-1))
/- HOL4: ∀n. handle_decrease n = handle_fail (decrease n) (λe. st_ex_return 0) -/
def handle_decrease (n : Nat) := handle_Fail1 (decrease n) (fun _ => st_ex_return 0)
/- HOL4: exceptionProg_env = write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def exceptionProg_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: exceptionProg_env_0 =
  write_cons «Fail1» (LENGTH [Atapp [Atapp [] (Short «char»)] (Short «list»)],ExnStamp 4) exceptionProg_env -/
def exceptionProg_env_0 : sem_env v :=
  write_cons (mlit "Fail1") (LENGTH [ast.Atapp [ast.Atapp [] (Short (mlit "char"))] (Short (mlit "list"))],ExnStamp 4) exceptionProg_env
/- HOL4: exceptionProg_env_1 = write_cons «Fail2» (LENGTH [Atapp [] (Short «int»)],ExnStamp 5) exceptionProg_env_0 -/
def exceptionProg_env_1 : sem_env v :=
  write_cons (mlit "Fail2") (LENGTH [ast.Atapp [] (Short (mlit "int"))],ExnStamp 5) exceptionProg_env_0
/- HOL4: assert_v =
  Closure (merge_env exceptionProg_env_1 init_env) «v1»
    (If (Var (Short «v1»))
       (Raise
          (Con (SOME (Short «Fail1»))
             [Con (SOME (Short «::»))
                [Lit (Char #"a");
                 Con (SOME (Short «::»))
                   [Lit (Char #"s");
                    Con (SOME (Short «::»))
                      [Lit (Char #"s");
                       Con (SOME (Short «::»))
                         [Lit (Char #"e");
                          Con (SOME (Short «::»))
                            [Lit (Char #"r"); Con (SOME (Short «::»)) [Lit (Char #"t"); Con (SOME (Short «[]»)) []]]]]]]]))
       (Con NONE [])) -/
def assert_v : v :=
  Closure (merge_env exceptionProg_env_1 init_env) (mlit "v1") (ast.If (ast.Var (Short (mlit "v1"))) (ast.Raise (ast.Con (some (Short (mlit "Fail1"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 97)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 115)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 115)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 101)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 114)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 116)), ast.Con (some (Short (mlit "[]"))) []]]]]]]])) (ast.Con none []))
/- HOL4: exceptionProg_env_2 = write «assert» assert_v exceptionProg_env_1 -/
def exceptionProg_env_2 : sem_env v :=
  write (mlit "assert") assert_v exceptionProg_env_1
/- HOL4: decrease_v =
  Closure (merge_env exceptionProg_env_2 init_env) «v2»
    (Let (SOME «v1») (App Opapp [Var (Short «assert»); App (Test (Compare Gt) IntT) [Var (Short «v2»); Lit (IntLit 0)]])
       (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)])) -/
def decrease_v : v :=
  Closure (merge_env exceptionProg_env_2 init_env) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "assert")), ast.App (ast.Test (ast.Compare ast.Gt) IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 0)]]) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]))
/- HOL4: exceptionProg_env_3 = write «decrease» decrease_v exceptionProg_env_2 -/
def exceptionProg_env_3 : sem_env v :=
  write (mlit "decrease") decrease_v exceptionProg_env_2
/- HOL4: handle_decrease_v =
  Closure (merge_env exceptionProg_env_3 init_env) «v2»
    (Handle (App Opapp [Var (Short «decrease»); Var (Short «v2»)])
       [(Pcon (SOME (Short «Fail1»)) [Pvar «v1»],Lit (IntLit 0))]) -/
def handle_decrease_v : v :=
  Closure (merge_env exceptionProg_env_3 init_env) (mlit "v2") (ast.Handle (ast.App Opapp [ast.Var (Short (mlit "decrease")), ast.Var (Short (mlit "v2"))]) [(ast.Pcon (some (Short (mlit "Fail1"))) [ast.Pvar (mlit "v1")],ast.Lit (ast.IntLit 0))])
/- HOL4: exceptionProg_env_4 = write «handle_decrease» handle_decrease_v exceptionProg_env_3 -/
def exceptionProg_env_4 : sem_env v :=
  write (mlit "handle_decrease") handle_decrease_v exceptionProg_env_3
/- HOL4: ∀ffi po.
    exceptionProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def exceptionProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    exceptionProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def exceptionProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    exceptionProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 6; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def exceptionProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 6, ptr_eq_oracle := x.2}

private structure TemporaryCode where
  temp_handle_decrease_code : ast.exp
  temp_decrease_code : ast.exp
  temp_assert_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: exceptionProg$@temp____handle_decrease_code____ : exp -/
def temp_handle_decrease_code : ast.exp := temporaryCode.temp_handle_decrease_code
/- HOL4: exceptionProg$@temp____decrease_code____ : exp -/
def temp_decrease_code : ast.exp := temporaryCode.temp_decrease_code
/- HOL4: exceptionProg$@temp____assert_code____ : exp -/
def temp_assert_code : ast.exp := temporaryCode.temp_assert_code
/- HOL4: STATE_STORE = (λstate. emp) -/
/- HOL4: STATE_STORE = (λstate. emp) -/
def STATE_STORE (_ : Unit) : hprop := emp
/- HOL4: ∀st1 v2. decrease_side st1 v2 ⇔ FST (assert (v2 > 0) ()) = M_success () ⇒ 1 ≤ v2 -/
/- HOL4: ∀st1 v2. decrease_side st1 v2 ⇔ FST (assert (v2 > 0) ()) = M_success () ⇒ 1 ≤ v2 -/
def decrease_side (_ : Unit) (n : Nat) := («assert» (n>0) ()).1 = M_success () → 1 ≤ n
/- HOL4: ∀st1 v2. handle_decrease_side st1 v2 ⇔ decrease_side () v2 -/
/- HOL4: ∀st1 v2. handle_decrease_side st1 v2 ⇔ decrease_side () v2 -/
def handle_decrease_side (_ : Unit) (n : Nat) := decrease_side () n
/- HOL4: (∀a0 f f0. state_exn_CASE (Fail1 a0) f f0 = f a0) ∧ ∀a0 f f0. state_exn_CASE (Fail2 a0) f f0 = f0 a0 -/
def state_exn_CASE {ρ : Type} (z : state_exn) (h0 : (string) → ρ) (h1 : (Int) → ρ) : ρ :=
  match z with
  | .Fail1 x0 => h0 x0
  | .Fail2 x0 => h1 x0
/- HOL4: (∀a0. state_exn_size (Fail1 a0) = 1 + list_size char_size a0) ∧ ∀a0. state_exn_size (Fail2 a0) = 1 -/
/- HOL4: (∀a0. state_exn_size (Fail1 a0) = 1 + list_size char_size a0) ∧ ∀a0. state_exn_size (Fail2 a0) = 1 -/
def state_exn_size : state_exn → Nat
  | .Fail1 x0 => 1 + list_size char_size x0
  | .Fail2 x0 => 1
/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
private structure state_exnBij where
  abs : ((string)) ⊕ ((Int)) → state_exn
  rep : state_exn → ((string)) ⊕ ((Int))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_exnFrom : ((string)) ⊕ ((Int)) → state_exn
  | Sum.inl (x0) => .Fail1 x0
  | Sum.inr ((x0)) => .Fail2 x0
private def state_exnTo : state_exn → ((string)) ⊕ ((Int))
  | .Fail1 x0 => Sum.inl (x0)
  | .Fail2 x0 => Sum.inr ((x0))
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
abbrev failwith : string → M Unit β state_exn := raise_Fail1
/- HOL4: Overload handle_fail = ``handle_Fail1`` -/
abbrev handle_fail (x : M Unit β state_exn) (f : string → M Unit β state_exn) := handle_Fail1 x f

end exceptionProg
