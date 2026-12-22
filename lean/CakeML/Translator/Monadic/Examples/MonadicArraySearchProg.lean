import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace monadic_array_searchProg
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
  state_array = <| arr : num list |> (* single resizeable array *)
End -/
structure state_array where
  arr : List Nat
  deriving Nonempty
/- HOL4: Datatype:
  state_exn = Subscript
End -/
inductive state_exn where
  | Subscript : state_exn
  deriving Nonempty
export state_exn (Subscript)
/- HOL4: raise_Subscript = (λstate. (M_failure Subscript,state)) -/
def raise_Subscript  : M state_array β state_exn := fun s => (M_failure (Subscript ),s)
/- HOL4: ∀x f.
    handle_Subscript x f =
    (λstate. case x state of (M_success y,state) => (M_success y,state) | (M_failure Subscript,state) => f state) -/
def handle_Subscript (x : M state_array β state_exn) (f : M state_array β state_exn) : M state_array β state_exn := fun s =>
  match x s with
  | (.M_failure (.Subscript ),t) => f  t
  | r => r
/- HOL4: STATE_EXN_v Subscript = Conv (SOME (ExnStamp 3)) [] -/
def STATE_EXN_v : state_exn → v
  | .Subscript  => Conv (some (ExnStamp 3)) []
/- HOL4: ∀v. STATE_EXN_TYPE Subscript v ⇔ v = Conv (SOME (ExnStamp 3)) [] -/
def STATE_EXN_TYPE : state_exn → v → Prop
  | .Subscript ,w => w = Conv (some (ExnStamp 3)) []
/- HOL4: get_arr = (λstate. (M_success state.arr,state)) -/
def get_arr : M state_array (List Nat) γ := fun s => (M_success s.arr,s)
/- HOL4: ∀x. set_arr x = (λstate. (M_success (),state with arr := x)) -/
def set_arr (x : List Nat) : M state_array Unit γ := fun s => (M_success (),{s with arr := x})
/- HOL4: arr_length = Marray_length (λstate. state.arr) -/
def arr_length : M state_array Nat γ := Marray_length state_array.arr
/- HOL4: arr_sub = Marray_sub (λstate. state.arr) Subscript -/
def arr_sub : Nat → M state_array Nat state_exn := Marray_sub state_array.arr Subscript
/- HOL4: update_arr = Marray_update (λstate. state.arr) (λx state. state with arr := x) Subscript -/
def update_arr := Marray_update state_array.arr (fun x (s : state_array) => {s with arr := x}) Subscript
/- HOL4: alloc_arr = Marray_alloc (λx state. state with arr := x) -/
def alloc_arr (n : Nat) (x : Nat) : M state_array Unit γ := Marray_alloc (fun x (s : state_array) => {s with arr := x}) n x
/- HOL4: rarray_init_arr = [] -/
def rarray_init_arr : List Nat := []
/- HOL4: rarray_init_arr_v = [] -/
def rarray_init_arr_v : List v := []
/- HOL4: rarray_init_arr_loc = Loc T 0 -/
def rarray_init_arr_loc := Loc True 0
/- HOL4: rarray_init_arr_ref = Loc T 1 -/
def rarray_init_arr_ref := Loc True 1
/- HOL4: STATE_ARRAY = (λstate. RARRAY_REL NUM rarray_init_arr_ref state.arr) -/
def STATE_ARRAY (s : state_array) : hprop := RARRAY_REL NUM rarray_init_arr_ref s.arr
/- HOL4: ∀value start_index.
    linear_search_aux value start_index =
    st_ex_bind arr_length
      (λlen.
         if start_index ≥ len then st_ex_return NONE
         else
           st_ex_bind (arr_sub start_index)
             (λelem. if elem = value then st_ex_return (SOME start_index) else linear_search_aux value (start_index + 1))) -/
def linear_search_aux (x i : Nat) : M state_array (Option Nat) state_exn := fun s =>
  if i ≥ s.arr.length then (M_success none,s)
  else if EL i s.arr = x then (M_success (some i),s)
  else linear_search_aux x (i+1) s
termination_by s => s.arr.length - i
decreasing_by omega
/- HOL4: ∀value. linear_search value = linear_search_aux value 0 -/
def linear_search (x : Nat) := linear_search_aux x 0
/- HOL4: ∀value start finish.
    binary_search_aux value start finish =
    st_ex_bind arr_length
      (λlen.
         if start ≥ finish ∨ finish > len then st_ex_return NONE
         else
           (let
              mid = (finish + start) DIV 2
            in
              st_ex_bind (arr_sub mid)
                (λelem.
                   if value = elem then st_ex_return (SOME mid)
                   else if value < elem then binary_search_aux value start mid
                   else binary_search_aux value (mid + 1) finish))) -/
def binary_search_aux (x i j : Nat) : M state_array (Option Nat) state_exn :=
  st_ex_bind arr_length fun n =>
    if i ≥ j ∨ j > n then st_ex_return none else
    let m := (j+i)/2
    st_ex_bind (arr_sub m) fun y =>
      if x = y then st_ex_return (some m) else if x < y then binary_search_aux x i m else binary_search_aux x (m+1) j
termination_by j-i
decreasing_by all_goals omega
/- HOL4: ∀value. binary_search value = st_ex_bind arr_length (λlen. binary_search_aux value 0 len) -/
def binary_search (x : Nat) := st_ex_bind arr_length (binary_search_aux x 0)
/- HOL4: monadic_array_searchProg_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def monadic_array_searchProg_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: monadic_array_searchProg_env_0 = write «arr» rarray_init_arr_ref monadic_array_searchProg_env -/
def monadic_array_searchProg_env_0 : sem_env v :=
  write (mlit "arr") rarray_init_arr_ref monadic_array_searchProg_env
/- HOL4: linear_search_aux_v =
  Recclosure (merge_env monadic_array_searchProg_env_0 init_env)
    [(«linear_search_aux»,«v4»,
      Fun «v3»
        (Let (SOME «v2») (App Alength [App Opderef [Var (Short «arr»)]])
           (If (App (Test (Compare Geq) IntT) [Var (Short «v3»); Var (Short «v2»)]) (Con (SOME (Short «None»)) [])
              (Let (SOME «v1») (App Asub [App Opderef [Var (Short «arr»)]; Var (Short «v3»)])
                 (If (App (Test Equal IntT) [Var (Short «v1»); Var (Short «v4»)])
                    (Con (SOME (Short «Some»)) [Var (Short «v3»)])
                    (App Opapp
                       [App Opapp [Var (Short «linear_search_aux»); Var (Short «v4»)];
                        App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))))] «linear_search_aux» -/
def linear_search_aux_v : v :=
  Recclosure (merge_env monadic_array_searchProg_env_0 init_env) [((mlit "linear_search_aux"),(mlit "v4"), ast.Fun (mlit "v3") (ast.Let (some (mlit "v2")) (ast.App Alength [ast.App Opderef [ast.Var (Short (mlit "arr"))]]) (ast.If (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "None"))) []) (ast.Let (some (mlit "v1")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v3"))]) (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v4"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v3"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "linear_search_aux")), ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]]))))))] (mlit "linear_search_aux")
/- HOL4: monadic_array_searchProg_env_1 = write «linear_search_aux» linear_search_aux_v monadic_array_searchProg_env_0 -/
def monadic_array_searchProg_env_1 : sem_env v :=
  write (mlit "linear_search_aux") linear_search_aux_v monadic_array_searchProg_env_0
/- HOL4: linear_search_v =
  Closure (merge_env monadic_array_searchProg_env_1 init_env) «v1»
    (App Opapp [App Opapp [Var (Short «linear_search_aux»); Var (Short «v1»)]; Lit (IntLit 0)]) -/
def linear_search_v : v :=
  Closure (merge_env monadic_array_searchProg_env_1 init_env) (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "linear_search_aux")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)])
/- HOL4: monadic_array_searchProg_env_2 = write «linear_search» linear_search_v monadic_array_searchProg_env_1 -/
def monadic_array_searchProg_env_2 : sem_env v :=
  write (mlit "linear_search") linear_search_v monadic_array_searchProg_env_1
/- HOL4: binary_search_aux_v =
  Recclosure (merge_env monadic_array_searchProg_env_2 init_env)
    [(«binary_search_aux»,«v6»,
      Fun «v5»
        (Fun «v4»
           (Let (SOME «v3») (App Alength [App Opderef [Var (Short «arr»)]])
              (If
                 (Log Orelse (App (Test (Compare Geq) IntT) [Var (Short «v5»); Var (Short «v4»)])
                    (App (Test (Compare Gt) IntT) [Var (Short «v4»); Var (Short «v3»)])) (Con (SOME (Short «None»)) [])
                 (Let (SOME «v2»)
                    (App (Arith (Div RoundDown) IntT)
                       [App (Arith Add IntT) [Var (Short «v4»); Var (Short «v5»)]; Lit (IntLit 2)])
                    (Let (SOME «v1») (App Asub [App Opderef [Var (Short «arr»)]; Var (Short «v2»)])
                       (If (App (Test Equal IntT) [Var (Short «v6»); Var (Short «v1»)])
                          (Con (SOME (Short «Some»)) [Var (Short «v2»)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «v6»); Var (Short «v1»)])
                             (App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «binary_search_aux»); Var (Short «v6»)]; Var (Short «v5»)];
                                 Var (Short «v2»)])
                             (App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «binary_search_aux»); Var (Short «v6»)];
                                    App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]]; Var (Short «v4»)])))))))))]
    «binary_search_aux» -/
def binary_search_aux_v : v :=
  Recclosure (merge_env monadic_array_searchProg_env_2 init_env) [((mlit "binary_search_aux"),(mlit "v6"), ast.Fun (mlit "v5") (ast.Fun (mlit "v4") (ast.Let (some (mlit "v3")) (ast.App Alength [ast.App Opderef [ast.Var (Short (mlit "arr"))]]) (ast.If (ast.Log Orelse (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]) (ast.App (ast.Test (ast.Compare ast.Gt) IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))])) (ast.Con (some (Short (mlit "None"))) []) (ast.Let (some (mlit "v2")) (ast.App (ast.Arith (ast.Div RoundDown) IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v5"))], ast.Lit (ast.IntLit 2)]) (ast.Let (some (mlit "v1")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v2"))]) (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v1"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v2"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "binary_search_aux")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "binary_search_aux")), ast.Var (Short (mlit "v6"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v4"))])))))))))] (mlit "binary_search_aux")
/- HOL4: monadic_array_searchProg_env_3 = write «binary_search_aux» binary_search_aux_v monadic_array_searchProg_env_2 -/
def monadic_array_searchProg_env_3 : sem_env v :=
  write (mlit "binary_search_aux") binary_search_aux_v monadic_array_searchProg_env_2
/- HOL4: binary_search_v =
  Closure (merge_env monadic_array_searchProg_env_3 init_env) «v2»
    (Let (SOME «v1») (App Alength [App Opderef [Var (Short «arr»)]])
       (App Opapp
          [App Opapp [App Opapp [Var (Short «binary_search_aux»); Var (Short «v2»)]; Lit (IntLit 0)]; Var (Short «v1»)])) -/
def binary_search_v : v :=
  Closure (merge_env monadic_array_searchProg_env_3 init_env) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Alength [ast.App Opderef [ast.Var (Short (mlit "arr"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "binary_search_aux")), ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v1"))]))
/- HOL4: monadic_array_searchProg_env_4 = write «binary_search» binary_search_v monadic_array_searchProg_env_3 -/
def monadic_array_searchProg_env_4 : sem_env v :=
  write (mlit "binary_search") binary_search_v monadic_array_searchProg_env_3
/- HOL4: ∀ffi po.
    monadic_array_searchProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def monadic_array_searchProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    monadic_array_searchProg_st_0 (ffi,po) =
    <|clock := 0; refs := [Varray rarray_init_arr_v; Refv rarray_init_arr_loc]; ffi := ffi; next_type_stamp := 3;
      next_exn_stamp := 4; eval_state := NONE; ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def monadic_array_searchProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Varray rarray_init_arr_v, Refv rarray_init_arr_loc], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}

private structure TemporaryCode where
  temp_linear_search_code : ast.exp
  temp_binary_search_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: monadic_array_searchProg$@temp____linear_search_code____ : exp -/
def temp_linear_search_code : ast.exp := temporaryCode.temp_linear_search_code
/- HOL4: monadic_array_searchProg$@temp____binary_search_code____ : exp -/
def temp_binary_search_code : ast.exp := temporaryCode.temp_binary_search_code
/- HOL4: ∀v0. (case Subscript of Subscript => v0) = v0 -/
/- HOL4: ∀x v0. (case x of Subscript => v0) = (λm. v0) (state_exn2num x) -/
def state_exn_CASE {ρ : Type} (z : state_exn) (h0 : ρ) : ρ :=
  match z with
  | .Subscript  => h0 
/- HOL4: ∀x. state_exn_size x = 0 -/
/- HOL4: ∀x. state_exn_size x = 0 -/
def state_exn_size : state_exn → Nat
  | .Subscript  => 0
/- HOL4: ∀a. a = Subscript -/
def state_exn2num (_ : state_exn) : Nat := 0
/- HOL4: ∀a. a = Subscript -/
def num2state_exn (_ : Nat) : state_exn := .Subscript
/- HOL4: ∀f l. state_array l with arr updated_by f = state_array (f l) -/
def state_array.arr_fupd (g : (List Nat) → List Nat) (s : state_array) : state_array := {s with arr := g s.arr}
/- HOL4: ∀a0 f. state_array_CASE (state_array a0) f = f a0 -/
def state_array_CASE {ρ : Type} (z : state_array) (h0 : (List Nat) → ρ) : ρ :=
  match z with
  | .mk x0 => h0 x0
/- HOL4: ∀a0. state_array_size (state_array a0) = 1 + list_size (λx. x) a0 -/
/- HOL4: ∀a0. state_array_size (state_array a0) = 1 + list_size (λx. x) a0 -/
def state_array_size : state_array → Nat
  | .mk x0 => 1 + list_size (fun x => x) x0
/- HOL4: (∀a. state_array_ABS (state_array_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_array_REP (state_array_ABS r) = r -/
private structure state_arrayBij where
  abs : ((List Nat)) → state_array
  rep : state_array → ((List Nat))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_arrayFrom : ((List Nat)) → state_array
  | (x0) => .mk x0
private def state_arrayTo : state_array → ((List Nat))
  | .mk x0 => (x0)
private def state_arrayChoice : state_arrayBij  :=
  Classical.choice ⟨⟨state_arrayFrom, state_arrayTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. state_array_ABS (state_array_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_array_REP (state_array_ABS r) = r -/
def state_array_ABS := (state_arrayChoice ).abs
/- HOL4: (∀a. state_array_ABS (state_array_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_array_REP (state_array_ABS r) = r -/
def state_array_REP := (state_arrayChoice ).rep
/- HOL4: state_array_CONS = state_array_ABS -/
/- HOL4: state_array_CONS = state_array_ABS -/
def state_array_CONS := (state_arrayChoice ).abs

end monadic_array_searchProg
