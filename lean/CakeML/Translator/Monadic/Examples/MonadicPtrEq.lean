import CakeML.Translator.Monadic.MlMonadOracle
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace monadic_ptr_eq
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
  ptr_state = <| oracle : num -> bool; count : num |>
End -/
structure ptr_state where
  oracle : Nat → Prop
  count : Nat
  deriving Nonempty
private def samePtr (x y : α) : M ptr_state Prop β := Mptr_eq ptr_state.oracle (fun o s => {s with oracle := o}) x y
/- HOL4: ∀x y.
    ptr_twice x y =
    st_ex_bind (Mptr_eq ptr_state_oracle (λoracle s. s with oracle := oracle) x y)
      (λfirst.
         st_ex_bind (Mptr_eq ptr_state_oracle (λoracle s. s with oracle := oracle) x y)
           (λsecond. st_ex_return (first,second))) -/
def ptr_twice (x y : Nat) : M ptr_state (Prop × Prop) β := st_ex_bind (samePtr x y) fun a => st_ex_bind (samePtr x y) fun b => st_ex_return (a,b)
/- HOL4: ∀x y.
    ptr_retry x y =
    st_ex_bind (Mptr_eq ptr_state_oracle (λoracle s. s with oracle := oracle) x y)
      (λsame. if same then st_ex_return T else Mptr_eq ptr_state_oracle (λoracle s. s with oracle := oracle) x y) -/
def ptr_retry (x y : Nat) : M ptr_state Prop β := st_ex_bind (samePtr x y) fun q => if q then st_ex_return True else samePtr x y
/- HOL4: ∀xs ys. ptr_list xs ys = Mptr_eq ptr_state_oracle (λoracle s. s with oracle := oracle) xs ys -/
def ptr_list (x y : List Nat) : M ptr_state Prop β := samePtr x y
/- HOL4: monadic_ptr_eq_env = write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def monadic_ptr_eq_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: ptr_twice_v =
  Closure (merge_env monadic_ptr_eq_env init_env) «x»
    (Fun «y»
       (Let (SOME «first») (App PtrEq [Var (Short «x»); Var (Short «y»)])
          (Let (SOME «second») (App PtrEq [Var (Short «x»); Var (Short «y»)])
             (Con NONE [Var (Short «first»); Var (Short «second»)])))) -/
def ptr_twice_v : v :=
  Closure (merge_env monadic_ptr_eq_env init_env) (mlit "x") (ast.Fun (mlit "y") (ast.Let (some (mlit "first")) (ast.App ast.PtrEq [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]) (ast.Let (some (mlit "second")) (ast.App ast.PtrEq [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]) (ast.Con none [ast.Var (Short (mlit "first")), ast.Var (Short (mlit "second"))]))))
/- HOL4: monadic_ptr_eq_env_0 = write «ptr_twice» ptr_twice_v monadic_ptr_eq_env -/
def monadic_ptr_eq_env_0 : sem_env v :=
  write (mlit "ptr_twice") ptr_twice_v monadic_ptr_eq_env
/- HOL4: ptr_retry_v =
  Closure (merge_env monadic_ptr_eq_env_0 init_env) «x»
    (Fun «y»
       (Let (SOME «same») (App PtrEq [Var (Short «x»); Var (Short «y»)])
          (If (Var (Short «same»)) (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
             (App PtrEq [Var (Short «x»); Var (Short «y»)])))) -/
def ptr_retry_v : v :=
  Closure (merge_env monadic_ptr_eq_env_0 init_env) (mlit "x") (ast.Fun (mlit "y") (ast.Let (some (mlit "same")) (ast.App ast.PtrEq [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]) (ast.If (ast.Var (Short (mlit "same"))) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.App ast.PtrEq [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))))
/- HOL4: monadic_ptr_eq_env_1 = write «ptr_retry» ptr_retry_v monadic_ptr_eq_env_0 -/
def monadic_ptr_eq_env_1 : sem_env v :=
  write (mlit "ptr_retry") ptr_retry_v monadic_ptr_eq_env_0
/- HOL4: ptr_list_v =
  Closure (merge_env monadic_ptr_eq_env_1 init_env) «xs» (Fun «ys» (App PtrEq [Var (Short «xs»); Var (Short «ys»)])) -/
def ptr_list_v : v :=
  Closure (merge_env monadic_ptr_eq_env_1 init_env) (mlit "xs") (ast.Fun (mlit "ys") (ast.App ast.PtrEq [ast.Var (Short (mlit "xs")), ast.Var (Short (mlit "ys"))]))
/- HOL4: monadic_ptr_eq_env_2 = write «ptr_list» ptr_list_v monadic_ptr_eq_env_1 -/
def monadic_ptr_eq_env_2 : sem_env v :=
  write (mlit "ptr_list") ptr_list_v monadic_ptr_eq_env_1
/- HOL4: ∀ffi po.
    monadic_ptr_eq_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def monadic_ptr_eq_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀f0 f n. ptr_state f n with oracle updated_by f0 = ptr_state (f0 f) n -/
def ptr_state.oracle_fupd (g : (Nat → Prop) → Nat → Prop) (s : ptr_state) : ptr_state := {s with oracle := g s.oracle}
/- HOL4: ∀f0 f n. ptr_state f n with count updated_by f0 = ptr_state f (f0 n) -/
def ptr_state.count_fupd (g : (Nat) → Nat) (s : ptr_state) : ptr_state := {s with count := g s.count}
/- HOL4: ∀a0 a1 f. ptr_state_CASE (ptr_state a0 a1) f = f a0 a1 -/
def ptr_state_CASE {ρ : Type} (z : ptr_state) (h0 : (Nat → Prop) → (Nat) → ρ) : ρ :=
  match z with
  | .mk x0 x1 => h0 x0 x1
/- HOL4: ∀a0 a1. ptr_state_size (ptr_state a0 a1) = 1 + a1 -/
/- HOL4: ∀a0 a1. ptr_state_size (ptr_state a0 a1) = 1 + a1 -/
def ptr_state_size : ptr_state → Nat
  | .mk x0 x1 => 1 + x1
/- HOL4: (∀a. ptr_state_ABS (ptr_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ptr_state_REP (ptr_state_ABS r) = r -/
private structure ptr_stateBij where
  abs : ((Nat → Prop) × (Nat)) → ptr_state
  rep : ptr_state → ((Nat → Prop) × (Nat))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def ptr_stateFrom : ((Nat → Prop) × (Nat)) → ptr_state
  | (x0,x1) => .mk x0 x1
private def ptr_stateTo : ptr_state → ((Nat → Prop) × (Nat))
  | .mk x0 x1 => (x0,x1)
private def ptr_stateChoice : ptr_stateBij  :=
  Classical.choice ⟨⟨ptr_stateFrom, ptr_stateTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. ptr_state_ABS (ptr_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ptr_state_REP (ptr_state_ABS r) = r -/
def ptr_state_ABS := (ptr_stateChoice ).abs
/- HOL4: (∀a. ptr_state_ABS (ptr_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ptr_state_REP (ptr_state_ABS r) = r -/
def ptr_state_REP := (ptr_stateChoice ).rep
/- HOL4: ptr_state_CONS = ptr_state_ABS -/
/- HOL4: ptr_state_CONS = ptr_state_ABS -/
def ptr_state_CONS := (ptr_stateChoice ).abs

/- HOL4: same_ptr = Mptr_eq ptr_state_oracle (λoracle s. s with oracle := oracle) -/
abbrev same_ptr (x y : α) : M ptr_state Prop β := samePtr x y

/- HOL4: ORACLE_ACCESSORS ptr_state_oracle (λoracle s. s with oracle := oracle)
    ((λs. emp):ptr_state -> hprop, p:'ffi ffi_proj) -/
theorem ptr_oracle_accessors (p : ffi_proj φ) :
    ml_monad_oracle.ORACLE_ACCESSORS ptr_state.oracle (fun oracle s => {s with oracle := oracle})
      ((fun _ : ptr_state => (emp : hprop)), p) := by
  exact fun _ _ => ⟨rfl,rfl⟩

/- HOL4: ptr_twice 7 7 <| oracle := (λi. i = 0); count := 42 |> =
    (M_success (T,F), <| oracle := (λi. F); count := 42 |>) -/
theorem ptr_twice_model : ptr_twice (β := α) 7 7 {oracle := fun i => i = 0, count := 42} =
    (M_success (True, False), {oracle := fun _ => False, count := 42}) := by
  simp [ptr_twice,st_ex_bind,samePtr,Mptr_eq,st_ex_return]

end monadic_ptr_eq
