import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace ref_stateProg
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
  state_refs = <| the_num_ref : num |>
End -/
structure state_refs where
  the_num_ref : Nat
  deriving Nonempty
/- HOL4: get_the_num_ref = (λstate. (M_success state.the_num_ref,state)) -/
def get_the_num_ref : M state_refs (Nat) γ := fun s => (M_success s.the_num_ref,s)
/- HOL4: ∀x. set_the_num_ref x = (λstate. (M_success (),state with the_num_ref := x)) -/
def set_the_num_ref (x : Nat) : M state_refs Unit γ := fun s => (M_success (),{s with the_num_ref := x})
/- HOL4: ref_init_the_num_ref = 0 -/
def ref_init_the_num_ref : Nat := 0
/- HOL4: NUM ref_init_the_num_ref ref_init_the_num_ref_v -/
def ref_init_the_num_ref_v := NUM_v ref_init_the_num_ref
/- HOL4: ∀po. ref_init_the_num_ref_refs po = [] -/
def ref_init_the_num_ref_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure ref_init_the_num_refOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: ref_init_the_num_ref_po -/
def ref_init_the_num_ref_po := (Classical.choice (inferInstance : Nonempty ref_init_the_num_refOracle)).fn
/- HOL4: the_num_ref = Loc T 0 -/
def the_num_ref := Loc True 0
/- HOL4: STATE_REFS = (λstate. REF_REL NUM the_num_ref state.the_num_ref) -/
def STATE_REFS (s : state_refs) : hprop := REF_REL NUM the_num_ref s.the_num_ref
/- HOL4: ∀x. simple_fun x = st_ex_return x -/
def simple_fun (x : α) : M β α γ := st_ex_return x
/- HOL4: ∀l. rec_fun l = case l of [] => st_ex_return 0 | x::l' => st_ex_bind (rec_fun l') (λx. st_ex_return (1 + x)) -/
def rec_fun : List α → M β Nat γ
  | [] => st_ex_return 0
  | _::xs => st_ex_bind (rec_fun xs) fun n => st_ex_return (1+n)
/- HOL4: ∀l. calling_fun l = st_ex_bind (rec_fun l) (λx. simple_fun x) -/
def calling_fun (xs : List α) : M β Nat γ := st_ex_bind (rec_fun xs) simple_fun
/- HOL4: ∀x. store_fun x = st_ex_bind get_the_num_ref (λy. set_the_num_ref (x + y)) -/
def store_fun (x : Nat) : M state_refs Unit α := st_ex_bind get_the_num_ref fun y => set_the_num_ref (x+y)
/- HOL4: ∀x y. if_fun x y = if x > y then st_ex_return T else st_ex_return F -/
def if_fun (x y : Nat) : M α Prop β := st_ex_return (x>y)
/- HOL4: ref_stateProg_env = write «ref_init_the_num_ref» ref_init_the_num_ref_v empty_env -/
def ref_stateProg_env : sem_env v :=
  write (mlit "ref_init_the_num_ref") ref_init_the_num_ref_v empty_env
/- HOL4: ref_stateProg_env_0 = write «the_num_ref» the_num_ref ref_stateProg_env -/
def ref_stateProg_env_0 : sem_env v :=
  write (mlit "the_num_ref") the_num_ref ref_stateProg_env
/- HOL4: ref_stateProg_env_1 =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) ref_stateProg_env_0) -/
def ref_stateProg_env_1 : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) ref_stateProg_env_0)
/- HOL4: simple_fun_v = Closure (merge_env ref_stateProg_env_1 init_env) «v1» (Var (Short «v1»)) -/
def simple_fun_v : v :=
  Closure (merge_env ref_stateProg_env_1 init_env) (mlit "v1") (ast.Var (Short (mlit "v1")))
/- HOL4: ref_stateProg_env_2 = write «simple_fun» simple_fun_v ref_stateProg_env_1 -/
def ref_stateProg_env_2 : sem_env v :=
  write (mlit "simple_fun") simple_fun_v ref_stateProg_env_1
/- HOL4: rec_fun_v =
  Recclosure (merge_env ref_stateProg_env_2 init_env)
    [(«rec_fun»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) (MAP Pvar [«v3»; «v2»]),
          Let (SOME «v1») (App Opapp [Var (Short «rec_fun»); Var (Short «v2»)])
            (App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v1»)]))])] «rec_fun» -/
def rec_fun_v : v :=
  Recclosure (merge_env ref_stateProg_env_2 init_env) [((mlit "rec_fun"),(mlit "v4"), ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v3"), (mlit "v2")]), ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "rec_fun")), ast.Var (Short (mlit "v2"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v1"))]))])] (mlit "rec_fun")
/- HOL4: ref_stateProg_env_3 = write «rec_fun» rec_fun_v ref_stateProg_env_2 -/
def ref_stateProg_env_3 : sem_env v :=
  write (mlit "rec_fun") rec_fun_v ref_stateProg_env_2
/- HOL4: calling_fun_v =
  Closure (merge_env ref_stateProg_env_3 init_env) «v2»
    (Let (SOME «v1») (App Opapp [Var (Short «rec_fun»); Var (Short «v2»)])
       (App Opapp [Var (Short «simple_fun»); Var (Short «v1»)])) -/
def calling_fun_v : v :=
  Closure (merge_env ref_stateProg_env_3 init_env) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "rec_fun")), ast.Var (Short (mlit "v2"))]) (ast.App Opapp [ast.Var (Short (mlit "simple_fun")), ast.Var (Short (mlit "v1"))]))
/- HOL4: ref_stateProg_env_4 = write «calling_fun» calling_fun_v ref_stateProg_env_3 -/
def ref_stateProg_env_4 : sem_env v :=
  write (mlit "calling_fun") calling_fun_v ref_stateProg_env_3
/- HOL4: store_fun_v =
  Closure (merge_env ref_stateProg_env_4 init_env) «v2»
    (Let (SOME «v1») (App Opderef [Var (Short «the_num_ref»)])
       (App Opassign [Var (Short «the_num_ref»); App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)]])) -/
def store_fun_v : v :=
  Closure (merge_env ref_stateProg_env_4 init_env) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "the_num_ref"))]) (ast.App Opassign [ast.Var (Short (mlit "the_num_ref")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]))
/- HOL4: ref_stateProg_env_5 = write «store_fun» store_fun_v ref_stateProg_env_4 -/
def ref_stateProg_env_5 : sem_env v :=
  write (mlit "store_fun") store_fun_v ref_stateProg_env_4
/- HOL4: if_fun_v =
  Closure (merge_env ref_stateProg_env_5 init_env) «v1»
    (Fun «v2»
       (If (App (Test (Compare Gt) IntT) [Var (Short «v1»); Var (Short «v2»)])
          (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
          (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))) -/
def if_fun_v : v :=
  Closure (merge_env ref_stateProg_env_5 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test (ast.Compare ast.Gt) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])))
/- HOL4: ref_stateProg_env_6 = write «if_fun» if_fun_v ref_stateProg_env_5 -/
def ref_stateProg_env_6 : sem_env v :=
  write (mlit "if_fun") if_fun_v ref_stateProg_env_5
/- HOL4: ∀ffi po.
    ref_stateProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 2; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := ref_init_the_num_ref_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ref_stateProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 2, next_exn_stamp := 4, ptr_eq_oracle := ref_init_the_num_ref_po x.2}
/- HOL4: ∀ffi po.
    ref_stateProg_st_0 (ffi,po) =
    <|clock := 0; refs := [Refv ref_init_the_num_ref_v]; ffi := ffi; next_type_stamp := 2; next_exn_stamp := 4;
      eval_state := NONE; ptr_eq_oracle := ref_init_the_num_ref_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ref_stateProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_the_num_ref_v], next_type_stamp := 2, next_exn_stamp := 4, ptr_eq_oracle := ref_init_the_num_ref_po x.2}
/- HOL4: ∀ffi po.
    ref_stateProg_st_1 (ffi,po) =
    <|clock := 0; refs := [Refv ref_init_the_num_ref_v]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4;
      eval_state := NONE; ptr_eq_oracle := ref_init_the_num_ref_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ref_stateProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_the_num_ref_v], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := ref_init_the_num_ref_po x.2}

private structure TemporaryCode where
  temp_store_fun_code : ast.exp
  temp_simple_fun_code : ast.exp
  temp_ref_init_the_num_ref_code : ast.exp
  temp_if_fun_code : ast.exp
  temp_calling_fun_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: ref_stateProg$@temp____store_fun_code____ : exp -/
def temp_store_fun_code : ast.exp := temporaryCode.temp_store_fun_code
/- HOL4: ref_stateProg$@temp____simple_fun_code____ : exp -/
def temp_simple_fun_code : ast.exp := temporaryCode.temp_simple_fun_code
/- HOL4: ref_stateProg$@temp____ref_init_the_num_ref_code____ : exp -/
def temp_ref_init_the_num_ref_code : ast.exp := temporaryCode.temp_ref_init_the_num_ref_code
/- HOL4: ref_stateProg$@temp____if_fun_code____ : exp -/
def temp_if_fun_code : ast.exp := temporaryCode.temp_if_fun_code
/- HOL4: ref_stateProg$@temp____calling_fun_code____ : exp -/
def temp_calling_fun_code : ast.exp := temporaryCode.temp_calling_fun_code
/- HOL4: ∀f n. state_refs n with the_num_ref updated_by f = state_refs (f n) -/
def state_refs.the_num_ref_fupd (g : (Nat) → Nat) (s : state_refs) : state_refs := {s with the_num_ref := g s.the_num_ref}
/- HOL4: ∀a0 f. state_refs_CASE (state_refs a0) f = f a0 -/
def state_refs_CASE {ρ : Type} (z : state_refs) (h0 : (Nat) → ρ) : ρ :=
  match z with
  | .mk x0 => h0 x0
/- HOL4: ∀a0. state_refs_size (state_refs a0) = 1 + a0 -/
/- HOL4: ∀a0. state_refs_size (state_refs a0) = 1 + a0 -/
def state_refs_size : state_refs → Nat
  | .mk x0 => 1 + x0
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
private structure state_refsBij where
  abs : ((Nat)) → state_refs
  rep : state_refs → ((Nat))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_refsFrom : ((Nat)) → state_refs
  | (x0) => .mk x0
private def state_refsTo : state_refs → ((Nat))
  | .mk x0 => (x0)
private def state_refsChoice : state_refsBij  :=
  Classical.choice ⟨⟨state_refsFrom, state_refsTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
def state_refs_ABS := (state_refsChoice ).abs
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
def state_refs_REP := (state_refsChoice ).rep
/- HOL4: state_refs_CONS = state_refs_ABS -/
/- HOL4: state_refs_CONS = state_refs_ABS -/
def state_refs_CONS := (state_refsChoice ).abs

end ref_stateProg
