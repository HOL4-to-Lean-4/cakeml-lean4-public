-- Translation of CakeML `translator/monadic/examples/monadic_helloProgScript.sml` (milestone 7).
import CakeML.Basis.BasisProg
import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Translator.Monadic.CfMonad

noncomputable section
open Classical
namespace monadic_helloProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude
open cfHeapsBase set_sep ml_monadBase
open ml_monad_translatorBase
open fsFFI (IO_fs IO_fs_size)
open TextIOProof (MONAD_IO print)
open basisProg (basisProg_env_9)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ φ : Type}

/- HOL4: Datatype:
  state_refs = <| the_num_ref : num
                ; stdio : IO_fs |> -/
structure state_refs where
  the_num_ref : Nat
  stdio : IO_fs
instance : Nonempty state_refs := ⟨⟨Classical.ofNonempty, Classical.ofNonempty⟩⟩
/- HOL4: ∀f n I. state_refs n I with the_num_ref updated_by f = state_refs (f n) I -/
def state_refs.the_num_ref_fupd (f : Nat → Nat) (x : state_refs) : state_refs := { x with the_num_ref := f x.the_num_ref }
/- HOL4: ∀f n I. state_refs n I with stdio updated_by f = state_refs n (f I) -/
def state_refs.stdio_fupd (f : IO_fs → IO_fs) (x : state_refs) : state_refs := { x with stdio := f x.stdio }
/- HOL4: ∀a0 a1 f. state_refs_CASE (state_refs a0 a1) f = f a0 a1 -/
def state_refs_CASE {ρ : Type} : state_refs → ((Nat) → (IO_fs) → ρ) → ρ
  | .mk a0 a1, f => f a0 a1
/- HOL4: ∀a0 a1. state_refs_size (state_refs a0 a1) = 1 + a0 + IO_fs_size a1 -/
def state_refs_size  : state_refs → Nat
  | .mk a0 a1 => (1 + a0) + (IO_fs_size a1)
def Aux.state_refs_from : ((Nat) × (IO_fs)) → state_refs
  | (x0, x1) => .mk x0 x1
def Aux.state_refs_to : state_refs → ((Nat) × (IO_fs))
  | .mk x0 x1 => (x0, x1)
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
def Aux.state_refs_bij : HOL.Aux.DatatypeBijection (((Nat) × (IO_fs))) state_refs :=
  Classical.choice ⟨⟨Aux.state_refs_from, Aux.state_refs_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
def state_refs_ABS : ((Nat) × (IO_fs)) → state_refs := Aux.state_refs_bij.abs
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
def state_refs_REP : state_refs → ((Nat) × (IO_fs)) := Aux.state_refs_bij.rep
/- HOL4: state_refs_CONS = state_refs_ABS -/
def state_refs_CONS : ((Nat) × (IO_fs)) → state_refs := state_refs_ABS

/- HOL4: the overload stdio = liftM state_refs_stdio stdio_fupd -/
abbrev stdio (f : M IO_fs α β) : M state_refs α β := liftM state_refs.stdio state_refs.stdio_fupd f

/- HOL4: get_the_num_ref = (λstate. (M_success state.the_num_ref,state)) -/
def get_the_num_ref : M state_refs Nat γ := fun s => (M_success s.the_num_ref, s)
/- HOL4: ∀x. set_the_num_ref x = (λstate. (M_success (),state with the_num_ref := x)) -/
def set_the_num_ref (x : Nat) : M state_refs Unit γ := fun s => (M_success (), { s with the_num_ref := x })
/- HOL4: get_stdio = (λstate. (M_success state.stdio,state)) -/
def get_stdio : M state_refs IO_fs γ := fun s => (M_success s.stdio, s)
/- HOL4: ∀x. set_stdio x = (λstate. (M_success (),state with stdio := x)) -/
def set_stdio (x : IO_fs) : M state_refs Unit γ := fun s => (M_success (), { s with stdio := x })
/- HOL4: ref_init_the_num_ref = 0 -/
def ref_init_the_num_ref : Nat := 0
/- HOL4: ref_init_the_num_ref_v, specified by the saved theorem NUM ref_init_the_num_ref ref_init_the_num_ref_v
   (which determines it) -/
def ref_init_the_num_ref_v : v := Litv (ast.IntLit (ref_init_the_num_ref : Nat))
/- HOL4: the_num_ref = Loc T 2 -/
def the_num_ref : v := Loc True 2
/- HOL4: STATE_REFS = (λstate. REF_REL NUM the_num_ref state.the_num_ref * MONAD_IO state.stdio) -/
def STATE_REFS (s : state_refs) : hprop := STAR (REF_REL NUM the_num_ref s.the_num_ref) (MONAD_IO s.stdio)

/- HOL4: ∀x. simple_fun x = st_ex_return x -/
def simple_fun (x : α) : M β α γ := st_ex_return x
/- HOL4: ∀l. rec_fun l = case l of [] => st_ex_return 0 | x::l' => st_ex_bind (rec_fun l') (λx. st_ex_return (1 + x)) -/
def rec_fun : List α → M β Nat γ
  | [] => st_ex_return 0
  | _ :: l' => st_ex_bind (rec_fun l') fun x => st_ex_return (1 + x)
/- HOL4: ∀l. calling_fun l = st_ex_bind (rec_fun l) (λx. simple_fun x) -/
def calling_fun (l : List α) : M β Nat γ := st_ex_bind (rec_fun l) fun x => simple_fun x
/- HOL4: ∀x. store_fun x = st_ex_bind get_the_num_ref (λy. set_the_num_ref (x + y)) -/
def store_fun (x : Nat) : M state_refs Unit α := st_ex_bind get_the_num_ref fun y => set_the_num_ref (x + y)
/- HOL4: ∀x. io_fun x = st_ex_bind get_the_num_ref (λy. set_the_num_ref (x + y)) -/
def io_fun (x : Nat) : M state_refs Unit α := st_ex_bind get_the_num_ref fun y => set_the_num_ref (x + y)
/- HOL4: ∀x y. if_fun x y = if x > y then st_ex_return T else st_ex_return F -/
def if_fun (x y : Nat) : M α Prop β := if x > y then st_ex_return True else st_ex_return False
/- HOL4: ∀u. hello u = stdio (print «Hello») -/
def hello (_ : Unit) : M state_refs Unit Unit := stdio (print (mlit "Hello"))

/- HOL4: ∀po. ref_init_the_num_ref_refs po = [] -/
def ref_init_the_num_ref_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure ref_init_the_num_refOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: ref_init_the_num_ref_po (a constant without a saved equation) -/
def ref_init_the_num_ref_po := (Classical.choice (inferInstance : Nonempty ref_init_the_num_refOracle)).fn
/- HOL4: monadic_helloProg_env = write «ref_init_the_num_ref» ref_init_the_num_ref_v basisProg_env_9 -/
def monadic_helloProg_env : sem_env v :=
  write (mlit "ref_init_the_num_ref") ref_init_the_num_ref_v basisProg_env_9
/- HOL4: monadic_helloProg_env_0 = write «the_num_ref» the_num_ref monadic_helloProg_env -/
def monadic_helloProg_env_0 : sem_env v :=
  write (mlit "the_num_ref") the_num_ref monadic_helloProg_env
/- HOL4: simple_fun_v = Closure (merge_env monadic_helloProg_env_0 init_env) «v1» (Var (Short «v1»)) -/
def simple_fun_v : v :=
  Closure (merge_env monadic_helloProg_env_0 init_env) (mlit "v1") (ast.Var (Short (mlit "v1")))
/- HOL4: monadic_helloProg_env_1 = write «simple_fun» simple_fun_v monadic_helloProg_env_0 -/
def monadic_helloProg_env_1 : sem_env v :=
  write (mlit "simple_fun") simple_fun_v monadic_helloProg_env_0
/- HOL4: rec_fun_v =
  Recclosure (merge_env monadic_helloProg_env_1 init_env)
    [(«rec_fun»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) (MAP Pvar [«v3»; «v2»]),
          Let (SOME «v1») (App Opapp [Var (Short «rec_fun»); Var (Short «v2»)])
            (App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v1»)]))])] «rec_fun» -/
def rec_fun_v : v :=
  Recclosure (merge_env monadic_helloProg_env_1 init_env) [((mlit "rec_fun"), (mlit "v4"), ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []), ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v3"), (mlit "v2")]), ast.Let (some (mlit "v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "rec_fun")), ast.Var (Short (mlit "v2"))]) (ast.App (ast.Arith ast.Add ast.IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v1"))]))])] (mlit "rec_fun")
/- HOL4: monadic_helloProg_env_2 = write «rec_fun» rec_fun_v monadic_helloProg_env_1 -/
def monadic_helloProg_env_2 : sem_env v :=
  write (mlit "rec_fun") rec_fun_v monadic_helloProg_env_1
/- HOL4: calling_fun_v =
  Closure (merge_env monadic_helloProg_env_2 init_env) «v2»
    (Let (SOME «v1») (App Opapp [Var (Short «rec_fun»); Var (Short «v2»)])
       (App Opapp [Var (Short «simple_fun»); Var (Short «v1»)])) -/
def calling_fun_v : v :=
  Closure (merge_env monadic_helloProg_env_2 init_env) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "rec_fun")), ast.Var (Short (mlit "v2"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "simple_fun")), ast.Var (Short (mlit "v1"))]))
/- HOL4: monadic_helloProg_env_3 = write «calling_fun» calling_fun_v monadic_helloProg_env_2 -/
def monadic_helloProg_env_3 : sem_env v :=
  write (mlit "calling_fun") calling_fun_v monadic_helloProg_env_2
/- HOL4: store_fun_v =
  Closure (merge_env monadic_helloProg_env_3 init_env) «v2»
    (Let (SOME «v1») (App Opderef [Var (Short «the_num_ref»)])
       (App Opassign [Var (Short «the_num_ref»); App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)]])) -/
def store_fun_v : v :=
  Closure (merge_env monadic_helloProg_env_3 init_env) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App ast.Opderef [ast.Var (Short (mlit "the_num_ref"))]) (ast.App ast.Opassign [ast.Var (Short (mlit "the_num_ref")), ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]))
/- HOL4: monadic_helloProg_env_4 = write «store_fun» store_fun_v monadic_helloProg_env_3 -/
def monadic_helloProg_env_4 : sem_env v :=
  write (mlit "store_fun") store_fun_v monadic_helloProg_env_3
/- HOL4: if_fun_v =
  Closure (merge_env monadic_helloProg_env_4 init_env) «v1»
    (Fun «v2»
       (If (App (Test (Compare Gt) IntT) [Var (Short «v1»); Var (Short «v2»)])
          (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
          (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))) -/
def if_fun_v : v :=
  Closure (merge_env monadic_helloProg_env_4 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test (ast.Compare ast.Gt) ast.IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])))
/- HOL4: monadic_helloProg_env_5 = write «if_fun» if_fun_v monadic_helloProg_env_4 -/
def monadic_helloProg_env_5 : sem_env v :=
  write (mlit "if_fun") if_fun_v monadic_helloProg_env_4
/- HOL4: hello_v =
  Closure (merge_env monadic_helloProg_env_5 init_env) «v1» (App Opapp [Var (Short «print»); Lit (StrLit «Hello»)]) -/
def hello_v : v :=
  Closure (merge_env monadic_helloProg_env_5 init_env) (mlit "v1") (ast.App ast.Opapp [ast.Var (Short (mlit "print")), ast.Lit (ast.StrLit (mlit "Hello"))])
/- HOL4: monadic_helloProg_env_6 = write «hello» hello_v monadic_helloProg_env_5 -/
def monadic_helloProg_env_6 : sem_env v :=
  write (mlit "hello") hello_v monadic_helloProg_env_5
/- HOL4: ∀ffi po.
    monadic_helloProg_st (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 41; next_exn_stamp := 11; eval_state := NONE;
      ptr_eq_oracle := ref_init_the_num_ref_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def monadic_helloProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 41, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := ref_init_the_num_ref_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    monadic_helloProg_st_0 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         Refv ref_init_the_num_ref_v]; ffi := ffi; next_type_stamp := 41; next_exn_stamp := 11; eval_state := NONE;
      ptr_eq_oracle := ref_init_the_num_ref_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def monadic_helloProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0)), Refv ref_init_the_num_ref_v], ffi := x.1, next_type_stamp := 41, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := ref_init_the_num_ref_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_store_fun_code : ast.exp
  temp_simple_fun_code : ast.exp
  temp_ref_init_the_num_ref_code : ast.exp
  temp_if_fun_code : ast.exp
  temp_hello_code : ast.exp
  temp_calling_fun_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: monadic_helloProg$@temp____store_fun_code____ : exp -/
def temp_store_fun_code : ast.exp := temporaryCode.temp_store_fun_code
/- HOL4: monadic_helloProg$@temp____simple_fun_code____ : exp -/
def temp_simple_fun_code : ast.exp := temporaryCode.temp_simple_fun_code
/- HOL4: monadic_helloProg$@temp____ref_init_the_num_ref_code____ : exp -/
def temp_ref_init_the_num_ref_code : ast.exp := temporaryCode.temp_ref_init_the_num_ref_code
/- HOL4: monadic_helloProg$@temp____if_fun_code____ : exp -/
def temp_if_fun_code : ast.exp := temporaryCode.temp_if_fun_code
/- HOL4: monadic_helloProg$@temp____hello_code____ : exp -/
def temp_hello_code : ast.exp := temporaryCode.temp_hello_code
/- HOL4: monadic_helloProg$@temp____calling_fun_code____ : exp -/
def temp_calling_fun_code : ast.exp := temporaryCode.temp_calling_fun_code

end monadic_helloProg

namespace Aux.M7PartC
open HOL mlstring ast «namespace» semanticPrimitives ml_prog ml_monadBase
open ml_monad_translatorBase ml_monad_translator cfHeapsBase set_sep monadic_helloProg
open ml_translator hiding Eq And
variable {φ α β : Type} {p : ffi_proj φ} {env : sem_env v} {n : mlstring} {e : exp}
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem monClosure {A : α → v → Prop} {B : H β state_refs} {f : α → β}
    (h : ∀ x w t, A x w → EvalM False (write n w env) t e (B (f x)) (STATE_REFS,p)) :
    ArrowP False (STATE_REFS,p) (PURE A) B f (Closure env n e) := by
  rintro x t s _ _ ⟨⟨w,rfl,rfl,hw⟩,hs⟩
  refine ⟨w,write n w env,e,rfl,rfl,by simp [do_opapp,write],?_⟩
  intro j
  obtain ⟨v,r,z,k,he,hb,hf⟩ := h x w _ hw _ (REFS_PRED_append j _ _ _ hs)
  exact ⟨z,v,r,k,he,hb,REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩

theorem monPure {A : α → v → Prop} {B : β → v → Prop} {f : α → β} {fv : v}
    {g : α → M state_refs β Unit}
    (hf : Arrow A B f fv) (hg : ∀ x t, g x t = (M_success (f x),t)) :
    ArrowP False (STATE_REFS,p) (PURE A) (MONAD B UNIT_TYPE) g fv := by
  rintro x t s _ _ ⟨⟨w,rfl,rfl,hw⟩,hs⟩
  obtain ⟨e,a,hop,run⟩ := (AppReturns_thm ..).mp (hf x) w hw
  have he : Eval e a (B (f x)) := by
    intro rs po
    obtain ⟨m,o,y,h1,h2⟩ := run rs po
    exact ⟨y,m,o,h1,h2⟩
  refine ⟨w,e,a,rfl,rfl,hop,?_⟩
  intro j
  obtain ⟨v,r,z,k,hr,hb,hf⟩ := EvalM_return False e t B (f x) a (STATE_REFS,p) UNIT_TYPE he _
    (REFS_PRED_append j _ _ _ hs)
  refine ⟨z,v,r,k,hr,?_,REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩
  simpa only [MONAD,hg,st_ex_return] using hb

theorem monLength (c : α → v → Prop) : Arrow (LIST_TYPE c) NUM List.length rec_fun_v := by
  intro l
  induction l with
  | nil =>
    apply recur
    intro u hu
    rw [LIST_TYPE] at hu
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact Eval_Val_NUM _ 0
  | cons y ys ih =>
    apply recur
    rintro _ ⟨z,w,rfl,_,hw⟩
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine bindEval (call ih rfl (variableEval hw rfl)) ?_
    intro n hn
    rw [List.length_cons,Nat.add_comm]
    exact Eval_NUM_ADD _ _ _ 1 _ (Eval_Val_NUM _ 1) (variableEval hn rfl)

theorem recLength (l : List α) (t : state_refs) :
    (rec_fun l : M state_refs Nat Unit) t = (M_success l.length,t) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [rec_fun,st_ex_bind,ih,st_ex_return,Nat.add_comm]

theorem getNum (ro : Prop) (st : state_refs)
    (hl : getName env.v (mlit "the_num_ref") = some the_num_ref) :
    EvalM ro env st (App Opderef [Var (Short (mlit "the_num_ref"))])
      (MONAD NUM UNIT_TYPE get_the_num_ref) (STATE_REFS,p) :=
  EvalM_read_heap ro env st p _ the_num_ref NUM UNIT_TYPE (fun s => TextIOProof.MONAD_IO s.stdio)
    state_refs.the_num_ref ((lookup _ _).trans hl)

theorem monFun {P : v → Prop} (h : P (Closure env n e)) : Eval env (Fun n e) P := by
  intro rs po
  refine ⟨_,[],po,?_,h⟩
  rw [List.append_nil]
  exact ⟨rfl,0,0,evaluate.evaluate.eq_8 _ _ _ _⟩

theorem setNum (ro : Prop) (st : state_refs) (x : Nat)
    (hl : nsLookup env.v (Short (mlit "the_num_ref")) = some the_num_ref)
    (he : Eval env e (NUM x)) :
    EvalM ro env st (App Opassign [Var (Short (mlit "the_num_ref")),e])
      (MONAD UNIT_TYPE UNIT_TYPE (set_the_num_ref x)) (STATE_REFS,p) := by
  have h := EvalM_write_heap ro st p _ the_num_ref NUM (fun _ => True) UNIT_TYPE
    (fun s => TextIOProof.MONAD_IO s.stdio) state_refs.the_num_ref (fun x s => {s with the_num_ref := x})
    x e env (by intros; rfl) (by intros; rfl) hl (fun _ => trivial) he
  have eq : ∀ H : hprop, STAR H (set_sep.cond True) = H := by
    intro H
    funext i
    apply propext
    constructor
    · rintro ⟨j,_,hs,hj,rfl,_⟩
      rwa [← (SPLIT_emp2 _ _).mp hs]
    · exact fun hi => ⟨i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hi,rfl,trivial⟩
  simp only [eq] at h
  exact h

open TextIOProof fsFFIProps cfApp

theorem outputM (fd : Nat) (nm : HOL.string) (fv : v)
    (spec : ∀ fs u x, STRING_TYPE x u → app p fv [u] (STDIO fs)
      (POSTv fun w => STAR (set_sep.cond (UNIT_TYPE () w)) (STDIO (add_stdo fd nm fs x))))
    {name : «namespace».id mlstring mlstring} {x : mlstring} {st : state_refs}
    (h : Eval env e (STRING_TYPE x) ∧ nsLookup env.v name = some fv) :
    EvalM False env st (App Opapp [Var name,e])
      (MONAD UNIT_TYPE UNIT_TYPE (fun s => (M_success (),{s with stdio := add_stdo fd nm s.stdio x})))
      (STATE_REFS,p) := by
  refine cfMonad.EvalM_from_app
    (fun x (s : state_refs) => (M_success (),{s with stdio := add_stdo fd nm s.stdio x}))
    p fv STATE_REFS UNIT_TYPE st env e x name fv STRING_TYPE UNIT_TYPE
    ⟨fun _ _ => ⟨_,_,rfl⟩,?_⟩ h
  rintro y u s r t hu eq
  cases eq
  let R := REF_REL NUM the_num_ref s.the_num_ref
  refine app_wgframe p _ _ _ _ (STAR R (set_sep.cond (hasFreeFD s.stdio))) _ _
    (spec s.stdio u y hu) ?_ ?_
  · rintro i ⟨j,k,hjk,hj,l,_,hl,hs,rfl,hf⟩
    have := (SPLIT_emp2 _ _).mp hl
    subst l
    refine ⟨k,j,?_,hs,j,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hj,rfl,hf⟩
    exact ⟨by rw [← hjk.1]; funext z; simp [UNION,or_comm],
      by have hd := hjk.2; unfold DISJOINT at *; rw [← hd]; funext z; simp [INTER,and_comm]⟩
  · rintro r i ⟨j,k,hjk,hj,l,_,hl,hr,rfl,hf⟩
    cases r <;> try exact False.elim hj.2
    obtain ⟨_,m,hm,⟨rfl,hu⟩,hs⟩ := hj
    have := (SPLIT_emp2 _ _).mp hl
    subst l
    have := (SPLIT_emp1 _ _).mp hm
    subst m
    refine ⟨i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,
      ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,hu⟩,k,j,?_,hr,j,EMPTY,
        (SPLIT_emp2 _ _).mpr rfl,hs,rfl,?_⟩,emp,rfl⟩
    · exact ⟨by rw [← hjk.1]; funext z; simp [UNION,or_comm],
        by have hd := hjk.2; unfold DISJOINT at *; rw [← hd]; funext z; simp [INTER,and_comm]⟩
    · change hasFreeFD (add_stdo fd nm s.stdio y)
      rw [hasFreeFD,add_stdo_MAP_FST_infds,add_stdo,up_stdo_maxFD]
      exact hf

end Aux.M7PartC

namespace monadic_helloProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude cfHeapsBase set_sep ml_monadBase ml_monad_translatorBase
open fsFFI (IO_fs IO_fs_size)
open TextIOProof (MONAD_IO print)
open basisProg (basisProg_env_9)
open _root_.Aux.M7PartC
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ φ : Type}
section SpecificationTheorems
set_option autoImplicit false
open ml_monad_translator
open cfApp (app)

/- HOL4: NUM ref_init_the_num_ref ref_init_the_num_ref_v -/
theorem ref_init_the_num_ref_v_thm : NUM ref_init_the_num_ref ref_init_the_num_ref_v := by
  rfl

/- HOL4: ArrowP F (STATE_REFS,p) (PURE b) (MONAD b UNIT_TYPE) simple_fun simple_fun_v -/
theorem simple_fun_v_thm (p : ffi_proj φ) (b : β → v → Prop) :
    ArrowP False (STATE_REFS, p) (PURE b) (MONAD b UNIT_TYPE) simple_fun simple_fun_v := by
  apply monClosure
  intro x w t hw
  exact EvalM_return _ _ _ b x _ _ _ (variableEval hw rfl)

/- HOL4: ArrowP F (STATE_REFS,p) (PURE (LIST_TYPE c)) (MONAD NUM UNIT_TYPE) rec_fun rec_fun_v -/
theorem rec_fun_v_thm (p : ffi_proj φ) (c : γ → v → Prop) :
    ArrowP False (STATE_REFS, p) (PURE (LIST_TYPE c)) (MONAD NUM UNIT_TYPE) rec_fun rec_fun_v := by
  exact monPure (monLength c) recLength

/- HOL4: ArrowP F (STATE_REFS,p) (PURE (LIST_TYPE c)) (MONAD NUM UNIT_TYPE) calling_fun calling_fun_v -/
theorem calling_fun_v_thm (p : ffi_proj φ) (c : γ → v → Prop) :
    ArrowP False (STATE_REFS, p) (PURE (LIST_TYPE c)) (MONAD NUM UNIT_TYPE) calling_fun calling_fun_v := by
  refine monPure (f := List.length) ?_ ?_
  · apply closure
    intro l w hw
    refine bindEval (call (monLength c l) rfl (variableEval hw rfl)) ?_
    intro n hn
    have idNum : Arrow NUM NUM id simple_fun_v := by
      apply closure
      intro x u hu
      exact variableEval hu rfl
    exact call (idNum _) rfl (variableEval hn rfl)
  · intro l t
    simp [calling_fun,st_ex_bind,recLength,simple_fun,st_ex_return]

/- HOL4: ArrowP F (STATE_REFS,p) (PURE NUM) (MONAD UNIT_TYPE UNIT_TYPE) store_fun store_fun_v -/
theorem store_fun_v_thm (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE NUM) (MONAD UNIT_TYPE UNIT_TYPE) store_fun store_fun_v := by
  apply monClosure
  intro x w t hw
  refine EvalM_bind _ _ _ _ _ NUM _ get_the_num_ref (fun y => set_the_num_ref (x+y))
    _ _ _ True (fun _ => True) ⟨?_,?_⟩ ⟨trivial,fun _ _ => trivial⟩
  · intro _
    exact getNum _ _ rfl
  · intro y u hu _
    exact setNum _ _ _ ((lookup _ _).trans rfl)
      (Eval_NUM_ADD _ _ _ x y (variableEval hw rfl) (variableEval hu rfl))

/- HOL4: ArrowP F (STATE_REFS,p) (PURE NUM) (ArrowM F (STATE_REFS,p) (PURE NUM) (MONAD BOOL UNIT_TYPE)) if_fun if_fun_v -/
theorem if_fun_v_thm (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE NUM)
      (ArrowM False (STATE_REFS, p) (PURE NUM) (MONAD BOOL UNIT_TYPE)) if_fun if_fun_v := by
  apply monClosure
  intro x w t hw
  apply Eval_IMP_PURE
  apply monFun
  apply monClosure
  intro z a st ha
  unfold if_fun
  rw [show (if x > z then st_ex_return True else st_ex_return False : M state_refs Prop Unit) =
      st_ex_return (x > z) by split <;> rename_i h <;> simp [h]]
  apply EvalM_return
  rw [show (x > z) = (if x > z then True else False) by simp]
  refine branch (Eval_NUM_GREATER _ _ _ x z (variableEval hw rfl) (variableEval ha rfl)) ?_ ?_
  · intro _; exact Eval_Val_BOOL_T _
  · intro _; exact Eval_Val_BOOL_F _

/- HOL4: ArrowP F (STATE_REFS,p) (PURE UNIT_TYPE) (MONAD UNIT_TYPE UNIT_TYPE) hello hello_v -/
theorem hello_v_thm (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE UNIT_TYPE) (MONAD UNIT_TYPE UNIT_TYPE) hello hello_v := by
  apply monClosure
  intro x w t hw
  exact outputM 1 (HOL.lit "stdout") _ (TextIOProof.print_spec p)
    ⟨Eval_Val_STRING _ _,(lookup _ _).trans rfl⟩

/- HOL4: UNIT_TYPE x1 xv1 ⇒
  app p hello_v [xv1] (STATE_REFS state)
    (POSTve (λrv. SEP_EXISTS refs' r. STATE_REFS refs' * &(hello x1 state = (M_success r,refs')) * &UNIT_TYPE r rv)
       (λev. SEP_EXISTS refs' e. STATE_REFS refs' * &(hello x1 state = (M_failure e,refs')) * &UNIT_TYPE e ev)) -/
theorem hello_app_thm (p : ffi_proj φ) (x1 : Unit) (xv1 : v) (state : state_refs) :
    UNIT_TYPE x1 xv1 →
    app p hello_v [xv1] (STATE_REFS state)
      (POSTve
        (fun rv => SEP_EXISTS fun refs' : state_refs => SEP_EXISTS fun r : Unit =>
          STAR (STAR (STATE_REFS refs') (set_sep.cond (hello x1 state = (M_success r, refs'))))
            (set_sep.cond (UNIT_TYPE r rv)))
        (fun ev => SEP_EXISTS fun refs' : state_refs => SEP_EXISTS fun e : Unit =>
          STAR (STAR (STATE_REFS refs') (set_sep.cond (hello x1 state = (M_failure e, refs'))))
            (set_sep.cond (UNIT_TYPE e ev)))) := by
  intro h
  exact cfMonad.ArrowP_MONAD_to_app _ _ _ hello hello_v STATE_REFS x1 xv1 False state p h (hello_v_thm p)

/- HOL4: ∀x exp env.
  nsLookup env.v (Short «the_num_ref») = SOME the_num_ref ⇒
  CONTAINER T ⇒
  Eval env exp (NUM x) ⇒
  EvalM ro env st (App Opassign [Var (Short «the_num_ref»); exp]) (MONAD UNIT_TYPE UNIT_TYPE (set_the_num_ref x))
    (STATE_REFS,p) -/
theorem set_the_num_ref_thm (ro : Prop) (st : state_refs) (p : ffi_proj φ) :
    ∀ (x : Nat) (exp : ast.exp) (env : sem_env v),
      nsLookup env.v (Short (mlit "the_num_ref")) = some the_num_ref →
      CONTAINER True →
      Eval env exp (NUM x) →
      EvalM ro env st (ast.App ast.Opassign [ast.Var (Short (mlit "the_num_ref")), exp])
        (MONAD UNIT_TYPE UNIT_TYPE (set_the_num_ref x)) (STATE_REFS, p) := by
  exact fun x _ _ hl _ he => setNum ro st x hl he

/- HOL4: nsLookup env.v (Short «the_num_ref») = SOME the_num_ref ⇒
EvalM ro env st (App Opderef [Var (Short «the_num_ref»)]) (MONAD NUM UNIT_TYPE get_the_num_ref) (STATE_REFS,p) -/
theorem get_the_num_ref_thm (ro : Prop) (env : sem_env v) (st : state_refs) (p : ffi_proj φ) :
    nsLookup env.v (Short (mlit "the_num_ref")) = some the_num_ref →
    EvalM ro env st (ast.App ast.Opderef [ast.Var (Short (mlit "the_num_ref"))])
      (MONAD NUM UNIT_TYPE get_the_num_ref) (STATE_REFS, p) := by
  exact EvalM_read_heap ro env st p _ the_num_ref NUM UNIT_TYPE (fun s => MONAD_IO s.stdio)
    state_refs.the_num_ref

/- HOL4: Eval env exp (STRING_TYPE x) ∧ nsLookup env.v (Short «print») = SOME TextIO_print_v ⇒
EvalM F env st (App Opapp [Var (Short «print»); exp]) (MONAD UNIT_TYPE UNIT_TYPE (stdio (print x))) (STATE_REFS,p) -/
theorem EvalM_print_stdio (p : ffi_proj φ) (env : sem_env v) (exp : ast.exp) (x : mlstring)
    (st : state_refs) :
    Eval env exp (STRING_TYPE x) ∧
      nsLookup env.v (Short (mlit "print")) = some TextIOProg.TextIO_print_v →
    EvalM False env st (ast.App ast.Opapp [ast.Var (Short (mlit "print")), exp])
      (MONAD UNIT_TYPE UNIT_TYPE (stdio (print x))) (STATE_REFS, p) := by
  exact outputM 1 (HOL.lit "stdout") _ (TextIOProof.print_spec p)

/- HOL4: Eval env exp (STRING_TYPE x) ∧ nsLookup env.v (Long «TextIO» (Short «print_err»)) = SOME TextIO_print_err_v ⇒
EvalM F env st (App Opapp [Var (Long «TextIO» (Short «print_err»)); exp])
  (MONAD UNIT_TYPE UNIT_TYPE (stdio (print_err x))) (STATE_REFS,p) -/
theorem EvalM_print_err_stdio (p : ffi_proj φ) (env : sem_env v) (exp : ast.exp) (x : mlstring)
    (st : state_refs) :
    Eval env exp (STRING_TYPE x) ∧
      nsLookup env.v (Long (mlit "TextIO") (Short (mlit "print_err"))) = some TextIOProg.TextIO_print_err_v →
    EvalM False env st (ast.App ast.Opapp [ast.Var (Long (mlit "TextIO") (Short (mlit "print_err"))), exp])
      (MONAD UNIT_TYPE UNIT_TYPE (stdio (TextIOProof.print_err x))) (STATE_REFS, p) := by
  exact outputM 2 (HOL.lit "stderr") _ (TextIOProof.print_err_spec p)

end SpecificationTheorems

end monadic_helloProg

