-- Translation of CakeML `translator/monadic/examples/fibProgScript.sml` (milestone 7).
import CakeML.Basis.BasisProg
import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Aux.M7PartE.Monadic
import CakeML.Aux.M7PartE.IntCerts

noncomputable section
open Classical
namespace fibProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude
open cfHeapsBase set_sep ml_monadBase
open ml_monad_translatorBase
open fsFFI (IO_fs IO_fs_size)
open TextIOProof (MONAD_IO print print_err)
open CommandLineProof (COMMANDLINE arguments name)
open TextIOProg (raw_stdin_po)
open basisProg (basisProg_env_9)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ φ : Type}

/- HOL4: Datatype:
  state_references = <| commandline : mlstring list
                      ; stdio : IO_fs |> -/
structure state_references where
  commandline : List mlstring
  stdio : IO_fs
instance : Nonempty state_references := ⟨⟨Classical.ofNonempty, Classical.ofNonempty⟩⟩
/- HOL4: ∀f l I. state_references l I with commandline updated_by f = state_references (f l) I -/
def state_references.commandline_fupd (f : List mlstring → List mlstring) (x : state_references) : state_references := { x with commandline := f x.commandline }
/- HOL4: ∀f l I. state_references l I with stdio updated_by f = state_references l (f I) -/
def state_references.stdio_fupd (f : IO_fs → IO_fs) (x : state_references) : state_references := { x with stdio := f x.stdio }
/- HOL4: ∀a0 a1 f. state_references_CASE (state_references a0 a1) f = f a0 a1 -/
def state_references_CASE {ρ : Type} : state_references → ((List mlstring) → (IO_fs) → ρ) → ρ
  | .mk a0 a1, f => f a0 a1
/- HOL4: ∀a0 a1. state_references_size (state_references a0 a1) = 1 + list_size mlstring_size a0 + IO_fs_size a1 -/
def state_references_size  : state_references → Nat
  | .mk a0 a1 => (1 + (HOL.list_size mlstring_size a0)) + (IO_fs_size a1)
def Aux.state_references_from : ((List mlstring) × (IO_fs)) → state_references
  | (x0, x1) => .mk x0 x1
def Aux.state_references_to : state_references → ((List mlstring) × (IO_fs))
  | .mk x0 x1 => (x0, x1)
/- HOL4: (∀a. state_references_ABS (state_references_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ state_references_REP (state_references_ABS r) = r -/
def Aux.state_references_bij : HOL.Aux.DatatypeBijection (((List mlstring) × (IO_fs))) state_references :=
  Classical.choice ⟨⟨Aux.state_references_from, Aux.state_references_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: (∀a. state_references_ABS (state_references_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ state_references_REP (state_references_ABS r) = r -/
def state_references_ABS : ((List mlstring) × (IO_fs)) → state_references := Aux.state_references_bij.abs
/- HOL4: (∀a. state_references_ABS (state_references_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ state_references_REP (state_references_ABS r) = r -/
def state_references_REP : state_references → ((List mlstring) × (IO_fs)) := Aux.state_references_bij.rep
/- HOL4: state_references_CONS = state_references_ABS -/
def state_references_CONS : ((List mlstring) × (IO_fs)) → state_references := state_references_ABS
/- HOL4: Datatype:
  state_exn = Fail -/
inductive state_exn where
  | Fail
  deriving DecidableEq
instance : Nonempty state_exn := ⟨.Fail⟩
export state_exn (Fail)
/- HOL4: state_exn2num Fail = 0 -/
def state_exn2num (_ : state_exn) : Nat := 0
/- HOL4: num2state_exn 0 = Fail -/
def num2state_exn (_ : Nat) : state_exn := .Fail
/- HOL4: ∀x v0. (case x of Fail => v0) = (λm. v0) (state_exn2num x) -/
def state_exn_CASE {ρ : Type} (x : state_exn) (v0 : ρ) : ρ :=
  match x with
  | .Fail => v0
/- HOL4: ∀x. state_exn_size x = 0 -/
def state_exn_size (_ : state_exn) : Nat := 0

/- HOL4: the overload commandline = liftM state_references_commandline commandline_fupd -/
abbrev commandline (f : M (List mlstring) α β) : M state_references α β :=
  liftM state_references.commandline state_references.commandline_fupd f
/- HOL4: the overload stdio = liftM state_references_stdio stdio_fupd -/
abbrev stdio (f : M IO_fs α β) : M state_references α β :=
  liftM state_references.stdio state_references.stdio_fupd f

/- HOL4: get_commandline = (λstate. (M_success state.commandline,state)) -/
def get_commandline : M state_references (List mlstring) γ := fun s => (M_success s.commandline, s)
/- HOL4: ∀x. set_commandline x = (λstate. (M_success (),state with commandline := x)) -/
def set_commandline (x : List mlstring) : M state_references Unit γ :=
  fun s => (M_success (), { s with commandline := x })
/- HOL4: get_stdio = (λstate. (M_success state.stdio,state)) -/
def get_stdio : M state_references IO_fs γ := fun s => (M_success s.stdio, s)
/- HOL4: ∀x. set_stdio x = (λstate. (M_success (),state with stdio := x)) -/
def set_stdio (x : IO_fs) : M state_references Unit γ := fun s => (M_success (), { s with stdio := x })
/- HOL4: raise_Fail = (λstate. (M_failure Fail,state)) -/
def raise_Fail : M state_references α state_exn := fun s => (M_failure Fail, s)
/- HOL4: ∀x f.
    handle_Fail x f =
    (λstate. case x state of (M_success y,state) => (M_success y,state) | (M_failure Fail,state) => f state) -/
def handle_Fail (x f : M state_references α state_exn) : M state_references α state_exn := fun s =>
  match x s with
  | (.M_success y, s') => (M_success y, s')
  | (.M_failure .Fail, s') => f s'
/- HOL4: STATE_REFERENCES = (λstate. MONAD_IO state.stdio * COMMANDLINE state.commandline) -/
def STATE_REFERENCES (s : state_references) : hprop := STAR (MONAD_IO s.stdio) (COMMANDLINE s.commandline)

/- HOL4: ∀l. hd l = case l of [] => raise_Fail | x::l' => st_ex_return x -/
def hd : List α → M state_references α state_exn
  | [] => raise_Fail
  | x :: _ => st_ex_return x
/- HOL4: ∀s. str_to_num s =
      case fromString s of NONE => raise_Fail | SOME i => if i < 0 then raise_Fail else st_ex_return (Num i) -/
def str_to_num (s : mlstring) : M state_references Nat state_exn :=
  match mlint.fromString s with
  | none => raise_Fail
  | some i => if i < 0 then raise_Fail else st_ex_return (Num i)
/- HOL4: ∀n j i. fiba i j n = if n = 0 then i else fiba j (i + j) (n − 1) -/
def fiba (i j n : Nat) : Nat := if _h : n = 0 then i else fiba j (i + j) (n - 1)
termination_by n
decreasing_by omega
/- HOL4: ∀n. num_to_str n = toString (&n) -/
def num_to_str (n : Nat) : mlstring := mlint.toString (n : Int)
/- HOL4: fibm () =
  (st_ex_bind (commandline (arguments ()))
     (λargs.
        st_ex_bind (hd args)
          (λa.
             st_ex_bind (str_to_num a)
               (λn. st_ex_ignore_bind (stdio (print (num_to_str (fiba 0 1 n)))) (stdio (print «\n»))))) otherwise
   st_ex_bind (commandline (name ())) (λname. stdio (print_err («usage: » ^ name ^ « <n>\n»)))) -/
def fibm (_ : Unit) : M state_references Unit state_exn :=
  otherwise
    (st_ex_bind (commandline (arguments ())) fun args =>
      st_ex_bind (hd args) fun a =>
        st_ex_bind (str_to_num a) fun n =>
          st_ex_ignore_bind (stdio (print (num_to_str (fiba 0 1 n)))) (stdio (print (mlit "\n"))))
    (st_ex_bind (commandline (name ())) fun nm =>
      stdio (print_err (strcat (strcat (mlit "usage: ") nm) (mlit " <n>\n"))))
/- HOL4: ∀st1 v2. str_to_num_side st1 v2 ⇔ ∀v1. fromString v2 = SOME v1 ∧ ¬(v1 < 0) ⇒ 0 ≤ v1 -/
def str_to_num_side (_st1 : state_references) (v2 : mlstring) : Prop :=
  ∀ v1, mlint.fromString v2 = some v1 ∧ ¬ (v1 < 0) → 0 ≤ v1

/- HOL4: STATE_EXN_v Fail = Conv (SOME (ExnStamp 11)) [] -/
def STATE_EXN_v : state_exn → v
  | .Fail => Conv (some (ExnStamp 11)) []
/- HOL4: ∀v. STATE_EXN_TYPE Fail v ⇔ v = Conv (SOME (ExnStamp 11)) [] -/
def STATE_EXN_TYPE : state_exn → v → Prop
  | .Fail, v => v = (Conv (some (ExnStamp 11)) [])
/- HOL4: fibProg_env = write_cons «Fail_1» (LENGTH [],ExnStamp 11) basisProg_env_9 -/
def fibProg_env : sem_env v :=
  write_cons (mlit "Fail_1") ((LENGTH ([] : List ast_t)), ExnStamp 11) basisProg_env_9
/- HOL4: hd_1_v =
  Closure (merge_env fibProg_env init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Raise (Con (SOME (Short «Fail_1»)) []));
        (Pcon (SOME (Short «::»)) (MAP Pvar [«v2»; «v1»]),Var (Short «v2»))]) -/
def hd_1_v : v :=
  Closure (merge_env fibProg_env init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []), ast.Raise (ast.Con (some (Short (mlit "Fail_1"))) [])), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v2"), (mlit "v1")]), ast.Var (Short (mlit "v2")))])
/- HOL4: fibProg_env_0 = write «hd_1» hd_1_v fibProg_env -/
def fibProg_env_0 : sem_env v :=
  write (mlit "hd_1") hd_1_v fibProg_env
/- HOL4: str_to_num_v =
  Closure (merge_env fibProg_env_0 init_env) «v2»
    (Mat (App Opapp [Var (Long «Int» (Short «fromString»)); Var (Short «v2»)])
       [(Pcon (SOME (Short «None»)) (MAP Pvar []),Raise (Con (SOME (Short «Fail_1»)) []));
        (Pcon (SOME (Short «Some»)) (MAP Pvar [«v1»]),
         If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Raise (Con (SOME (Short «Fail_1»)) []))
           (Var (Short «v1»)))]) -/
def str_to_num_v : v :=
  Closure (merge_env fibProg_env_0 init_env) (mlit "v2") (ast.Mat (ast.App ast.Opapp [ast.Var (Long (mlit "Int") (Short (mlit "fromString"))), ast.Var (Short (mlit "v2"))]) [(ast.Pcon (some (Short (mlit "None"))) (MAP ast.Pvar []), ast.Raise (ast.Con (some (Short (mlit "Fail_1"))) [])), (ast.Pcon (some (Short (mlit "Some"))) (MAP ast.Pvar [(mlit "v1")]), ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]) (ast.Raise (ast.Con (some (Short (mlit "Fail_1"))) [])) (ast.Var (Short (mlit "v1"))))])
/- HOL4: fibProg_env_1 = write «str_to_num» str_to_num_v fibProg_env_0 -/
def fibProg_env_1 : sem_env v :=
  write (mlit "str_to_num") str_to_num_v fibProg_env_0
/- HOL4: num_to_str_v =
  Closure (merge_env fibProg_env_1 init_env) «v1» (App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]) -/
def num_to_str_v : v :=
  Closure (merge_env fibProg_env_1 init_env) (mlit "v1") (ast.App ast.Opapp [ast.Var (Long (mlit "Int") (Short (mlit "toString"))), ast.Var (Short (mlit "v1"))])
/- HOL4: fibProg_env_2 = write «num_to_str» num_to_str_v fibProg_env_1 -/
def fibProg_env_2 : sem_env v :=
  write (mlit "num_to_str") num_to_str_v fibProg_env_1
/- HOL4: fiba_v =
  Recclosure (merge_env fibProg_env_2 init_env)
    [(«fiba»,«v1»,
      Fun «v2»
        (Fun «v3»
           (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Var (Short «v1»))
              (App Opapp
                 [App Opapp
                    [App Opapp [Var (Short «fiba»); Var (Short «v2»)];
                     App (Arith Add IntT) [Var (Short «v1»); Var (Short «v2»)]];
                  App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))] «fiba» -/
def fiba_v : v :=
  Recclosure (merge_env fibProg_env_2 init_env) [((mlit "fiba"), (mlit "v1"), ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v1"))) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "fiba")), ast.Var (Short (mlit "v2"))], ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]], ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]]))))] (mlit "fiba")
/- HOL4: fibProg_env_3 = write «fiba» fiba_v fibProg_env_2 -/
def fibProg_env_3 : sem_env v :=
  write (mlit "fiba") fiba_v fibProg_env_2
/- HOL4: fibm_v =
  Closure (merge_env fibProg_env_3 init_env) «v6»
    (Handle
       (Let (SOME «v4») (App Opapp [Var (Long «CommandLine» (Short «arguments»)); Con NONE []])
          (Let (SOME «v3») (App Opapp [Var (Short «hd_1»); Var (Short «v4»)])
             (Let (SOME «v2») (App Opapp [Var (Short «str_to_num»); Var (Short «v3»)])
                (Let (SOME «v1»)
                   (App Opapp
                      [Var (Short «print»);
                       App Opapp
                         [Var (Short «num_to_str»);
                          App Opapp
                            [App Opapp [App Opapp [Var (Short «fiba»); Lit (IntLit 0)]; Lit (IntLit 1)];
                             Var (Short «v2»)]]]) (App Opapp [Var (Short «print»); Lit (StrLit «\n»)])))))
       [(Pvar «v»,
         Let (SOME «v5») (App Opapp [Var (Long «CommandLine» (Short «name»)); Con NONE []])
           (App Opapp
              [Var (Long «TextIO» (Short «print_err»));
               App Opapp
                 [App Opapp
                    [Var (Long «String» (Short «strcat»));
                     App Opapp
                       [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «usage: »)]; Var (Short «v5»)]];
                  Lit (StrLit « <n>\n»)]]))]) -/
def fibm_v : v :=
  Closure (merge_env fibProg_env_3 init_env) (mlit "v6") (ast.Handle (ast.Let (some (mlit "v4")) (ast.App ast.Opapp [ast.Var (Long (mlit "CommandLine") (Short (mlit "arguments"))), ast.Con none []]) (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "hd_1")), ast.Var (Short (mlit "v4"))]) (ast.Let (some (mlit "v2")) (ast.App ast.Opapp [ast.Var (Short (mlit "str_to_num")), ast.Var (Short (mlit "v3"))]) (ast.Let (some (mlit "v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "print")), ast.App ast.Opapp [ast.Var (Short (mlit "num_to_str")), ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "fiba")), ast.Lit (ast.IntLit 0)], ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v2"))]]]) (ast.App ast.Opapp [ast.Var (Short (mlit "print")), ast.Lit (ast.StrLit (mlit "\n"))]))))) [(ast.Pvar (mlit "v"), ast.Let (some (mlit "v5")) (ast.App ast.Opapp [ast.Var (Long (mlit "CommandLine") (Short (mlit "name"))), ast.Con none []]) (ast.App ast.Opapp [ast.Var (Long (mlit "TextIO") (Short (mlit "print_err"))), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "strcat"))), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "strcat"))), ast.Lit (ast.StrLit (mlit "usage: "))], ast.Var (Short (mlit "v5"))]], ast.Lit (ast.StrLit (mlit " <n>\n"))]]))])
/- HOL4: fibProg_env_4 = write «fibm» fibm_v fibProg_env_3 -/
def fibProg_env_4 : sem_env v :=
  write (mlit "fibm") fibm_v fibProg_env_3
/- HOL4: ∀ffi po.
    fibProg_st (ffi,po) =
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
      ffi := ffi; next_type_stamp := 41; next_exn_stamp := 12; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def fibProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 41, next_exn_stamp := 12, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_str_to_num_code : ast.exp
  temp_num_to_str_code : ast.exp
  temp_hd_1_code : ast.exp
  temp_fibm_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: fibProg$@temp____str_to_num_code____ : exp -/
def temp_str_to_num_code : ast.exp := temporaryCode.temp_str_to_num_code
/- HOL4: fibProg$@temp____num_to_str_code____ : exp -/
def temp_num_to_str_code : ast.exp := temporaryCode.temp_num_to_str_code
/- HOL4: fibProg$@temp____hd_1_code____ : exp -/
def temp_hd_1_code : ast.exp := temporaryCode.temp_hd_1_code
/- HOL4: fibProg$@temp____fibm_code____ : exp -/
def temp_fibm_code : ast.exp := temporaryCode.temp_fibm_code

theorem _root_.Aux.M7PartE.fib_raise (n : «namespace».id modN conN) (ro : Prop) (env : sem_env v)
    (st : state_references) (a : α → v → Prop) (H : (state_references → hprop) × ffi_proj φ)
    (h : lookup_cons n env = some (0, ExnStamp 11)) :
    ml_monad_translator.EvalM ro env st (ast.Raise (ast.Con (some n) []))
      (ml_monad_translator.MONAD a STATE_EXN_TYPE raise_Fail) H := by
  refine ml_monad_translator.EvalM_raise ro env st n 11 STATE_EXN_TYPE [] 0 Fail [] raise_Fail a H ?_
    rfl rfl rfl h ?_
  · intro vs hl _
    cases vs with
    | nil => rfl
    | cons => simp [LENGTH] at hl
  · simp [ml_monad_translator.LIST_CONJ, ZIP, MAP]

theorem _root_.Aux.M7PartE.fib_print (p : ffi_proj φ) (env : sem_env v) (exp : ast.exp) (x : mlstring)
    (st : state_references) (h : Eval env exp (STRING_TYPE x) ∧
      nsLookup env.v (Short (mlit "print")) = some TextIOProg.TextIO_print_v) :
    ml_monad_translator.EvalM False env st (ast.App ast.Opapp [ast.Var (Short (mlit "print")), exp])
      (ml_monad_translator.MONAD UNIT_TYPE STATE_EXN_TYPE (stdio (print x))) (STATE_REFERENCES, p) :=
  Aux.M7PartE.liftE (K := fun s => COMMANDLINE s.commandline) (fun _ => rfl) (fun _ _ => rfl)
    (TextIOProof.EvalM_print p env exp x st.stdio STATE_EXN_TYPE h)

theorem _root_.Aux.M7PartE.fib_print_err (p : ffi_proj φ) (env : sem_env v) (exp : ast.exp) (x : mlstring)
    (st : state_references) (h : Eval env exp (STRING_TYPE x) ∧
      nsLookup env.v (Long (mlit "TextIO") (Short (mlit "print_err"))) = some TextIOProg.TextIO_print_err_v) :
    ml_monad_translator.EvalM False env st
      (ast.App ast.Opapp [ast.Var (Long (mlit "TextIO") (Short (mlit "print_err"))), exp])
      (ml_monad_translator.MONAD UNIT_TYPE STATE_EXN_TYPE (stdio (print_err x))) (STATE_REFERENCES, p) :=
  Aux.M7PartE.liftE (K := fun s => COMMANDLINE s.commandline) (fun _ => rfl) (fun _ _ => rfl)
    (TextIOProof.EvalM_print_err p env exp x st.stdio STATE_EXN_TYPE h)

theorem _root_.Aux.M7PartE.fib_refs (s : state_references) :
    STATE_REFERENCES s = STAR (COMMANDLINE s.commandline) (MONAD_IO s.stdio) := Aux.M6PartA.comm _ _

theorem _root_.Aux.M7PartE.fib_refs_upd (s : state_references) (n : List mlstring) :
    STATE_REFERENCES (state_references.commandline_fupd (fun _ => n) s) =
      STAR (COMMANDLINE n) (MONAD_IO s.stdio) := Aux.M6PartA.comm _ _

theorem _root_.Aux.M7PartE.fib_name (p : ffi_proj φ) (env : sem_env v) (exp : ast.exp) (u : Unit)
    (st : state_references) (h : Eval env exp (UNIT_TYPE u) ∧
      nsLookup env.v (Long (mlit "CommandLine") (Short (mlit "name"))) = some CommandLineProg.CommandLine_name_v) :
    ml_monad_translator.EvalM False env st
      (ast.App ast.Opapp [ast.Var (Long (mlit "CommandLine") (Short (mlit "name"))), exp])
      (ml_monad_translator.MONAD STRING_TYPE STATE_EXN_TYPE (commandline (name u))) (STATE_REFERENCES, p) := by
  have g := CommandLineProof.EvalM_name env exp u st.commandline STATE_EXN_TYPE p h
  exact Aux.M7PartE.liftE (read := state_references.commandline) (wr := state_references.commandline_fupd)
    (H1 := COMMANDLINE) (K := fun s => MONAD_IO s.stdio) (H := STATE_REFERENCES)
    Aux.M7PartE.fib_refs Aux.M7PartE.fib_refs_upd g

theorem _root_.Aux.M7PartE.fib_arguments (p : ffi_proj φ) (env : sem_env v) (exp : ast.exp) (u : Unit)
    (st : state_references) (h : Eval env exp (UNIT_TYPE u) ∧
      nsLookup env.v (Long (mlit "CommandLine") (Short (mlit "arguments"))) =
        some CommandLineProg.CommandLine_arguments_v) :
    ml_monad_translator.EvalM False env st
      (ast.App ast.Opapp [ast.Var (Long (mlit "CommandLine") (Short (mlit "arguments"))), exp])
      (ml_monad_translator.MONAD (LIST_TYPE STRING_TYPE) STATE_EXN_TYPE (commandline (arguments u)))
      (STATE_REFERENCES, p) := by
  have g := CommandLineProof.EvalM_arguments env exp u st.commandline STATE_EXN_TYPE p h
  exact Aux.M7PartE.liftE (read := state_references.commandline) (wr := state_references.commandline_fupd)
    (H1 := COMMANDLINE) (K := fun s => MONAD_IO s.stdio) (H := STATE_REFERENCES)
    Aux.M7PartE.fib_refs Aux.M7PartE.fib_refs_upd g

theorem _root_.Aux.M7PartE.fib_str_to_num (p : ffi_proj φ) :
    ml_monad_translator.ArrowP False (STATE_REFERENCES, p) (ml_monad_translator.PURE STRING_TYPE)
      (ml_monad_translator.MONAD NUM STATE_EXN_TYPE) str_to_num str_to_num_v := by
  refine Aux.M7PartE.clM fun st w s h => ?_
  refine Aux.M7PartE.matM (P := OPTION_TYPE INT (mlint.fromString s))
    (by cert_syn [Aux.M7PartE.fromstring_cert]) ?_
  rw [str_to_num]
  cases mlint.fromString s with
  | none =>
    rintro _ rfl
    exact ⟨_, _, rfl, Aux.M7PartE.fib_raise _ _ _ _ NUM _ ((Aux.M7PartE.getName_eq _ _).symm.trans rfl)⟩
  | some i =>
    rintro _ ⟨w1, rfl, hw⟩
    refine ⟨_, _, rfl, ?_⟩
    change ml_monad_translator.EvalM _ _ _ _ (ml_monad_translator.MONAD NUM STATE_EXN_TYPE
      (if i < 0 then raise_Fail else st_ex_return (Num i))) _
    rw [show (if i < 0 then raise_Fail else st_ex_return (Num i) : M state_references Nat state_exn) =
      @ite _ (i < 0) (propDecidable _) raise_Fail (st_ex_return (Num i)) by congr]
    refine ml_monad_translator.EvalM_If _ _ st True (i < 0) (¬ i < 0) (i < 0) _ _ _
      (ml_monad_translator.MONAD NUM STATE_EXN_TYPE) raise_Fail (st_ex_return (Num i)) _
      ⟨fun _ => ?_, fun _ => ?_, fun e => ?_⟩ ⟨trivial, fun h => h, fun h => h⟩
    · exact Aux.M7PartE.intLt (Aux.M7PartE.varE rfl hw) (Aux.M7PartE.intE 0)
    · exact Aux.M7PartE.fib_raise _ _ _ _ NUM _ ((Aux.M7PartE.getName_eq _ _).symm.trans rfl)
    · refine ml_monad_translator.EvalM_return _ _ st NUM (Num i) _ _ STATE_EXN_TYPE ?_
      refine Eval_Num _ _ i ?_ (show 0 ≤ i by omega)
      exact Aux.M7PartE.varE rfl hw

/- HOL4: ArrowP F (STATE_REFERENCES,p) (EqSt (PURE (Eq STRING_TYPE v2)) st1) (MONAD NUM STATE_EXN_TYPE) str_to_num str_to_num_v -/
theorem str_to_num_v_thm (p : ffi_proj φ) (v2 : mlstring) (st1 : state_references) :
    ml_monad_translator.ArrowP False (STATE_REFERENCES, p)
      (ml_monad_translator.EqSt (ml_monad_translator.PURE (ml_translator.Eq STRING_TYPE v2)) st1)
      (ml_monad_translator.MONAD NUM STATE_EXN_TYPE) str_to_num str_to_num_v := by
  rintro x t s t' r ⟨⟨rfl, w, rfl, rfl, rfl, hw⟩, hs⟩
  exact Aux.M7PartE.fib_str_to_num p _ _ _ _ _ ⟨⟨w, rfl, rfl, hw⟩, hs⟩

/- HOL4: (NUM ⟶ STRING_TYPE) num_to_str num_to_str_v -/
theorem num_to_str_v_thm : Arrow NUM STRING_TYPE num_to_str num_to_str_v := by
  unfold num_to_str_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro u n hu
  unfold num_to_str
  apply Eval_Arrow INT STRING_TYPE mlint.toString
  · apply Eval_Var_Long _ _ Aux.M6PartB.integerArrow
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rw [Eval_Var_SIMP,if_pos rfl]
  exact hu

/- HOL4: ArrowP F (STATE_REFERENCES,p) (PURE (LIST_TYPE a)) (MONAD a STATE_EXN_TYPE) hd hd_1_v -/
theorem hd_1_v_thm (p : ffi_proj φ) (a : α → v → Prop) :
    ml_monad_translator.ArrowP False (STATE_REFERENCES, p) (ml_monad_translator.PURE (LIST_TYPE a))
      (ml_monad_translator.MONAD a STATE_EXN_TYPE) hd hd_1_v := by
  let E := merge_env fibProg_env init_env
  let nilBranch := ast.Raise (ast.Con (some (Short (mlit "Fail_1"))) [])
  let consBranch := ast.Var (Short (mlit "v2"))
  let ps : List («namespace».id modN conN × List mlstring × ast.exp × stamp) := [(Short (mlit "[]"), [], nilBranch, TypeStamp (mlit "[]") 1 0),
    (Short (mlit "::"), [mlit "v2",mlit "v1"], consBranch, TypeStamp (mlit "::") 1 1)]
  have run : ∀ xs w st, LIST_TYPE a xs w →
      ml_monad_translator.EvalM False (write (mlit "v3") w E) st
        (ast.Mat (ast.Var (Short (mlit "v3"))) (Mat_cases (.inr ps)))
        (ml_monad_translator.MONAD a STATE_EXN_TYPE (hd xs)) (STATE_REFERENCES,p) := by
    intro xs w st hw
    apply ml_monad_translator.IMP_EvalM_Mat_cases (γ := Unit) (δ := Unit)
      _ _ _ (fun (_ : Unit) y => y = w) () _ _ _ (.inr ps)
    refine ⟨?_,?_,?_,?_⟩
    · rw [Eval_Var_SIMP,if_pos rfl]
    · simp +decide [ps,MAP,ALL_DISTINCT,MEM,mlit]
    · have h0 : nsLookup E.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0) := by
        change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      have h1 : nsLookup E.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1) := by
        change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      simp only [mlit] at h0 h1
      simp +decide [ps,good_cons_env,EVERY,ALL_DISTINCT,MEM,pats_bindings,pat_bindings,lookup_cons,
        write,mlit,h0,h1,same_type,HD]
    rintro _ rfl
    cases xs with
    | nil =>
      rw [LIST_TYPE] at hw
      subst hw
      refine ⟨Short (mlit "[]"),[],TypeStamp (mlit "[]") 1 0,[],nilBranch,rfl,by simp [ps,MEM],rfl,?_⟩
      rw [hd]
      apply ml_monad_translator.EvalM_raise _ _ _ _ 11 STATE_EXN_TYPE [] 0 Fail
      · intro vs len _
        cases vs <;> simp [LENGTH,STATE_EXN_TYPE] at len ⊢
      · rfl
      · rfl
      · rfl
      · simp only [ml_translator.write_list,ZIP,lookup_cons,write]; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · simp [MAP,ml_monad_translator.LIST_CONJ,ZIP]
    | cons x xs =>
      rw [LIST_TYPE] at hw
      obtain ⟨i,j,rfl,hi,hj⟩ := hw
      refine ⟨Short (mlit "::"),[i,j],TypeStamp (mlit "::") 1 1,[mlit "v2",mlit "v1"],
        consBranch,rfl,by simp [ps,MEM],rfl,?_⟩
      rw [hd]
      apply ml_monad_translator.EvalM_return
      apply Eval_Var_Short _ _ hi
      simp only [ml_translator.write_list, ZIP]
      change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rintro xs t s t' r ⟨⟨w,rfl,rfl,hw⟩,hs⟩
  refine ⟨w,write (mlit "v3") w E,ast.Mat (ast.Var (Short (mlit "v3"))) (Mat_cases (.inr ps)),
    rfl,rfl,?_,?_⟩
  · simp [hd_1_v,E,do_opapp,write,ps,Mat_cases,MAP,nilBranch,consBranch]
  intro j
  obtain ⟨u,res,z,k,he,hb,hf⟩ := run xs w _ hw _ (REFS_PRED_append j _ _ _ hs)
  exact ⟨z,u,res,k,he,hb,REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩

theorem _root_.Aux.M7PartE.fib_fiba : Arrow NUM (Arrow NUM (Arrow NUM NUM)) fiba fiba_v := by
  unfold fiba_v
  intro i
  refine Aux.M7PartE.recE rfl rfl fun u1 h1 => Aux.M7PartE.funA fun j u2 h2 =>
    Aux.M7PartE.funA fun n u3 h3 => ?_
  induction n using Nat.strongRecOn generalizing i u1 j u2 u3 with
  | ind n ih =>
    refine Aux.M7PartE.ifE (p := n = 0)
      (Aux.M7PartE.numEq (Aux.M7PartE.varE rfl h3) (Aux.M7PartE.litNum 0 (by decide)))
      (fun e => ?_) (fun e => ?_)
    · apply Aux.M7PartE.congrE (Aux.M7PartE.varE rfl h1)
      rw [fiba, dif_pos e]
    · have h1n : 1 ≤ n := by omega
      apply Aux.M7PartE.congrE
      · cert_syn [Aux.M7PartE.recE rfl rfl fun _ h1 => Aux.M7PartE.funE fun _ h2 =>
          Aux.M7PartE.funE fun _ h3 => ih (n - 1) (by omega) _ _ h1 _ _ h2 _ h3]
      · rw [fiba.eq_def i, dif_neg e]

/- HOL4: ArrowP F (STATE_REFERENCES,p) (PURE UNIT_TYPE) (MONAD UNIT_TYPE STATE_EXN_TYPE) fibm fibm_v -/
theorem fibm_v_thm (p : ffi_proj φ) :
    ml_monad_translator.ArrowP False (STATE_REFERENCES, p) (ml_monad_translator.PURE UNIT_TYPE)
      (ml_monad_translator.MONAD UNIT_TYPE STATE_EXN_TYPE) fibm fibm_v := by
  refine Aux.M7PartE.clM fun st w u _ => ?_
  refine ml_monad_translator.EvalM_otherwise _ _ _ _ _ _ True (fun _ => True) _ _ _ _ _
    ⟨fun _ => ?_, fun st i _ => ?_⟩ ⟨trivial, fun _ _ => trivial⟩
  · refine Aux.M7PartE.bindM (Aux.M7PartE.fib_arguments p _ _ () st
      ⟨Aux.M7PartE.unitE, (Aux.M7PartE.getName_eq _ _).symm.trans rfl⟩) fun args w1 g1 => ?_
    refine Aux.M7PartE.bindM (Aux.M7PartE.apM rfl (hd_1_v_thm p STRING_TYPE)
      (Aux.M7PartE.varE rfl g1)) fun a w2 g2 => ?_
    refine Aux.M7PartE.bindM (Aux.M7PartE.apM rfl (Aux.M7PartE.fib_str_to_num p)
      (Aux.M7PartE.varE rfl g2)) fun n w3 g3 => ?_
    refine Aux.M7PartE.bindM (f := fun _ => stdio (print (mlit "\n"))) (Aux.M7PartE.fib_print p _ _ _ _
      ⟨by cert_syn [num_to_str_v_thm, Aux.M7PartE.fib_fiba],
        (Aux.M7PartE.getName_eq _ _).symm.trans rfl⟩) fun _ w4 _ => ?_
    exact Aux.M7PartE.fib_print p _ _ (mlit "\n") _
      ⟨Aux.M7PartE.strE _, (Aux.M7PartE.getName_eq _ _).symm.trans rfl⟩
  · refine Aux.M7PartE.bindM (Aux.M7PartE.fib_name p _ _ () st
      ⟨Aux.M7PartE.unitE, (Aux.M7PartE.getName_eq _ _).symm.trans rfl⟩) fun nm w1 g1 => ?_
    exact Aux.M7PartE.fib_print_err p _ _ _ _
      ⟨by cert_syn [Aux.M7PartE.strcat_cert], (Aux.M7PartE.getName_eq _ _).symm.trans rfl⟩

/- HOL4: (NUM ⟶ NUM ⟶ NUM ⟶ NUM) fiba fiba_v -/
theorem fiba_v_thm : Arrow NUM (Arrow NUM (Arrow NUM NUM)) fiba fiba_v := by
  let E := merge_env fibProg_env_2 init_env
  let base := write (mlit "fiba") fiba_v E
  let body := match fiba_v with
    | .Recclosure _ [(_,_,.Fun _ (.Fun _ t))] _ => t
    | _ => ast.Var (Short (mlit "fiba"))
  let run := fun n => ∀ i j vi vj vn, NUM i vi → NUM j vj → NUM n vn →
    ml_translator.Eval (write (mlit "v3") vn (write (mlit "v2") vj (write (mlit "v1") vi base)))
      body (NUM (fiba i j n))
  have curry : ∀ R : Nat → v → Prop,
      (∀ i j n vi vj vn, NUM i vi → NUM j vj → R n vn →
       ml_translator.Eval (write (mlit "v3") vn (write (mlit "v2") vj (write (mlit "v1") vi base)))
        body (NUM (fiba i j n))) →
      Arrow NUM (Arrow NUM (Arrow R NUM)) fiba fiba_v := by
    intro R f i vi hi rs po
    have ev : ml_translator.Eval (write (mlit "v1") vi base)
        (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") body))
        (Arrow NUM (Arrow R NUM) (fiba i)) := by
      apply Eval_Fun
      intro vj j hj
      apply Eval_Fun
      intro vn n hn
      exact f i j n vi vj vn hi hj hn
    obtain ⟨w,m,p,hw,hv⟩ := ev rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,fiba_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  suffices all : ∀ n, run n from curry NUM (fun i j n => all n i j)
  intro n
  induction n with
  | zero | succ n ih =>
    intro i j vi vj vn hi hj hn
    simp only [body,fiba_v]
    rw [fiba]
    apply Aux.M5PartA.ifBool
    · apply Eval_NUM_EQ
      · apply Eval_Var_Short _ _ hn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · exact Eval_Val_NUM _ 0
    · intro h; rw [dif_pos h]; apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    intro h
    rw [dif_neg h]
    first
    | exact (h rfl).elim
    | have recCall : Arrow NUM (Arrow NUM (Arrow (ml_translator.Eq NUM n) NUM)) fiba fiba_v := by
        apply curry
        rintro u w _ vu vw vt hu hw ⟨rfl,ht⟩
        exact ih u w vu vw vt hu hw ht
      apply Eval_Arrow (ml_translator.Eq NUM n) _ (fiba j (i+j)) _ _ _ (n+1-1)
      apply Eval_Arrow NUM _ (fiba j)
      apply Eval_Arrow NUM _ fiba
      · apply Eval_Var_Short _ _ recCall; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_NUM_ADD
        · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      apply Eval_Eq
      apply Eval_NUM_SUB _ _ _ 1 (n+1)
      · apply Eval_Var_Short _ _ hn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · exact Eval_Val_NUM _ 1
      · exact Nat.succ_pos _

section MonadicTranslatorTheorems
set_option autoImplicit false
open ml_monad_translator (EvalM MONAD write_list)

-- The HOL4 free variable printed `$var$(%%fibProg%%state_exn%%Fail%%)` is called `Fail_name` here.

/- HOL4: ∀a H.
  lookup_cons $var$(%%fibProg%%state_exn%%Fail%%) env = SOME (0,ExnStamp 11) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%fibProg%%state_exn%%Fail%%)) [])) (MONAD a STATE_EXN_TYPE raise_Fail) H -/
theorem EvalM_raise_Fail (Fail_name : «namespace».id modN conN) (ro : Prop) (env : sem_env v)
    (st : state_references) :
    ∀ (a : α → v → Prop) (H : (state_references → hprop) × ffi_proj φ),
      lookup_cons Fail_name env = some (0, ExnStamp 11) →
      EvalM ro env st (ast.Raise (ast.Con (some Fail_name) [])) (MONAD a STATE_EXN_TYPE raise_Fail) H := by
  intro a H h
  apply ml_monad_translator.EvalM_raise ro env st Fail_name 11 STATE_EXN_TYPE [] 0 Fail
  · intro vs len _
    cases vs <;> simp [LENGTH,STATE_EXN_TYPE] at len ⊢
  · rfl
  · rfl
  · rfl
  · exact h
  · simp [MAP,ml_monad_translator.LIST_CONJ,ZIP]

/- HOL4: Eval env exp (STRING_TYPE x) ∧ nsLookup env.v (Short «print») = SOME TextIO_print_v ⇒
EvalM F env st (App Opapp [Var (Short «print»); exp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (stdio (print x)))
  (STATE_REFERENCES,p) -/
theorem EvalM_print_stdio (p : ffi_proj φ) (env : sem_env v) (exp : ast.exp) (x : mlstring)
    (st : state_references) :
    Eval env exp (STRING_TYPE x) ∧
      nsLookup env.v (Short (mlit "print")) = some TextIOProg.TextIO_print_v →
    EvalM False env st (ast.App ast.Opapp [ast.Var (Short (mlit "print")), exp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (stdio (print x))) (STATE_REFERENCES, p) :=
  fun h => Aux.M7PartE.liftE (K := fun s => COMMANDLINE s.commandline) (fun _ => rfl) (fun _ _ => rfl)
    (TextIOProof.EvalM_print p env exp x st.stdio STATE_EXN_TYPE h)

/- HOL4: Eval env exp (STRING_TYPE x) ∧ nsLookup env.v (Long «TextIO» (Short «print_err»)) = SOME TextIO_print_err_v ⇒
EvalM F env st (App Opapp [Var (Long «TextIO» (Short «print_err»)); exp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (stdio (print_err x))) (STATE_REFERENCES,p) -/
theorem EvalM_print_err_stdio (p : ffi_proj φ) (env : sem_env v) (exp : ast.exp) (x : mlstring)
    (st : state_references) :
    Eval env exp (STRING_TYPE x) ∧
      nsLookup env.v (Long (mlit "TextIO") (Short (mlit "print_err"))) = some TextIOProg.TextIO_print_err_v →
    EvalM False env st (ast.App ast.Opapp [ast.Var (Long (mlit "TextIO") (Short (mlit "print_err"))), exp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (stdio (print_err x))) (STATE_REFERENCES, p) :=
  fun h => Aux.M7PartE.liftE (K := fun s => COMMANDLINE s.commandline) (fun _ => rfl) (fun _ _ => rfl)
    (TextIOProof.EvalM_print_err p env exp x st.stdio STATE_EXN_TYPE h)

/- HOL4: Eval env exp (UNIT_TYPE u) ∧ nsLookup env.v (Long «CommandLine» (Short «name»)) = SOME CommandLine_name_v ⇒
EvalM F env st (App Opapp [Var (Long «CommandLine» (Short «name»)); exp])
  (MONAD STRING_TYPE STATE_EXN_TYPE (commandline (name u))) (STATE_REFERENCES,p) -/
theorem EvalM_name_commandline (p : ffi_proj φ) (env : sem_env v) (exp : ast.exp) (u : Unit)
    (st : state_references) :
    Eval env exp (UNIT_TYPE u) ∧
      nsLookup env.v (Long (mlit "CommandLine") (Short (mlit "name"))) = some CommandLineProg.CommandLine_name_v →
    EvalM False env st (ast.App ast.Opapp [ast.Var (Long (mlit "CommandLine") (Short (mlit "name"))), exp])
      (MONAD STRING_TYPE STATE_EXN_TYPE (commandline (name u))) (STATE_REFERENCES, p) :=
  fun h => Aux.M7PartE.fib_name p env exp u st h

/- HOL4: ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  bind_names = [] ⇒
  lookup_cons $var$(%%fibProg%%state_exn%%Fail%%) env = SOME (0,ExnStamp 11) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st'. a2 st' ⇒ EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 state)) H) ⇒
  (∀st'. a1 ∧ (CONTAINER (x1 st = (M_failure Fail,st')) ⇒ a2 st')) ⇒
  EvalM ro env st (Handle exp1 [(Pcon (SOME $var$(%%fibProg%%state_exn%%Fail%%)) [],exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H -/
theorem EvalM_handle_Fail (Fail_name : «namespace».id modN conN) (ro : Prop) (env : sem_env v)
    (st : state_references) (exp1 exp2 : ast.exp) (x1 x2 : M state_references α state_exn)
    (a1 : Prop) (a2 : state_references → Prop) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop) (H : (state_references → hprop) × ffi_proj φ),
      ALL_DISTINCT bind_names →
      bind_names = [] →
      lookup_cons Fail_name env = some (0, ExnStamp 11) →
      (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
      (∀ st', a2 st' →
        EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun state => x2 state)) H) →
      (∀ st', a1 ∧ (CONTAINER (x1 st = (M_failure Fail, st')) → a2 st')) →
      EvalM ro env st (ast.Handle exp1 [(ast.Pcon (some Fail_name) [], exp2)])
        (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H := by
  rintro names a H hd rfl hc h1 h2 h
  apply ml_monad_translator.EvalM_handle ro env st a1 exp1 exp2 Fail_name 11
    (fun _ => True) (fun _ vs => vs = []) STATE_EXN_TYPE
    (fun x f => handle_Fail x (f Fail)) x1 (fun _ => x2) 0 (fun s _ => a2 s) []
  · rintro s ⟨⟩ t _ he
    simp [handle_Fail,he]
  · intro s hs
    unfold handle_Fail
    cases he : x1 s with
    | mk r t =>
      cases r with
      | M_success => rfl
      | M_failure e => exact (hs e t trivial he).elim
  · rintro ⟨⟩ w hw _
    exact ⟨[],hw,rfl,rfl⟩
  · intro e w _ hf; exact (hf trivial).elim
  · exact hd
  · rfl
  · exact hc
  · refine ⟨h1,?_⟩
    rintro s e vs rfl hs
    exact h2 s hs
  · rintro s ⟨⟩
    exact ⟨(h s).1,fun he => (h s).2 he.1⟩

/- HOL4: Eval env exp (UNIT_TYPE u) ∧ nsLookup env.v (Long «CommandLine» (Short «arguments»)) = SOME CommandLine_arguments_v ⇒
EvalM F env st (App Opapp [Var (Long «CommandLine» (Short «arguments»)); exp])
  (MONAD (LIST_TYPE STRING_TYPE) STATE_EXN_TYPE (commandline (arguments u))) (STATE_REFERENCES,p) -/
theorem EvalM_arguments_commandline (p : ffi_proj φ) (env : sem_env v) (exp : ast.exp) (u : Unit)
    (st : state_references) :
    Eval env exp (UNIT_TYPE u) ∧
      nsLookup env.v (Long (mlit "CommandLine") (Short (mlit "arguments"))) =
        some CommandLineProg.CommandLine_arguments_v →
    EvalM False env st (ast.App ast.Opapp [ast.Var (Long (mlit "CommandLine") (Short (mlit "arguments"))), exp])
      (MONAD (LIST_TYPE STRING_TYPE) STATE_EXN_TYPE (commandline (arguments u))) (STATE_REFERENCES, p) :=
  fun h => Aux.M7PartE.fib_arguments p env exp u st h

end MonadicTranslatorTheorems

end fibProg

