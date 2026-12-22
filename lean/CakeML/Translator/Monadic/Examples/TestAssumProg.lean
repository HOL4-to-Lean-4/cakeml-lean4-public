import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace test_assumProg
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
  state_refs = <| the_num : num ; the_string : string|>
End -/
structure state_refs where
  the_num : Nat
  the_string : string
  deriving Nonempty
/- HOL4: Datatype:
  state_exn = Fail string | Subscript
End -/
inductive state_exn where
  | Fail : string → state_exn
  | Subscript : state_exn
  deriving Nonempty
export state_exn (Fail Subscript)
/- HOL4: ∀e1. failwith e1 = (λstate. (M_failure (Fail e1),state)) -/
def raise_Fail (x0 : string) : M state_refs β state_exn := fun s => (M_failure (Fail x0),s)
/- HOL4: ∀x f.
    handle_Fail x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail e1),state) => f e1 state
       | (M_failure Subscript,state) => (M_failure Subscript,state)) -/
def handle_Fail (x : M state_refs β state_exn) (f : string → M state_refs β state_exn) : M state_refs β state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail x0),t) => f x0 t
  | r => r
/- HOL4: raise_Subscript = (λstate. (M_failure Subscript,state)) -/
def raise_Subscript  : M state_refs β state_exn := fun s => (M_failure (Subscript ),s)
/- HOL4: ∀x f.
    handle_Subscript x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail e1),state) => (M_failure (Fail e1),state)
       | (M_failure Subscript,state) => f state) -/
def handle_Subscript (x : M state_refs β state_exn) (f : M state_refs β state_exn) : M state_refs β state_exn := fun s =>
  match x s with
  | (.M_failure (.Subscript ),t) => f  t
  | r => r
/- HOL4: (∀s. STATE_EXN_v (Fail s) = Conv (SOME (ExnStamp 4)) [LIST_v CHAR_v s]) ∧
  STATE_EXN_v Subscript = Conv (SOME (ExnStamp 3)) [] -/
def STATE_EXN_v : state_exn → v
  | .Fail x0 => Conv (some (ExnStamp 4)) [LIST_v CHAR_v x0]
  | .Subscript  => Conv (some (ExnStamp 3)) []
/- HOL4: (∀x_1_x1_1_ v.
     STATE_EXN_TYPE (Fail x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (ExnStamp 4)) [v2_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v2_1) ∧
  ∀v. STATE_EXN_TYPE Subscript v ⇔ v = Conv (SOME (ExnStamp 3)) [] -/
def STATE_EXN_TYPE : state_exn → v → Prop
  | .Fail x0,w => ∃ u0, w = Conv (some (ExnStamp 4)) [u0] ∧ LIST_TYPE CHAR x0 u0
  | .Subscript ,w => w = Conv (some (ExnStamp 3)) []
/- HOL4: get_the_num = (λstate. (M_success state.the_num,state)) -/
def get_the_num : M state_refs (Nat) γ := fun s => (M_success s.the_num,s)
/- HOL4: ∀x. set_the_num x = (λstate. (M_success (),state with the_num := x)) -/
def set_the_num (x : Nat) : M state_refs Unit γ := fun s => (M_success (),{s with the_num := x})
/- HOL4: ref_init_the_num = 0 -/
def ref_init_the_num : Nat := 0
/- HOL4: NUM ref_init_the_num ref_init_the_num_v -/
def ref_init_the_num_v := NUM_v ref_init_the_num
/- HOL4: ∀po. ref_init_the_num_refs po = [] -/
def ref_init_the_num_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure ref_init_the_numOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: ref_init_the_num_po -/
def ref_init_the_num_po := (Classical.choice (inferInstance : Nonempty ref_init_the_numOracle)).fn
/- HOL4: get_the_string = (λstate. (M_success state.the_string,state)) -/
def get_the_string : M state_refs (string) γ := fun s => (M_success s.the_string,s)
/- HOL4: ∀x. set_the_string x = (λstate. (M_success (),state with the_string := x)) -/
def set_the_string (x : string) : M state_refs Unit γ := fun s => (M_success (),{s with the_string := x})
/- HOL4: ref_init_the_string = "" -/
def ref_init_the_string : string := []
/- HOL4: LIST_TYPE CHAR ref_init_the_string ref_init_the_string_v -/
def ref_init_the_string_v := LIST_v CHAR_v ref_init_the_string
/- HOL4: ∀po. ref_init_the_string_refs po = [] -/
def ref_init_the_string_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure ref_init_the_stringOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: ref_init_the_string_po -/
def ref_init_the_string_po := (Classical.choice (inferInstance : Nonempty ref_init_the_stringOracle)).fn
/- HOL4: the_num = Loc T 0 -/
def the_num := Loc True 0
/- HOL4: the_string = Loc T 1 -/
def the_string := Loc True 1
/- HOL4: STATE_PINV = (λstate. EVEN state.the_num ∧ state.the_string = "") -/
def STATE_PINV (s : state_refs) := s.the_num % 2 = 0 ∧ s.the_string = []
/- HOL4: STATE_REFS =
  (λstate. REF_REL NUM the_num state.the_num * REF_REL (LIST_TYPE CHAR) the_string state.the_string * &STATE_PINV state) -/
def STATE_REFS (s : state_refs) : hprop := STAR (REF_REL NUM the_num s.the_num) (STAR (REF_REL (LIST_TYPE CHAR) the_string s.the_string) (cond (STATE_PINV s)))
/- HOL4: ∀x. pf x = if EVEN x then x else ARB -/
def pf (x : Nat) := if x%2 = 0 then x else ARB
/- HOL4: ∀v1. pf_side v1 ⇔ EVEN v1 -/
def pf_side (x : Nat) := x%2 = 0
/- HOL4: mf () = st_ex_bind get_the_num (λx. st_ex_return (pf x)) -/
def mf (_ : Unit) : M state_refs Nat α := st_ex_bind get_the_num fun x => st_ex_return (pf x)
/- HOL4: ∀st1 v2. mf_side st1 v2 ⇔ pf_side st1.the_num -/
def mf_side (s : state_refs) (_ : Unit) := pf_side s.the_num
/- HOL4: mf2 () = st_ex_bind get_the_num (λx. st_ex_ignore_bind (set_the_num x) (st_ex_return ())) -/
def mf2 (_ : Unit) : M state_refs Unit α := st_ex_bind get_the_num fun x => st_ex_ignore_bind (set_the_num x) (st_ex_return ())
/- HOL4: ∀x. mf3 x = set_the_num x -/
def mf3 (x : Nat) : M state_refs Unit α := set_the_num x
/- HOL4: ∀st1 v1. mf3_side st1 v1 ⇔ EVEN st1.the_num ∧ st1.the_string = "" ⇒ EVEN v1 -/
def mf3_side (s : state_refs) (x : Nat) := STATE_PINV s → pf_side x
/- HOL4: mf4 () = get_the_num -/
def mf4 (_ : Unit) : M state_refs Nat α := get_the_num
/- HOL4: ∀x. mf5 x = st_ex_bind get_the_num (λy. st_ex_return (x + y)) -/
def mf5 (x : Nat) : M state_refs Nat α := st_ex_bind get_the_num fun y => st_ex_return (x+y)
/- HOL4: ∀l. mf6 l = case l of [] => st_ex_return 0 | x::l => st_ex_return 1 -/
def mf6 (l : List α) : M β Nat γ := st_ex_return (if l = [] then 0 else 1)
/- HOL4: ∀l1 l2.
    mf7 l1 l2 =
    st_ex_bind (if LENGTH l1 = LENGTH l2 then st_ex_return () else failwith "") (λz. st_ex_return (ZIP (l1,l2))) -/
def mf7 (l : List α) (r : List β) : M state_refs (List (α × β)) state_exn :=
  st_ex_bind (if l.length = r.length then st_ex_return () else raise_Fail []) fun _ => st_ex_return (l.zip r)
/- HOL4: test_assumProg_env = write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def test_assumProg_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: test_assumProg_env_0 =
  write_cons «Fail» (LENGTH [Atapp [Atapp [] (Short «char»)] (Short «list»)],ExnStamp 4) test_assumProg_env -/
def test_assumProg_env_0 : sem_env v :=
  write_cons (mlit "Fail") (LENGTH [ast.Atapp [ast.Atapp [] (Short (mlit "char"))] (Short (mlit "list"))],ExnStamp 4) test_assumProg_env
/- HOL4: test_assumProg_env_1 = write «ref_init_the_num» ref_init_the_num_v test_assumProg_env_0 -/
def test_assumProg_env_1 : sem_env v :=
  write (mlit "ref_init_the_num") ref_init_the_num_v test_assumProg_env_0
/- HOL4: test_assumProg_env_2 = write «the_num» the_num test_assumProg_env_1 -/
def test_assumProg_env_2 : sem_env v :=
  write (mlit "the_num") the_num test_assumProg_env_1
/- HOL4: test_assumProg_env_3 = write «ref_init_the_string» ref_init_the_string_v test_assumProg_env_2 -/
def test_assumProg_env_3 : sem_env v :=
  write (mlit "ref_init_the_string") ref_init_the_string_v test_assumProg_env_2
/- HOL4: test_assumProg_env_4 = write «the_string» the_string test_assumProg_env_3 -/
def test_assumProg_env_4 : sem_env v :=
  write (mlit "the_string") the_string test_assumProg_env_3
/- HOL4: even_v =
  Recclosure (merge_env test_assumProg_env_4 init_env)
    [(«even»,«v1»,
      If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
        (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
        (App (Arith Not BoolT) [App Opapp [Var (Short «even»); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]]]))]
    «even» -/
def even_v : v :=
  Recclosure (merge_env test_assumProg_env_4 init_env) [((mlit "even"),(mlit "v1"), ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Arith ast.Not BoolT) [ast.App Opapp [ast.Var (Short (mlit "even")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]]]))] (mlit "even")
/- HOL4: test_assumProg_env_5 = write «even» even_v test_assumProg_env_4 -/
def test_assumProg_env_5 : sem_env v :=
  write (mlit "even") even_v test_assumProg_env_4
/- HOL4: pf_v =
  Closure (merge_env test_assumProg_env_5 init_env) «v1»
    (If (App Opapp [Var (Short «even»); Var (Short «v1»)]) (Var (Short «v1»)) (Raise (Con (SOME (Short «Bind»)) []))) -/
def pf_v : v :=
  Closure (merge_env test_assumProg_env_5 init_env) (mlit "v1") (ast.If (ast.App Opapp [ast.Var (Short (mlit "even")), ast.Var (Short (mlit "v1"))]) (ast.Var (Short (mlit "v1"))) (ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])))
/- HOL4: test_assumProg_env_6 = write «pf» pf_v test_assumProg_env_5 -/
def test_assumProg_env_6 : sem_env v :=
  write (mlit "pf") pf_v test_assumProg_env_5
/- HOL4: mf_v =
  Closure (merge_env test_assumProg_env_6 init_env) «v2»
    (Let (SOME «v1») (App Opderef [Var (Short «the_num»)]) (App Opapp [Var (Short «pf»); Var (Short «v1»)])) -/
def mf_v : v :=
  Closure (merge_env test_assumProg_env_6 init_env) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "the_num"))]) (ast.App Opapp [ast.Var (Short (mlit "pf")), ast.Var (Short (mlit "v1"))]))
/- HOL4: test_assumProg_env_7 = write «mf» mf_v test_assumProg_env_6 -/
def test_assumProg_env_7 : sem_env v :=
  write (mlit "mf") mf_v test_assumProg_env_6
/- HOL4: mf2_v =
  Closure (merge_env test_assumProg_env_7 init_env) «v3»
    (Let (SOME «v2») (App Opderef [Var (Short «the_num»)])
       (Let (SOME «v1») (App Opassign [Var (Short «the_num»); Var (Short «v2»)]) (Con NONE []))) -/
def mf2_v : v :=
  Closure (merge_env test_assumProg_env_7 init_env) (mlit "v3") (ast.Let (some (mlit "v2")) (ast.App Opderef [ast.Var (Short (mlit "the_num"))]) (ast.Let (some (mlit "v1")) (ast.App Opassign [ast.Var (Short (mlit "the_num")), ast.Var (Short (mlit "v2"))]) (ast.Con none [])))
/- HOL4: test_assumProg_env_8 = write «mf2» mf2_v test_assumProg_env_7 -/
def test_assumProg_env_8 : sem_env v :=
  write (mlit "mf2") mf2_v test_assumProg_env_7
/- HOL4: mf3_v =
  Closure (merge_env test_assumProg_env_8 init_env) «v1» (App Opassign [Var (Short «the_num»); Var (Short «v1»)]) -/
def mf3_v : v :=
  Closure (merge_env test_assumProg_env_8 init_env) (mlit "v1") (ast.App Opassign [ast.Var (Short (mlit "the_num")), ast.Var (Short (mlit "v1"))])
/- HOL4: test_assumProg_env_9 = write «mf3» mf3_v test_assumProg_env_8 -/
def test_assumProg_env_9 : sem_env v :=
  write (mlit "mf3") mf3_v test_assumProg_env_8
/- HOL4: mf4_v = Closure (merge_env test_assumProg_env_9 init_env) «v1» (App Opderef [Var (Short «the_num»)]) -/
def mf4_v : v :=
  Closure (merge_env test_assumProg_env_9 init_env) (mlit "v1") (ast.App Opderef [ast.Var (Short (mlit "the_num"))])
/- HOL4: test_assumProg_env_10 = write «mf4» mf4_v test_assumProg_env_9 -/
def test_assumProg_env_10 : sem_env v :=
  write (mlit "mf4") mf4_v test_assumProg_env_9
/- HOL4: mf5_v =
  Closure (merge_env test_assumProg_env_10 init_env) «v2»
    (Let (SOME «v1») (App Opderef [Var (Short «the_num»)]) (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])) -/
def mf5_v : v :=
  Closure (merge_env test_assumProg_env_10 init_env) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "the_num"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))
/- HOL4: test_assumProg_env_11 = write «mf5» mf5_v test_assumProg_env_10 -/
def test_assumProg_env_11 : sem_env v :=
  write (mlit "mf5") mf5_v test_assumProg_env_10
/- HOL4: mf6_v =
  Closure (merge_env test_assumProg_env_11 init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Lit (IntLit 0));
        (Pcon (SOME (Short «::»)) (MAP Pvar [«v2»; «v1»]),Lit (IntLit 1))]) -/
def mf6_v : v :=
  Closure (merge_env test_assumProg_env_11 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v2"), (mlit "v1")]),ast.Lit (ast.IntLit 1))])
/- HOL4: test_assumProg_env_12 = write «mf6» mf6_v test_assumProg_env_11 -/
def test_assumProg_env_12 : sem_env v :=
  write (mlit "mf6") mf6_v test_assumProg_env_11
/- HOL4: length_v =
  Recclosure (merge_env test_assumProg_env_12 init_env)
    [(«length»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App (Arith Add IntT) [App Opapp [Var (Short «length»); Var (Short «v1»)]; Lit (IntLit 1)])])] «length» -/
def length_v : v :=
  Recclosure (merge_env test_assumProg_env_12 init_env) [((mlit "length"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Arith ast.Add IntT) [ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 1)])])] (mlit "length")
/- HOL4: test_assumProg_env_13 = write «length» length_v test_assumProg_env_12 -/
def test_assumProg_env_13 : sem_env v :=
  write (mlit "length") length_v test_assumProg_env_12
/- HOL4: zip_v =
  Recclosure (merge_env test_assumProg_env_13 init_env)
    [(«zip»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon NONE [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
             (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v5»))
                [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                 (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con NONE [Var (Short «v4»); Var (Short «v2»)];
                     App Opapp [Var (Short «zip»); Con NONE [Var (Short «v3»); Var (Short «v1»)]]])])])])] «zip» -/
def zip_v : v :=
  Recclosure (merge_env test_assumProg_env_13 init_env) [((mlit "zip"),(mlit "v7"), ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon none [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.Con none [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.Var (Short (mlit "zip")), ast.Con none [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]]])])])])] (mlit "zip")
/- HOL4: test_assumProg_env_14 = write «zip» zip_v test_assumProg_env_13 -/
def test_assumProg_env_14 : sem_env v :=
  write (mlit "zip") zip_v test_assumProg_env_13
/- HOL4: mf7_v =
  Closure (merge_env test_assumProg_env_14 init_env) «v2»
    (Fun «v3»
       (Let (SOME «v1»)
          (If
             (App (Test Equal IntT)
                [App Opapp [Var (Short «length»); Var (Short «v2»)]; App Opapp [Var (Short «length»); Var (Short «v3»)]])
             (Con NONE []) (Raise (Con (SOME (Short «Fail»)) [Con (SOME (Short «[]»)) []])))
          (App Opapp [Var (Short «zip»); Con NONE [Var (Short «v2»); Var (Short «v3»)]]))) -/
def mf7_v : v :=
  Closure (merge_env test_assumProg_env_14 init_env) (mlit "v2") (ast.Fun (mlit "v3") (ast.Let (some (mlit "v1")) (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "v3"))]]) (ast.Con none []) (ast.Raise (ast.Con (some (Short (mlit "Fail"))) [ast.Con (some (Short (mlit "[]"))) []]))) (ast.App Opapp [ast.Var (Short (mlit "zip")), ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]])))
/- HOL4: test_assumProg_env_15 = write «mf7» mf7_v test_assumProg_env_14 -/
def test_assumProg_env_15 : sem_env v :=
  write (mlit "mf7") mf7_v test_assumProg_env_14
/- HOL4: ∀ffi po.
    test_assumProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_assumProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    test_assumProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_assumProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    test_assumProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := ref_init_the_num_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_assumProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_the_num_po x.2}
/- HOL4: ∀ffi po.
    test_assumProg_st_2 (ffi,po) =
    <|clock := 0; refs := [Refv ref_init_the_num_v]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5;
      eval_state := NONE; ptr_eq_oracle := ref_init_the_num_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_assumProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_the_num_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_the_num_po x.2}
/- HOL4: ∀ffi po.
    test_assumProg_st_3 (ffi,po) =
    <|clock := 0; refs := [Refv ref_init_the_num_v]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5;
      eval_state := NONE; ptr_eq_oracle := ref_init_the_string_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_assumProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_the_num_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_the_string_po x.2}
/- HOL4: ∀ffi po.
    test_assumProg_st_4 (ffi,po) =
    <|clock := 0; refs := [Refv ref_init_the_num_v; Refv ref_init_the_string_v]; ffi := ffi; next_type_stamp := 3;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := ref_init_the_string_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def test_assumProg_st_4 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_the_num_v, Refv ref_init_the_string_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_the_string_po x.2}

private structure TemporaryCode where
  temp_ref_init_the_string_code : ast.exp
  temp_ref_init_the_num_code : ast.exp
  temp_pf_code : ast.exp
  temp_mf_code : ast.exp
  temp_mf7_code : ast.exp
  temp_mf6_code : ast.exp
  temp_mf5_code : ast.exp
  temp_mf4_code : ast.exp
  temp_mf3_code : ast.exp
  temp_mf2_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: test_assumProg$@temp____ref_init_the_string_code____ : exp -/
def temp_ref_init_the_string_code : ast.exp := temporaryCode.temp_ref_init_the_string_code
/- HOL4: test_assumProg$@temp____ref_init_the_num_code____ : exp -/
def temp_ref_init_the_num_code : ast.exp := temporaryCode.temp_ref_init_the_num_code
/- HOL4: test_assumProg$@temp____pf_code____ : exp -/
def temp_pf_code : ast.exp := temporaryCode.temp_pf_code
/- HOL4: test_assumProg$@temp____mf_code____ : exp -/
def temp_mf_code : ast.exp := temporaryCode.temp_mf_code
/- HOL4: test_assumProg$@temp____mf7_code____ : exp -/
def temp_mf7_code : ast.exp := temporaryCode.temp_mf7_code
/- HOL4: test_assumProg$@temp____mf6_code____ : exp -/
def temp_mf6_code : ast.exp := temporaryCode.temp_mf6_code
/- HOL4: test_assumProg$@temp____mf5_code____ : exp -/
def temp_mf5_code : ast.exp := temporaryCode.temp_mf5_code
/- HOL4: test_assumProg$@temp____mf4_code____ : exp -/
def temp_mf4_code : ast.exp := temporaryCode.temp_mf4_code
/- HOL4: test_assumProg$@temp____mf3_code____ : exp -/
def temp_mf3_code : ast.exp := temporaryCode.temp_mf3_code
/- HOL4: test_assumProg$@temp____mf2_code____ : exp -/
def temp_mf2_code : ast.exp := temporaryCode.temp_mf2_code
/- HOL4: ∀f n l. state_refs n l with the_num updated_by f = state_refs (f n) l -/
def state_refs.the_num_fupd (g : (Nat) → Nat) (s : state_refs) : state_refs := {s with the_num := g s.the_num}
/- HOL4: ∀f n l. state_refs n l with the_string updated_by f = state_refs n (f l) -/
def state_refs.the_string_fupd (g : (string) → string) (s : state_refs) : state_refs := {s with the_string := g s.the_string}
/- HOL4: ∀a0 a1 f. state_refs_CASE (state_refs a0 a1) f = f a0 a1 -/
def state_refs_CASE {ρ : Type} (z : state_refs) (h0 : (Nat) → (string) → ρ) : ρ :=
  match z with
  | .mk x0 x1 => h0 x0 x1
/- HOL4: ∀a0 a1. state_refs_size (state_refs a0 a1) = 1 + (a0 + list_size char_size a1) -/
/- HOL4: ∀a0 a1. state_refs_size (state_refs a0 a1) = 1 + (a0 + list_size char_size a1) -/
def state_refs_size : state_refs → Nat
  | .mk x0 x1 => 1 + (x0 + list_size char_size x1)
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
private structure state_refsBij where
  abs : ((Nat) × (string)) → state_refs
  rep : state_refs → ((Nat) × (string))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_refsFrom : ((Nat) × (string)) → state_refs
  | (x0,x1) => .mk x0 x1
private def state_refsTo : state_refs → ((Nat) × (string))
  | .mk x0 x1 => (x0,x1)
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
/- HOL4: (∀a0 f v. state_exn_CASE (Fail a0) f v = f a0) ∧ ∀f v. state_exn_CASE Subscript f v = v -/
def state_exn_CASE {ρ : Type} (z : state_exn) (h0 : (string) → ρ) (h1 : ρ) : ρ :=
  match z with
  | .Fail x0 => h0 x0
  | .Subscript  => h1 
/- HOL4: (∀a0. state_exn_size (Fail a0) = 1 + list_size char_size a0) ∧ state_exn_size Subscript = 0 -/
/- HOL4: (∀a0. state_exn_size (Fail a0) = 1 + list_size char_size a0) ∧ state_exn_size Subscript = 0 -/
def state_exn_size : state_exn → Nat
  | .Fail x0 => 1 + list_size char_size x0
  | .Subscript  => 0
/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
private structure state_exnBij where
  abs : ((string)) ⊕ Unit → state_exn
  rep : state_exn → ((string)) ⊕ Unit
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_exnFrom : ((string)) ⊕ Unit → state_exn
  | Sum.inl (x0) => .Fail x0
  | Sum.inr (()) => .Subscript 
private def state_exnTo : state_exn → ((string)) ⊕ Unit
  | .Fail x0 => Sum.inl (x0)
  | .Subscript  => Sum.inr (())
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

/- HOL4: Overload failwith = ``raise_Fail`` -/
abbrev failwith : string → M state_refs β state_exn := raise_Fail

/- HOL4: (state.the_num = 0) /\ (state.the_string = "") ==> STATE_PINV state -/
theorem STATE_PINV_VALID (state : state_refs) :
    state.the_num = 0 ∧ state.the_string = [] → STATE_PINV state := by
  rintro ⟨hnum,hstr⟩
  simp [STATE_PINV,hnum,hstr]

/- HOL4: ZIP x = case x of
      (x::l1, y::l2) => (x, y) :: ( ZIP (l1,l2) )
    | ([], [])       => []
    | _              => [] -/
theorem ZIP_def2 (x : List α × List β) :
    ZIP x = match x with
      | (a :: l₁, b :: l₂) => (a, b) :: ZIP (l₁, l₂)
      | ([], []) => []
      | _ => [] := by
  rcases x with ⟨xs,ys⟩
  cases xs <;> cases ys <;> simp [ZIP]

end test_assumProg
