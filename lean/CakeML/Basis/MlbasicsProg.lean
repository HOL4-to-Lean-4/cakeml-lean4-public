import CakeML.Semantics.SemanticPrimitives
import CakeML.Aux.M6PartA.Refs
import CakeML.Translator.MlTranslator
import CakeML.Basis.StringProg
import CakeML.Characteristic.CfApp

noncomputable section
open Classical
namespace mlbasicsProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open StringProg 
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀name prim.
    mk_binop name prim = Dlet NoLocs (Pvar name) (Fun «x» (Fun «y» (App prim [Var (Short «x»); Var (Short «y»)]))) -/
def mk_binop (n : mlstring) (p : op) := Dlet NoLocs (Pvar n) (Fun (mlit "x") (Fun (mlit "y") (App p [Var (Short (mlit "x")),Var (Short (mlit "y"))])))
/- HOL4: ∀name prim. mk_unop name prim = Dlet NoLocs (Pvar name) (Fun «x» (App prim [Var (Short «x»)])) -/
def mk_unop (n : mlstring) (p : op) := Dlet NoLocs (Pvar n) (Fun (mlit "x") (App p [Var (Short (mlit "x"))]))
/- HOL4: ∀b. bool_toString b = if b then «True» else «False» -/
def bool_toString (b : Prop) := if b then mlit "True" else mlit "False"
/- HOL4: ∀s. bool_fromString s = if s = «True» then SOME T else if s = «False» then SOME F else NONE -/
def bool_fromString (s : mlstring) := if s = mlit "True" then some True else if s = mlit "False" then some False else none
/- HOL4: ∀f1 f2 x y. pair_toString f1 f2 (x,y) = concat [«(»; f1 x; «, »; f2 y; «)»] -/
def pair_toString (f : α → mlstring) (g : β → mlstring) (x : α × β) := mlstring.concat [mlit "(",f x.1,mlit ", ",g x.2,mlit ")"]
/- HOL4: ∀s v. Fail_exn s v ⇔ ∃sv. v = Conv (SOME (ExnStamp 4)) [sv] ∧ STRING_TYPE s sv -/
def Fail_exn (s : mlstring) (w : v) := ∃ u, w = Conv (some (ExnStamp 4)) [u] ∧ STRING_TYPE s u
/- HOL4: Bool_not = (λx. ¬x) -/
def Bool_not := _root_.Not
/- HOL4: Bool_eq = $<=> -/
def Bool_eq := Iff
/- HOL4: eq = (λx1 x2. x1 = x2) -/
def eq (x y : α) := x = y
/- HOL4: neq = (λx1 x2. x1 ≠ x2) -/
def neq (x y : α) := x ≠ y
/- HOL4: not = (λx. ¬x) -/
def «not» := _root_.Not
/- HOL4: append = $++ -/
def append (x y : List α) := x ++ y
/- HOL4: mlbasicsProg$strcat = strcat -/
def strcat := mlstring.strcat
/- HOL4: ∀v1 v2. div_1_side v1 v2 ⇔ v2 ≠ 0 -/
def div_1_side (_ y : Int) := y ≠ 0
/- HOL4: ∀v1 v2. mod_1_side v1 v2 ⇔ v2 ≠ 0 -/
def mod_1_side := div_1_side
/- HOL4: plus = $+ -/
def plus (x y : Int) := x + y
/- HOL4: minus = $- -/
def minus (x y : Int) := x - y
/- HOL4: times = $* -/
def times (x y : Int) := x * y
/- HOL4: lt = $< -/
def lt (x y : Int) := x < y
/- HOL4: gt = $> -/
def gt (x y : Int) := x > y
/- HOL4: le = $<= -/
def le (x y : Int) := x ≤ y
/- HOL4: ge = $>= -/
def ge (x y : Int) := x ≥ y
/- HOL4: div = $/ -/
def div (x y : Int) := int_div x y
/- HOL4: mod = $% -/
def mod (x y : Int) := int_mod x y
/- HOL4: uminus = (λi. -i) -/
def uminus (x : Int) := -x
/- HOL4: plus_v =
  Closure (merge_env StringProg_env_51 init_env) «v1»
    (Fun «v2» (App (Arith Add IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def plus_v : v :=
  Closure (merge_env StringProg_env_51 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: mlbasicsProg_env = write «+» plus_v StringProg_env_51 -/
def mlbasicsProg_env : sem_env v :=
  write (mlit "+") plus_v StringProg_env_51
/- HOL4: minus_v =
  Closure (merge_env mlbasicsProg_env init_env) «v1»
    (Fun «v2» (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def minus_v : v :=
  Closure (merge_env mlbasicsProg_env init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: mlbasicsProg_env_0 = write «-» minus_v mlbasicsProg_env -/
def mlbasicsProg_env_0 : sem_env v :=
  write (mlit "-") minus_v mlbasicsProg_env
/- HOL4: times_v =
  Closure (merge_env mlbasicsProg_env_0 init_env) «v1»
    (Fun «v2» (App (Arith Mul IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def times_v : v :=
  Closure (merge_env mlbasicsProg_env_0 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: mlbasicsProg_env_1 = write «*» times_v mlbasicsProg_env_0 -/
def mlbasicsProg_env_1 : sem_env v :=
  write (mlit "*") times_v mlbasicsProg_env_0
/- HOL4: div_1_v =
  Closure (merge_env mlbasicsProg_env_1 init_env) «v1»
    (Fun «v2» (App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def div_1_v : v :=
  Closure (merge_env mlbasicsProg_env_1 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Div RoundDown) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: mlbasicsProg_env_2 = write «div» div_1_v mlbasicsProg_env_1 -/
def mlbasicsProg_env_2 : sem_env v :=
  write (mlit "div") div_1_v mlbasicsProg_env_1
/- HOL4: mod_1_v =
  Closure (merge_env mlbasicsProg_env_2 init_env) «v1»
    (Fun «v2» (App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def mod_1_v : v :=
  Closure (merge_env mlbasicsProg_env_2 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Mod RoundDown) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: mlbasicsProg_env_3 = write «mod» mod_1_v mlbasicsProg_env_2 -/
def mlbasicsProg_env_3 : sem_env v :=
  write (mlit "mod") mod_1_v mlbasicsProg_env_2
/- HOL4: lt_v =
  Closure (merge_env mlbasicsProg_env_3 init_env) «v1»
    (Fun «v2» (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def lt_v : v :=
  Closure (merge_env mlbasicsProg_env_3 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: mlbasicsProg_env_4 = write «<» lt_v mlbasicsProg_env_3 -/
def mlbasicsProg_env_4 : sem_env v :=
  write (mlit "<") lt_v mlbasicsProg_env_3
/- HOL4: gt_v =
  Closure (merge_env mlbasicsProg_env_4 init_env) «v1»
    (Fun «v2» (App (Test (Compare Gt) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def gt_v : v :=
  Closure (merge_env mlbasicsProg_env_4 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Gt) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: mlbasicsProg_env_5 = write «>» gt_v mlbasicsProg_env_4 -/
def mlbasicsProg_env_5 : sem_env v :=
  write (mlit ">") gt_v mlbasicsProg_env_4
/- HOL4: le_v =
  Closure (merge_env mlbasicsProg_env_5 init_env) «v1»
    (Fun «v2» (App (Test (Compare Leq) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def le_v : v :=
  Closure (merge_env mlbasicsProg_env_5 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: mlbasicsProg_env_6 = write «<=» le_v mlbasicsProg_env_5 -/
def mlbasicsProg_env_6 : sem_env v :=
  write (mlit "<=") le_v mlbasicsProg_env_5
/- HOL4: ge_v =
  Closure (merge_env mlbasicsProg_env_6 init_env) «v1»
    (Fun «v2» (App (Test (Compare Geq) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def ge_v : v :=
  Closure (merge_env mlbasicsProg_env_6 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: mlbasicsProg_env_7 = write «>=» ge_v mlbasicsProg_env_6 -/
def mlbasicsProg_env_7 : sem_env v :=
  write (mlit ">=") ge_v mlbasicsProg_env_6
/- HOL4: uminus_v =
  Closure (merge_env mlbasicsProg_env_7 init_env) «v1» (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «v1»)]) -/
def uminus_v : v :=
  Closure (merge_env mlbasicsProg_env_7 init_env) (mlit "v1") (ast.App (ast.Arith ast.Sub IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v1"))])
/- HOL4: mlbasicsProg_env_8 = write «~» uminus_v mlbasicsProg_env_7 -/
def mlbasicsProg_env_8 : sem_env v :=
  write (mlit "~") uminus_v mlbasicsProg_env_7
/- HOL4: append_1_v =
  Closure (merge_env mlbasicsProg_env_8 init_env) «v1» (Fun «v2» (App ListAppend [Var (Short «v1»); Var (Short «v2»)])) -/
def append_1_v : v :=
  Closure (merge_env mlbasicsProg_env_8 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App ListAppend [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: mlbasicsProg_env_9 = write «@» append_1_v mlbasicsProg_env_8 -/
def mlbasicsProg_env_9 : sem_env v :=
  write (mlit "@") append_1_v mlbasicsProg_env_8
/- HOL4: eq_v =
  Closure (merge_env mlbasicsProg_env_9 init_env) «v1» (Fun «v2» (App Equality [Var (Short «v1»); Var (Short «v2»)])) -/
def eq_v : v :=
  Closure (merge_env mlbasicsProg_env_9 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Equality [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: mlbasicsProg_env_10 = write «=» eq_v mlbasicsProg_env_9 -/
def mlbasicsProg_env_10 : sem_env v :=
  write (mlit "=") eq_v mlbasicsProg_env_9
/- HOL4: not_v = Closure (merge_env mlbasicsProg_env_10 init_env) «v1» (App (Arith Not BoolT) [Var (Short «v1»)]) -/
def not_v : v :=
  Closure (merge_env mlbasicsProg_env_10 init_env) (mlit "v1") (ast.App (ast.Arith ast.Not BoolT) [ast.Var (Short (mlit "v1"))])
/- HOL4: mlbasicsProg_env_11 = write «not» not_v mlbasicsProg_env_10 -/
def mlbasicsProg_env_11 : sem_env v :=
  write (mlit "not") not_v mlbasicsProg_env_10
/- HOL4: neq_v =
  Closure (merge_env mlbasicsProg_env_11 init_env) «v1»
    (Fun «v2» (App (Arith Not BoolT) [App Equality [Var (Short «v1»); Var (Short «v2»)]])) -/
def neq_v : v :=
  Closure (merge_env mlbasicsProg_env_11 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Not BoolT) [ast.App Equality [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]]))
/- HOL4: mlbasicsProg_env_12 = write «<>» neq_v mlbasicsProg_env_11 -/
def mlbasicsProg_env_12 : sem_env v :=
  write (mlit "<>") neq_v mlbasicsProg_env_11
/- HOL4: strcat_1_v =
  Closure (merge_env mlbasicsProg_env_12 init_env) «v1»
    (Fun «v2» (App Opapp [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v1»)]; Var (Short «v2»)])) -/
def strcat_1_v : v :=
  Closure (merge_env mlbasicsProg_env_12 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "String") (Short (mlit "strcat"))), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]))
/- HOL4: mlbasicsProg_env_13 = write «^» strcat_1_v mlbasicsProg_env_12 -/
def mlbasicsProg_env_13 : sem_env v :=
  write (mlit "^") strcat_1_v mlbasicsProg_env_12
/- HOL4: compare_v =
  Closure (merge_env mlbasicsProg_env_13 init_env) «x» (Fun «y» (App PolyCompare [Var (Short «x»); Var (Short «y»)])) -/
def compare_v : v :=
  Closure (merge_env mlbasicsProg_env_13 init_env) (mlit "x") (ast.Fun (mlit "y") (ast.App PolyCompare [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: mlbasicsProg_env_14 = write «compare» compare_v mlbasicsProg_env_13 -/
def mlbasicsProg_env_14 : sem_env v :=
  write (mlit "compare") compare_v mlbasicsProg_env_13
/- HOL4: assign_v =
  Closure (merge_env mlbasicsProg_env_14 init_env) «x» (Fun «y» (App Opassign [Var (Short «x»); Var (Short «y»)])) -/
def assign_v : v :=
  Closure (merge_env mlbasicsProg_env_14 init_env) (mlit "x") (ast.Fun (mlit "y") (ast.App Opassign [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: mlbasicsProg_env_15 = write «:=» assign_v mlbasicsProg_env_14 -/
def mlbasicsProg_env_15 : sem_env v :=
  write (mlit ":=") assign_v mlbasicsProg_env_14
/- HOL4: deref_v = Closure (merge_env mlbasicsProg_env_15 init_env) «x» (App Opderef [Var (Short «x»)]) -/
def deref_v : v :=
  Closure (merge_env mlbasicsProg_env_15 init_env) (mlit "x") (ast.App Opderef [ast.Var (Short (mlit "x"))])
/- HOL4: mlbasicsProg_env_16 = write «!» deref_v mlbasicsProg_env_15 -/
def mlbasicsProg_env_16 : sem_env v :=
  write (mlit "!") deref_v mlbasicsProg_env_15
/- HOL4: bool_not_v =
  Closure (merge_env empty_env (merge_env mlbasicsProg_env_16 init_env)) «v1» (App (Arith Not BoolT) [Var (Short «v1»)]) -/
def bool_not_v : v :=
  Closure (merge_env empty_env (merge_env mlbasicsProg_env_16 init_env)) (mlit "v1") (ast.App (ast.Arith ast.Not BoolT) [ast.Var (Short (mlit "v1"))])
/- HOL4: mlbasicsProg_env_17 = write «not» bool_not_v empty_env -/
def mlbasicsProg_env_17 : sem_env v :=
  write (mlit "not") bool_not_v empty_env
/- HOL4: bool_eq_v =
  Closure (merge_env mlbasicsProg_env_17 (merge_env mlbasicsProg_env_16 init_env)) «v1»
    (Fun «v2» (App (Test Equal BoolT) [Var (Short «v1»); Var (Short «v2»)])) -/
def bool_eq_v : v :=
  Closure (merge_env mlbasicsProg_env_17 (merge_env mlbasicsProg_env_16 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test ast.Equal BoolT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: mlbasicsProg_env_18 = write «=» bool_eq_v mlbasicsProg_env_17 -/
def mlbasicsProg_env_18 : sem_env v :=
  write (mlit "=") bool_eq_v mlbasicsProg_env_17
/- HOL4: bool_tostring_v =
  Closure (merge_env mlbasicsProg_env_18 (merge_env mlbasicsProg_env_16 init_env)) «v1»
    (If (Var (Short «v1»)) (Lit (StrLit «True»)) (Lit (StrLit «False»))) -/
def bool_tostring_v : v :=
  Closure (merge_env mlbasicsProg_env_18 (merge_env mlbasicsProg_env_16 init_env)) (mlit "v1") (ast.If (ast.Var (Short (mlit "v1"))) (ast.Lit (ast.StrLit (mlit "True"))) (ast.Lit (ast.StrLit (mlit "False"))))
/- HOL4: mlbasicsProg_env_19 = write «toString» bool_tostring_v mlbasicsProg_env_18 -/
def mlbasicsProg_env_19 : sem_env v :=
  write (mlit "toString") bool_tostring_v mlbasicsProg_env_18
/- HOL4: bool_fromstring_v =
  Closure (merge_env mlbasicsProg_env_19 (merge_env mlbasicsProg_env_16 init_env)) «v1»
    (If (App (Test Equal StrT) [Var (Short «v1»); Lit (StrLit «True»)])
       (Con (SOME (Short «Some»)) [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])
       (If (App (Test Equal StrT) [Var (Short «v1»); Lit (StrLit «False»)])
          (Con (SOME (Short «Some»)) [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])
          (Con (SOME (Short «None»)) []))) -/
def bool_fromstring_v : v :=
  Closure (merge_env mlbasicsProg_env_19 (merge_env mlbasicsProg_env_16 init_env)) (mlit "v1") (ast.If (ast.App (ast.Test ast.Equal StrT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.StrLit (mlit "True"))]) (ast.Con (some (Short (mlit "Some"))) [ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]]) (ast.If (ast.App (ast.Test ast.Equal StrT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.StrLit (mlit "False"))]) (ast.Con (some (Short (mlit "Some"))) [ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]]) (ast.Con (some (Short (mlit "None"))) [])))
/- HOL4: mlbasicsProg_env_20 = write «fromString» bool_fromstring_v mlbasicsProg_env_19 -/
def mlbasicsProg_env_20 : sem_env v :=
  write (mlit "fromString") bool_fromstring_v mlbasicsProg_env_19
/- HOL4: bool_compare_v =
  Closure (merge_env mlbasicsProg_env_20 (merge_env mlbasicsProg_env_16 init_env)) «v1»
    (Fun «v2»
       (If (Var (Short «v1»)) (If (Var (Short «v2»)) (Con (SOME (Short «Equal»)) []) (Con (SOME (Short «Greater»)) []))
          (If (Var (Short «v2»)) (Con (SOME (Short «Less»)) []) (Con (SOME (Short «Equal»)) [])))) -/
def bool_compare_v : v :=
  Closure (merge_env mlbasicsProg_env_20 (merge_env mlbasicsProg_env_16 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.Var (Short (mlit "v1"))) (ast.If (ast.Var (Short (mlit "v2"))) (ast.Con (some (Short (mlit "Equal"))) []) (ast.Con (some (Short (mlit "Greater"))) [])) (ast.If (ast.Var (Short (mlit "v2"))) (ast.Con (some (Short (mlit "Less"))) []) (ast.Con (some (Short (mlit "Equal"))) []))))
/- HOL4: mlbasicsProg_env_21 = write «compare» bool_compare_v mlbasicsProg_env_20 -/
def mlbasicsProg_env_21 : sem_env v :=
  write (mlit "compare") bool_compare_v mlbasicsProg_env_20
/- HOL4: mlbasicsProg_env_22 = write_mod «Bool» mlbasicsProg_env_21 mlbasicsProg_env_16 -/
def mlbasicsProg_env_22 : sem_env v :=
  write_mod (mlit "Bool") mlbasicsProg_env_21 mlbasicsProg_env_16
/- HOL4: f_v =
  Closure (merge_env empty_env (merge_env mlbasicsProg_env_22 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Mat (Var (Short «v5»))
             [(Pcon NONE [Pvar «v2»; Pvar «v1»],
               Con NONE [App Opapp [Var (Short «v3»); Var (Short «v2»)]; App Opapp [Var (Short «v4»); Var (Short «v1»)]])]))) -/
def f_v : v :=
  Closure (merge_env empty_env (merge_env mlbasicsProg_env_22 init_env)) (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v1"))]])])))
/- HOL4: mlbasicsProg_env_23 = write «map» f_v empty_env -/
def mlbasicsProg_env_23 : sem_env v :=
  write (mlit "map") f_v empty_env
/- HOL4: pair_tostring_v =
  Closure (merge_env mlbasicsProg_env_23 (merge_env mlbasicsProg_env_22 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Mat (Var (Short «v5»))
             [(Pcon NONE [Pvar «v2»; Pvar «v1»],
               App Strcat
                 [Con (SOME (Short «::»))
                    [Lit (StrLit «(»);
                     Con (SOME (Short «::»))
                       [App Opapp [Var (Short «v3»); Var (Short «v2»)];
                        Con (SOME (Short «::»))
                          [Lit (StrLit «, »);
                           Con (SOME (Short «::»))
                             [App Opapp [Var (Short «v4»); Var (Short «v1»)];
                              Con (SOME (Short «::»)) [Lit (StrLit «)»); Con (SOME (Short «[]»)) []]]]]]])]))) -/
def pair_tostring_v : v :=
  Closure (merge_env mlbasicsProg_env_23 (merge_env mlbasicsProg_env_22 init_env)) (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Strcat [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "(")), ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit ", ")), ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit ")")), ast.Con (some (Short (mlit "[]"))) []]]]]]])])))
/- HOL4: mlbasicsProg_env_24 = write «toString» pair_tostring_v mlbasicsProg_env_23 -/
def mlbasicsProg_env_24 : sem_env v :=
  write (mlit "toString") pair_tostring_v mlbasicsProg_env_23
/- HOL4: pair_compare_v =
  Closure (merge_env mlbasicsProg_env_24 (merge_env mlbasicsProg_env_22 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Mat
                (App Opapp
                   [App Opapp [Var (Short «v1»); App Opapp [Var (Short «fst»); Var (Short «v3»)]];
                    App Opapp [Var (Short «fst»); Var (Short «v4»)]])
                [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
                 (Pcon (SOME (Short «Equal»)) [],
                  App Opapp
                    [App Opapp [Var (Short «v2»); App Opapp [Var (Short «snd»); Var (Short «v3»)]];
                     App Opapp [Var (Short «snd»); Var (Short «v4»)]]);
                 (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])])))) -/
def pair_compare_v : v :=
  Closure (merge_env mlbasicsProg_env_24 (merge_env mlbasicsProg_env_22 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Opapp [ast.Var (Short (mlit "fst")), ast.Var (Short (mlit "v3"))]], ast.App Opapp [ast.Var (Short (mlit "fst")), ast.Var (Short (mlit "v4"))]]) [(ast.Pcon (some (Short (mlit "Less"))) [],ast.Con (some (Short (mlit "Less"))) []), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.Var (Short (mlit "snd")), ast.Var (Short (mlit "v3"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.Var (Short (mlit "v4"))]]), (ast.Pcon (some (Short (mlit "Greater"))) [],ast.Con (some (Short (mlit "Greater"))) [])]))))
/- HOL4: mlbasicsProg_env_25 = write «compare» pair_compare_v mlbasicsProg_env_24 -/
def mlbasicsProg_env_25 : sem_env v :=
  write (mlit "compare") pair_compare_v mlbasicsProg_env_24
/- HOL4: mlbasicsProg_env_26 = write_mod «Pair» mlbasicsProg_env_25 mlbasicsProg_env_22 -/
def mlbasicsProg_env_26 : sem_env v :=
  write_mod (mlit "Pair") mlbasicsProg_env_25 mlbasicsProg_env_22
/- HOL4: mlbasicsProg_env_27 = write_cons «Fail» (LENGTH [Atapp [] (Short «string»)],ExnStamp 4) mlbasicsProg_env_26 -/
def mlbasicsProg_env_27 : sem_env v :=
  write_cons (mlit "Fail") (LENGTH [ast.Atapp [] (Short (mlit "string"))],ExnStamp 4) mlbasicsProg_env_26
/- HOL4: ∀ffi po.
    mlbasicsProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def mlbasicsProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 6, next_exn_stamp := 5, ptr_eq_oracle := x.2}

private structure TemporaryCode where
  temp_uminus_code : ast.exp
  temp_times_code : ast.exp
  temp_strcat_1_code : ast.exp
  temp_plus_code : ast.exp
  temp_pair_tostring_code : ast.exp
  temp_pair_compare_code : ast.exp
  temp_not_code : ast.exp
  temp_neq_code : ast.exp
  temp_mod_1_code : ast.exp
  temp_minus_code : ast.exp
  temp_lt_code : ast.exp
  temp_le_code : ast.exp
  temp_gt_code : ast.exp
  temp_ge_code : ast.exp
  temp_f_code : ast.exp
  temp_eq_code : ast.exp
  temp_div_1_code : ast.exp
  temp_bool_tostring_code : ast.exp
  temp_bool_not_code : ast.exp
  temp_bool_fromstring_code : ast.exp
  temp_bool_eq_code : ast.exp
  temp_bool_compare_code : ast.exp
  temp_append_1_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: mlbasicsProg$@temp____uminus_code____ : exp -/
def temp_uminus_code : ast.exp := temporaryCode.temp_uminus_code
/- HOL4: mlbasicsProg$@temp____times_code____ : exp -/
def temp_times_code : ast.exp := temporaryCode.temp_times_code
/- HOL4: mlbasicsProg$@temp____strcat_1_code____ : exp -/
def temp_strcat_1_code : ast.exp := temporaryCode.temp_strcat_1_code
/- HOL4: mlbasicsProg$@temp____plus_code____ : exp -/
def temp_plus_code : ast.exp := temporaryCode.temp_plus_code
/- HOL4: mlbasicsProg$@temp____pair_tostring_code____ : exp -/
def temp_pair_tostring_code : ast.exp := temporaryCode.temp_pair_tostring_code
/- HOL4: mlbasicsProg$@temp____pair_compare_code____ : exp -/
def temp_pair_compare_code : ast.exp := temporaryCode.temp_pair_compare_code
/- HOL4: mlbasicsProg$@temp____not_code____ : exp -/
def temp_not_code : ast.exp := temporaryCode.temp_not_code
/- HOL4: mlbasicsProg$@temp____neq_code____ : exp -/
def temp_neq_code : ast.exp := temporaryCode.temp_neq_code
/- HOL4: mlbasicsProg$@temp____mod_1_code____ : exp -/
def temp_mod_1_code : ast.exp := temporaryCode.temp_mod_1_code
/- HOL4: mlbasicsProg$@temp____minus_code____ : exp -/
def temp_minus_code : ast.exp := temporaryCode.temp_minus_code
/- HOL4: mlbasicsProg$@temp____lt_code____ : exp -/
def temp_lt_code : ast.exp := temporaryCode.temp_lt_code
/- HOL4: mlbasicsProg$@temp____le_code____ : exp -/
def temp_le_code : ast.exp := temporaryCode.temp_le_code
/- HOL4: mlbasicsProg$@temp____gt_code____ : exp -/
def temp_gt_code : ast.exp := temporaryCode.temp_gt_code
/- HOL4: mlbasicsProg$@temp____ge_code____ : exp -/
def temp_ge_code : ast.exp := temporaryCode.temp_ge_code
/- HOL4: mlbasicsProg$@temp____f_code____ : exp -/
def temp_f_code : ast.exp := temporaryCode.temp_f_code
/- HOL4: mlbasicsProg$@temp____eq_code____ : exp -/
def temp_eq_code : ast.exp := temporaryCode.temp_eq_code
/- HOL4: mlbasicsProg$@temp____div_1_code____ : exp -/
def temp_div_1_code : ast.exp := temporaryCode.temp_div_1_code
/- HOL4: mlbasicsProg$@temp____bool_tostring_code____ : exp -/
def temp_bool_tostring_code : ast.exp := temporaryCode.temp_bool_tostring_code
/- HOL4: mlbasicsProg$@temp____bool_not_code____ : exp -/
def temp_bool_not_code : ast.exp := temporaryCode.temp_bool_not_code
/- HOL4: mlbasicsProg$@temp____bool_fromstring_code____ : exp -/
def temp_bool_fromstring_code : ast.exp := temporaryCode.temp_bool_fromstring_code
/- HOL4: mlbasicsProg$@temp____bool_eq_code____ : exp -/
def temp_bool_eq_code : ast.exp := temporaryCode.temp_bool_eq_code
/- HOL4: mlbasicsProg$@temp____bool_compare_code____ : exp -/
def temp_bool_compare_code : ast.exp := temporaryCode.temp_bool_compare_code
/- HOL4: mlbasicsProg$@temp____append_1_code____ : exp -/
def temp_append_1_code : ast.exp := temporaryCode.temp_append_1_code


/- HOL4: !xv. app (p:'ffi ffi_proj) ^(fetch_v "op !" (get_ml_prog_state ())) [rv]
          (rv ~~> xv) (POSTv yv. cond (xv = yv) * rv ~~> xv) -/
theorem deref_spec (p : cfHeapsBase.ffi_proj φ) (rv : v) :
    ∀ xv, cfApp.app p deref_v [rv] (cfHeapsBase.REF rv xv)
      (cfHeapsBase.POSTv fun yv => set_sep.STAR (set_sep.cond (xv = yv)) (cfHeapsBase.REF rv xv)) := by
  intro xv
  rw [cfApp.app]
  exact Aux.M6PartA.deref p (merge_env mlbasicsProg_env_15 init_env) (mlit "x") rv xv

/- HOL4: !rv xv yv.
     app (p:'ffi ffi_proj) ^(fetch_v "op :=" (get_ml_prog_state ())) [rv; yv]
       (rv ~~> xv) (POSTv v. cond (UNIT_TYPE () v) * rv ~~> yv) -/
theorem assign_spec (p : cfHeapsBase.ffi_proj φ) :
    ∀ rv xv yv, cfApp.app p assign_v [rv, yv] (cfHeapsBase.REF rv xv)
      (cfHeapsBase.POSTv fun w => set_sep.STAR (set_sep.cond (UNIT_TYPE () w)) (cfHeapsBase.REF rv yv)) := by
  intro rv xv yv
  apply Aux.M6PartA.assign p (merge_env mlbasicsProg_env_14 init_env) (mlit "x") (mlit "y") _ rv xv yv
  intro h
  cases h

end mlbasicsProg
