import CakeML.Semantics.Ast
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Evaluate
import CakeML.Translator.MlTranslator
import CakeML.Prelude.BasisOperations

noncomputable section
open Classical
namespace std_prelude
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀n m k. EXP_AUX m n k = if n = 0 then k else EXP_AUX m (n − 1) (m * k) -/
def EXP_AUX (m : Nat) : Nat → Nat → Nat
  | 0, k => k
  | n+1, k => EXP_AUX m n (m*k)
/- HOL4: ∀v3. least_side v3 ⇔ IS_SOME (OWHILE (λv1. ¬v3 v1) (λv2. v2 + 1) 0) -/
def least_side (p : Nat → Prop) := IS_SOME (OWHILE (fun x => ¬p x) Nat.succ 0)
/- HOL4: (∀t_'a_v t_'b_v x. SUM_v t_'a_v t_'b_v (INL x) = Conv (SOME (TypeStamp «Inl» 4 0)) [t_'a_v x]) ∧
  ∀t_'a_v t_'b_v y. SUM_v t_'a_v t_'b_v (INR y) = Conv (SOME (TypeStamp «Inr» 4 1)) [t_'b_v y] -/
def SUM_v (a : α → v) (b : β → v) : Sum α β → v
  | .inl x => Conv (some (TypeStamp (mlit "Inl") 4 0)) [a x]
  | .inr y => Conv (some (TypeStamp (mlit "Inr") 4 1)) [b y]
/- HOL4: (∀a b x_1_x1_1_ v.
     SUM_TYPE a b (INL x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Inl» 4 0)) [v2_1] ∧ a x_1_x1_1_ v2_1) ∧
  ∀a b x_2_x2_1_ v.
    SUM_TYPE a b (INR x_2_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Inr» 4 1)) [v1_1] ∧ b x_2_x2_1_ v1_1 -/
def SUM_TYPE (a : α → v → Prop) (b : β → v → Prop) : Sum α β → v → Prop
  | .inl x, w => ∃ u, w = Conv (some (TypeStamp (mlit "Inl") 4 0)) [u] ∧ a x u
  | .inr y, w => ∃ u, w = Conv (some (TypeStamp (mlit "Inr") 4 1)) [u] ∧ b y u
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
/- HOL4: ORDERING_v Equal = Conv (SOME (TypeStamp «Equal» 3 1)) [] ∧
  ORDERING_v Greater = Conv (SOME (TypeStamp «Greater» 3 2)) [] ∧
  ORDERING_v Less = Conv (SOME (TypeStamp «Less» 3 0)) [] -/
def ORDERING_v : ordering → v
  | .LESS => Conv (some (TypeStamp (mlit "Less") 3 0)) []
  | .EQUAL => Conv (some (TypeStamp (mlit "Equal") 3 1)) []
  | .GREATER => Conv (some (TypeStamp (mlit "Greater") 3 2)) []
/- HOL4: (∀v. ORDERING_TYPE Less v ⇔ v = Conv (SOME (TypeStamp «Less» 3 0)) []) ∧
  (∀v. ORDERING_TYPE Equal v ⇔ v = Conv (SOME (TypeStamp «Equal» 3 1)) []) ∧
  ∀v. ORDERING_TYPE Greater v ⇔ v = Conv (SOME (TypeStamp «Greater» 3 2)) [] -/
def ORDERING_TYPE (o : ordering) (w : v) := w = ORDERING_v o
/- HOL4: (∀t_'a_v l. APP_LIST_v t_'a_v (List l) = Conv (SOME (TypeStamp «List» 5 0)) [LIST_v t_'a_v l]) ∧
  (∀t_'a_v a a0.
     APP_LIST_v t_'a_v (Append a a0) = Conv (SOME (TypeStamp «Append» 5 1)) [APP_LIST_v t_'a_v a; APP_LIST_v t_'a_v a0]) ∧
  ∀t_'a_v. APP_LIST_v t_'a_v Nil = Conv (SOME (TypeStamp «Nil» 5 2)) [] -/
def APP_LIST_v (a : α → v) : misc.app_list α → v
  | .List xs => Conv (some (TypeStamp (mlit "List") 5 0)) [LIST_v a xs]
  | .Append l r => Conv (some (TypeStamp (mlit "Append") 5 1)) [APP_LIST_v a l, APP_LIST_v a r]
  | .Nil => Conv (some (TypeStamp (mlit "Nil") 5 2)) []
/- HOL4: (∀a x_1_x1_1_ v.
     APP_LIST_TYPE a (List x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «List» 5 0)) [v3_1] ∧ LIST_TYPE a x_1_x1_1_ v3_1) ∧
  (∀a x_3_x2_1_ x_2_x2_2_ v.
     APP_LIST_TYPE a (Append x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Append» 5 1)) [v2_1; v2_2] ∧ APP_LIST_TYPE a x_3_x2_1_ v2_1 ∧
       APP_LIST_TYPE a x_2_x2_2_ v2_2) ∧ ∀a v. APP_LIST_TYPE a Nil v ⇔ v = Conv (SOME (TypeStamp «Nil» 5 2)) [] -/
def APP_LIST_TYPE (a : α → v → Prop) : misc.app_list α → v → Prop
  | .List xs, w => ∃ u, w = Conv (some (TypeStamp (mlit "List") 5 0)) [u] ∧ LIST_TYPE a xs u
  | .Append l r, w => ∃ u z, w = Conv (some (TypeStamp (mlit "Append") 5 1)) [u,z] ∧ APP_LIST_TYPE a l u ∧ APP_LIST_TYPE a r z
  | .Nil, w => w = Conv (some (TypeStamp (mlit "Nil") 5 2)) []
/- HOL4: std_prelude_env = write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def std_prelude_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: std_prelude_env_0 =
  write_cons «Greater» (0,TypeStamp «Greater» 3 2)
    (write_cons «Equal» (0,TypeStamp «Equal» 3 1) (write_cons «Less» (0,TypeStamp «Less» 3 0) std_prelude_env)) -/
def std_prelude_env_0 : sem_env v :=
  write_cons (mlit "Greater") (0,TypeStamp (mlit "Greater") 3 2) (write_cons (mlit "Equal") (0,TypeStamp (mlit "Equal") 3 1) (write_cons (mlit "Less") (0,TypeStamp (mlit "Less") 3 0) std_prelude_env))
/- HOL4: std_prelude_env_1 =
  write_cons «Inr» (1,TypeStamp «Inr» 4 1) (write_cons «Inl» (1,TypeStamp «Inl» 4 0) std_prelude_env_0) -/
def std_prelude_env_1 : sem_env v :=
  write_cons (mlit "Inr") (1,TypeStamp (mlit "Inr") 4 1) (write_cons (mlit "Inl") (1,TypeStamp (mlit "Inl") 4 0) std_prelude_env_0)
/- HOL4: std_prelude_env_2 =
  write_cons «Nil» (0,TypeStamp «Nil» 5 2)
    (write_cons «Append» (2,TypeStamp «Append» 5 1) (write_cons «List» (1,TypeStamp «List» 5 0) std_prelude_env_1)) -/
def std_prelude_env_2 : sem_env v :=
  write_cons (mlit "Nil") (0,TypeStamp (mlit "Nil") 5 2) (write_cons (mlit "Append") (2,TypeStamp (mlit "Append") 5 1) (write_cons (mlit "List") (1,TypeStamp (mlit "List") 5 0) std_prelude_env_1))
/- HOL4: fst_v =
  Closure (merge_env std_prelude_env_2 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def fst_v : v :=
  Closure (merge_env std_prelude_env_2 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])
/- HOL4: std_prelude_env_3 = write «fst» fst_v std_prelude_env_2 -/
def std_prelude_env_3 : sem_env v :=
  write (mlit "fst") fst_v std_prelude_env_2
/- HOL4: snd_v =
  Closure (merge_env std_prelude_env_3 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def snd_v : v :=
  Closure (merge_env std_prelude_env_3 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: std_prelude_env_4 = write «snd» snd_v std_prelude_env_3 -/
def std_prelude_env_4 : sem_env v :=
  write (mlit "snd") snd_v std_prelude_env_3
/- HOL4: curry_v =
  Closure (merge_env std_prelude_env_4 init_env) «v1»
    (Fun «v2» (Fun «v3» (App Opapp [Var (Short «v1»); Con NONE [Var (Short «v2»); Var (Short «v3»)]]))) -/
def curry_v : v :=
  Closure (merge_env std_prelude_env_4 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App Opapp [ast.Var (Short (mlit "v1")), ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]])))
/- HOL4: std_prelude_env_5 = write «curry» curry_v std_prelude_env_4 -/
def std_prelude_env_5 : sem_env v :=
  write (mlit "curry") curry_v std_prelude_env_4
/- HOL4: uncurry_v =
  Closure (merge_env std_prelude_env_5 init_env) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [Var (Short «v1»); App Opapp [Var (Short «fst»); Var (Short «v2»)]];
           App Opapp [Var (Short «snd»); Var (Short «v2»)]])) -/
def uncurry_v : v :=
  Closure (merge_env std_prelude_env_5 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Opapp [ast.Var (Short (mlit "fst")), ast.Var (Short (mlit "v2"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.Var (Short (mlit "v2"))]]))
/- HOL4: std_prelude_env_6 = write «uncurry» uncurry_v std_prelude_env_5 -/
def std_prelude_env_6 : sem_env v :=
  write (mlit "uncurry") uncurry_v std_prelude_env_5
/- HOL4: o_1_v =
  Closure (merge_env std_prelude_env_6 init_env) «v2»
    (Fun «v3» (Fun «v1» (App Opapp [Var (Short «v2»); App Opapp [Var (Short «v3»); Var (Short «v1»)]]))) -/
def o_1_v : v :=
  Closure (merge_env std_prelude_env_6 init_env) (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v1") (ast.App Opapp [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]])))
/- HOL4: std_prelude_env_7 = write «o» o_1_v std_prelude_env_6 -/
def std_prelude_env_7 : sem_env v :=
  write (mlit "o") o_1_v std_prelude_env_6
/- HOL4: i_v = Closure (merge_env std_prelude_env_7 init_env) «v1» (Var (Short «v1»)) -/
def i_v : v :=
  Closure (merge_env std_prelude_env_7 init_env) (mlit "v1") (ast.Var (Short (mlit "v1")))
/- HOL4: std_prelude_env_8 = write «id» i_v std_prelude_env_7 -/
def std_prelude_env_8 : sem_env v :=
  write (mlit "id") i_v std_prelude_env_7
/- HOL4: c_v =
  Closure (merge_env std_prelude_env_8 init_env) «v3_x_»
    (Fun «v2» (Fun «v1» (App Opapp [App Opapp [Var (Short «v3_x_»); Var (Short «v1»)]; Var (Short «v2»)]))) -/
def c_v : v :=
  Closure (merge_env std_prelude_env_8 init_env) (mlit "v3_x_") (ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v3_x_")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))])))
/- HOL4: std_prelude_env_9 = write «flip» c_v std_prelude_env_8 -/
def std_prelude_env_9 : sem_env v :=
  write (mlit "flip") c_v std_prelude_env_8
/- HOL4: k_v = Closure (merge_env std_prelude_env_9 init_env) «v2_x_» (Fun «v1» (Var (Short «v2_x_»))) -/
def k_v : v :=
  Closure (merge_env std_prelude_env_9 init_env) (mlit "v2_x_") (ast.Fun (mlit "v1") (ast.Var (Short (mlit "v2_x_"))))
/- HOL4: std_prelude_env_10 = write «const» k_v std_prelude_env_9 -/
def std_prelude_env_10 : sem_env v :=
  write (mlit "const") k_v std_prelude_env_9
/- HOL4: update_v =
  Closure (merge_env std_prelude_env_10 init_env) «v3»
    (Fun «v4»
       (Fun «v2»
          (Fun «v1»
             (If (App Equality [Var (Short «v3»); Var (Short «v1»)]) (Var (Short «v4»))
                (App Opapp [Var (Short «v2»); Var (Short «v1»)]))))) -/
def update_v : v :=
  Closure (merge_env std_prelude_env_10 init_env) (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.If (ast.App Equality [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]) (ast.Var (Short (mlit "v4"))) (ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))))
/- HOL4: std_prelude_env_11 = write «update» update_v std_prelude_env_10 -/
def std_prelude_env_11 : sem_env v :=
  write (mlit "update") update_v std_prelude_env_10
/- HOL4: exp_aux_v =
  Recclosure (merge_env std_prelude_env_11 init_env)
    [(«exp»,«v2»,
      Fun «v3»
        (Fun «v1»
           (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Var (Short «v1»))
              (App Opapp
                 [App Opapp
                    [App Opapp [Var (Short «exp»); Var (Short «v2»)];
                     App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                  App (Arith Mul IntT) [Var (Short «v2»); Var (Short «v1»)]]))))] «exp» -/
def exp_aux_v : v :=
  Recclosure (merge_env std_prelude_env_11 init_env) [((mlit "exp"),(mlit "v2"), ast.Fun (mlit "v3") (ast.Fun (mlit "v1") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v1"))) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "exp")), ast.Var (Short (mlit "v2"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]))))] (mlit "exp")
/- HOL4: std_prelude_env_12 = write «exp» exp_aux_v std_prelude_env_11 -/
def std_prelude_env_12 : sem_env v :=
  write (mlit "exp") exp_aux_v std_prelude_env_11
/- HOL4: exp_1_v =
  Closure (merge_env std_prelude_env_12 init_env) «v1»
    (Fun «v2»
       (App Opapp [App Opapp [App Opapp [Var (Short «exp»); Var (Short «v1»)]; Var (Short «v2»)]; Lit (IntLit 1)])) -/
def exp_1_v : v :=
  Closure (merge_env std_prelude_env_12 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "exp")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 1)]))
/- HOL4: std_prelude_env_13 = write «exp» exp_1_v std_prelude_env_12 -/
def std_prelude_env_13 : sem_env v :=
  write (mlit "exp") exp_1_v std_prelude_env_12
/- HOL4: min_v =
  Closure (merge_env std_prelude_env_13 init_env) «v1»
    (Fun «v2»
       (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v2»)]) (Var (Short «v1»)) (Var (Short «v2»)))) -/
def min_v : v :=
  Closure (merge_env std_prelude_env_13 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v1"))) (ast.Var (Short (mlit "v2")))))
/- HOL4: std_prelude_env_14 = write «min» min_v std_prelude_env_13 -/
def std_prelude_env_14 : sem_env v :=
  write (mlit "min") min_v std_prelude_env_13
/- HOL4: max_v =
  Closure (merge_env std_prelude_env_14 init_env) «v1»
    (Fun «v2»
       (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v2»)]) (Var (Short «v2»)) (Var (Short «v1»)))) -/
def max_v : v :=
  Closure (merge_env std_prelude_env_14 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v2"))) (ast.Var (Short (mlit "v1")))))
/- HOL4: std_prelude_env_15 = write «max» max_v std_prelude_env_14 -/
def std_prelude_env_15 : sem_env v :=
  write (mlit "max") max_v std_prelude_env_14
/- HOL4: even_v =
  Closure (merge_env std_prelude_env_15 init_env) «v1»
    (App (Test Equal IntT) [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]; Lit (IntLit 0)]) -/
def even_v : v :=
  Closure (merge_env std_prelude_env_15 init_env) (mlit "v1") (ast.App (ast.Test ast.Equal IntT) [ast.App (ast.Arith (ast.Mod RoundDown) IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 2)], ast.Lit (ast.IntLit 0)])
/- HOL4: std_prelude_env_16 = write «even» even_v std_prelude_env_15 -/
def std_prelude_env_16 : sem_env v :=
  write (mlit "even") even_v std_prelude_env_15
/- HOL4: odd_v =
  Closure (merge_env std_prelude_env_16 init_env) «v1»
    (App (Test (Compare Lt) IntT) [Lit (IntLit 0); App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]]) -/
def odd_v : v :=
  Closure (merge_env std_prelude_env_16 init_env) (mlit "v1") (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.App (ast.Arith (ast.Mod RoundDown) IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 2)]])
/- HOL4: std_prelude_env_17 = write «odd» odd_v std_prelude_env_16 -/
def std_prelude_env_17 : sem_env v :=
  write (mlit "odd") odd_v std_prelude_env_16
/- HOL4: funpow_v =
  Recclosure (merge_env std_prelude_env_17 init_env)
    [(«funpow»,«v1»,
      Fun «v2»
        (Fun «v3»
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Var (Short «v3»))
              (App Opapp
                 [App Opapp
                    [App Opapp [Var (Short «funpow»); Var (Short «v1»)];
                     App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                  App Opapp [Var (Short «v1»); Var (Short «v3»)]]))))] «funpow» -/
def funpow_v : v :=
  Recclosure (merge_env std_prelude_env_17 init_env) [((mlit "funpow"),(mlit "v1"), ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v3"))) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "funpow")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.App Opapp [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v3"))]]))))] (mlit "funpow")
/- HOL4: std_prelude_env_18 = write «funpow» funpow_v std_prelude_env_17 -/
def std_prelude_env_18 : sem_env v :=
  write (mlit "funpow") funpow_v std_prelude_env_17
/- HOL4: abs_diff_v =
  Closure (merge_env std_prelude_env_18 init_env) «v2»
    (Fun «v1»
       (If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Var (Short «v1»)])
          (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v2»)])
          (App (Arith Sub IntT) [Var (Short «v2»); Var (Short «v1»)]))) -/
def abs_diff_v : v :=
  Closure (merge_env std_prelude_env_18 init_env) (mlit "v2") (ast.Fun (mlit "v1") (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))
/- HOL4: std_prelude_env_19 = write «abs_diff» abs_diff_v std_prelude_env_18 -/
def std_prelude_env_19 : sem_env v :=
  write (mlit "abs_diff") abs_diff_v std_prelude_env_18
/- HOL4: pre_v =
  Closure (merge_env std_prelude_env_19 init_env) «v1»
    (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)])
       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»)))) -/
def pre_v : v :=
  Closure (merge_env std_prelude_env_19 init_env) (mlit "v1") (ast.Let (some (mlit "k")) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "k")), ast.Lit (ast.IntLit 0)]) (ast.Lit (ast.IntLit 0)) (ast.Var (Short (mlit "k")))))
/- HOL4: std_prelude_env_20 = write «pre» pre_v std_prelude_env_19 -/
def std_prelude_env_20 : sem_env v :=
  write (mlit "pre") pre_v std_prelude_env_19
/- HOL4: while_1_v =
  Recclosure (merge_env std_prelude_env_20 init_env)
    [(«while»,«v1»,
      Fun «v2»
        (Fun «v3»
           (If (App Opapp [Var (Short «v1»); Var (Short «v3»)])
              (App Opapp
                 [App Opapp [App Opapp [Var (Short «while»); Var (Short «v1»)]; Var (Short «v2»)];
                  App Opapp [Var (Short «v2»); Var (Short «v3»)]]) (Var (Short «v3»)))))] «while» -/
def while_1_v : v :=
  Recclosure (merge_env std_prelude_env_20 init_env) [((mlit "while"),(mlit "v1"), ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App Opapp [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v3"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "while")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]]) (ast.Var (Short (mlit "v3"))))))] (mlit "while")
/- HOL4: std_prelude_env_21 = write «while» while_1_v std_prelude_env_20 -/
def std_prelude_env_21 : sem_env v :=
  write (mlit "while") while_1_v std_prelude_env_20
/- HOL4: owhile_v =
  Recclosure (merge_env std_prelude_env_21 init_env)
    [(«owhile»,«v1»,
      Fun «v2»
        (Fun «v3»
           (If (App Opapp [Var (Short «v1»); Var (Short «v3»)])
              (App Opapp
                 [App Opapp [App Opapp [Var (Short «owhile»); Var (Short «v1»)]; Var (Short «v2»)];
                  App Opapp [Var (Short «v2»); Var (Short «v3»)]]) (Con (SOME (Short «Some»)) [Var (Short «v3»)]))))]
    «owhile» -/
def owhile_v : v :=
  Recclosure (merge_env std_prelude_env_21 init_env) [((mlit "owhile"),(mlit "v1"), ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App Opapp [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v3"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "owhile")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v3"))]))))] (mlit "owhile")
/- HOL4: std_prelude_env_22 = write «owhile» owhile_v std_prelude_env_21 -/
def std_prelude_env_22 : sem_env v :=
  write (mlit "owhile") owhile_v std_prelude_env_21
/- HOL4: least_v =
  Closure (merge_env std_prelude_env_22 init_env) «v3»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «while»); Fun «v1» (App (Arith Not BoolT) [App Opapp [Var (Short «v3»); Var (Short «v1»)]])];
           Fun «v2» (App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)])]; Lit (IntLit 0)]) -/
def least_v : v :=
  Closure (merge_env std_prelude_env_22 init_env) (mlit "v3") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "while")), ast.Fun (mlit "v1") (ast.App (ast.Arith ast.Not BoolT) [ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]])], ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)])], ast.Lit (ast.IntLit 0)])
/- HOL4: std_prelude_env_23 = write «least» least_v std_prelude_env_22 -/
def std_prelude_env_23 : sem_env v :=
  write (mlit "least") least_v std_prelude_env_22
/- HOL4: append_aux_v =
  Recclosure (merge_env empty_env (merge_env std_prelude_env_23 init_env))
    [(«append_aux»,«v4»,
      Fun «v5»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «List»)) [Pvar «v1»],App ListAppend [Var (Short «v1»); Var (Short «v5»)]);
            (Pcon (SOME (Short «Append»)) [Pvar «v3»; Pvar «v2»],
             App Opapp
               [App Opapp [Var (Short «append_aux»); Var (Short «v3»)];
                App Opapp [App Opapp [Var (Short «append_aux»); Var (Short «v2»)]; Var (Short «v5»)]]);
            (Pcon (SOME (Short «Nil»)) [],Var (Short «v5»))]))] «append_aux» -/
def append_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env std_prelude_env_23 init_env)) [((mlit "append_aux"),(mlit "v4"), ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "List"))) [ast.Pvar (mlit "v1")],ast.App ListAppend [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v5"))]), (ast.Pcon (some (Short (mlit "Append"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "append_aux")), ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "append_aux")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v5"))]]), (ast.Pcon (some (Short (mlit "Nil"))) [],ast.Var (Short (mlit "v5")))]))] (mlit "append_aux")
/- HOL4: std_prelude_env_24 = write «append_aux» append_aux_v empty_env -/
def std_prelude_env_24 : sem_env v :=
  write (mlit "append_aux") append_aux_v empty_env
/- HOL4: append_v =
  Closure (merge_env empty_env (merge_env std_prelude_env_24 (merge_env std_prelude_env_23 init_env))) «v1»
    (App Opapp [App Opapp [Var (Short «append_aux»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]) -/
def append_v : v :=
  Closure (merge_env empty_env (merge_env std_prelude_env_24 (merge_env std_prelude_env_23 init_env))) (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "append_aux")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "[]"))) []])
/- HOL4: std_prelude_env_25 = write «append» append_v empty_env -/
def std_prelude_env_25 : sem_env v :=
  write (mlit "append") append_v empty_env
/- HOL4: std_prelude_env_26 = merge_env std_prelude_env_25 std_prelude_env_23 -/
def std_prelude_env_26 : sem_env v :=
  merge_env std_prelude_env_25 std_prelude_env_23
/- HOL4: ∀ffi po.
    std_prelude_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def std_prelude_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    std_prelude_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def std_prelude_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 4, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    std_prelude_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def std_prelude_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 5, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    std_prelude_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def std_prelude_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 6, next_exn_stamp := 4, ptr_eq_oracle := x.2}

private structure TemporaryCode where
  temp_update_code : ast.exp
  temp_uncurry_code : ast.exp
  temp_snd_code : ast.exp
  temp_pre_code : ast.exp
  temp_odd_code : ast.exp
  temp_o_1_code : ast.exp
  temp_min_code : ast.exp
  temp_max_code : ast.exp
  temp_least_code : ast.exp
  temp_k_code : ast.exp
  temp_i_code : ast.exp
  temp_fst_code : ast.exp
  temp_exp_1_code : ast.exp
  temp_even_code : ast.exp
  temp_curry_code : ast.exp
  temp_c_code : ast.exp
  temp_append_code : ast.exp
  temp_abs_diff_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: std_prelude$@temp____update_code____ : exp -/
def temp_update_code : ast.exp := temporaryCode.temp_update_code
/- HOL4: std_prelude$@temp____uncurry_code____ : exp -/
def temp_uncurry_code : ast.exp := temporaryCode.temp_uncurry_code
/- HOL4: std_prelude$@temp____snd_code____ : exp -/
def temp_snd_code : ast.exp := temporaryCode.temp_snd_code
/- HOL4: std_prelude$@temp____pre_code____ : exp -/
def temp_pre_code : ast.exp := temporaryCode.temp_pre_code
/- HOL4: std_prelude$@temp____odd_code____ : exp -/
def temp_odd_code : ast.exp := temporaryCode.temp_odd_code
/- HOL4: std_prelude$@temp____o_1_code____ : exp -/
def temp_o_1_code : ast.exp := temporaryCode.temp_o_1_code
/- HOL4: std_prelude$@temp____min_code____ : exp -/
def temp_min_code : ast.exp := temporaryCode.temp_min_code
/- HOL4: std_prelude$@temp____max_code____ : exp -/
def temp_max_code : ast.exp := temporaryCode.temp_max_code
/- HOL4: std_prelude$@temp____least_code____ : exp -/
def temp_least_code : ast.exp := temporaryCode.temp_least_code
/- HOL4: std_prelude$@temp____k_code____ : exp -/
def temp_k_code : ast.exp := temporaryCode.temp_k_code
/- HOL4: std_prelude$@temp____i_code____ : exp -/
def temp_i_code : ast.exp := temporaryCode.temp_i_code
/- HOL4: std_prelude$@temp____fst_code____ : exp -/
def temp_fst_code : ast.exp := temporaryCode.temp_fst_code
/- HOL4: std_prelude$@temp____exp_1_code____ : exp -/
def temp_exp_1_code : ast.exp := temporaryCode.temp_exp_1_code
/- HOL4: std_prelude$@temp____even_code____ : exp -/
def temp_even_code : ast.exp := temporaryCode.temp_even_code
/- HOL4: std_prelude$@temp____curry_code____ : exp -/
def temp_curry_code : ast.exp := temporaryCode.temp_curry_code
/- HOL4: std_prelude$@temp____c_code____ : exp -/
def temp_c_code : ast.exp := temporaryCode.temp_c_code
/- HOL4: std_prelude$@temp____append_code____ : exp -/
def temp_append_code : ast.exp := temporaryCode.temp_append_code
/- HOL4: std_prelude$@temp____abs_diff_code____ : exp -/
def temp_abs_diff_code : ast.exp := temporaryCode.temp_abs_diff_code


/- HOL4: !g f x. (IS_SOME (OWHILE g f x)) =
            ?n. ~ g (FUNPOW f n x) /\ !m. m < n ==> g (FUNPOW f m x) -/
theorem IS_SOME_OWHILE_THM :
    ∀ (g : α → Prop) (f : α → α) x, IS_SOME (OWHILE g f x) ↔
      ∃ n, ¬ g (FUNPOW f n x) ∧ ∀ m, m < n → g (FUNPOW f m x) := by
  intro g f x
  simp only [OWHILE, OLEAST]
  split
  · next h =>
      simp only [Option.map_some, IS_SOME, true_iff]
      obtain ⟨n, hn⟩ := h
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases h : ∀ m, m < n → g (FUNPOW f m x)
        · exact ⟨n, hn, h⟩
        simp only [Classical.not_forall] at h
        obtain ⟨m, hm, hg⟩ := h
        exact ih m hm hg
  · next h =>
      exact ⟨fun e => False.elim e, fun ⟨n, hn, _⟩ => h ⟨n,hn⟩⟩

/- HOL4: !P. (!p g x. (p x ==> P p g (g x)) ==> P p g x) ==>
        !p g x. IS_SOME (OWHILE p g x) ==> P p g x -/
theorem WHILE_ind :
    ∀ P : (α → Prop) → (α → α) → α → Prop,
      (∀ p g x, (p x → P p g (g x)) → P p g x) →
      ∀ p g x, IS_SOME (OWHILE p g x) → P p g x := by
  intro P step p g x h
  obtain ⟨n, hn, ht⟩ := (IS_SOME_OWHILE_THM p g x).mp h
  clear h ht
  induction n generalizing x with
  | zero => exact step p g x fun hx => absurd hx hn
  | succ n ih => exact step p g x fun _ => ih (g x) hn

/- HOL4: ∀P. (∀p g x. (p x ⇒ P p g (g x)) ⇒ P p g x) ⇒ ∀p g x. IS_SOME (OWHILE p g x) ⇒ P p g x -/
theorem OWHILE_ind :
    ∀ P : (α → Prop) → (α → α) → α → Prop,
      (∀ p g x, (p x → P p g (g x)) → P p g x) →
      ∀ p g x, IS_SOME (OWHILE p g x) → P p g x := by
  exact WHILE_ind

/- HOL4: SUC = \x. x+1 -/
theorem SUC_LEMMA : Nat.succ = fun x => x + 1 := by
  rfl

/- HOL4: $LEAST P = WHILE (\x. ~(P x)) (\x. x + 1) 0 -/
theorem LEAST_LEMMA (P : Nat → Prop) :
    LEAST P = WHILE (fun x => ¬ P x) (fun x => x + 1) 0 := by
  by_cases h : ∃ n, P n
  · have hex : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
      obtain ⟨n, hn⟩ := h
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases hs : ∃ m, m < n ∧ P m
        · obtain ⟨m, hm, hp⟩ := hs
          exact ih m hm hp
        exact ⟨n, hn, fun m hm hp => hs ⟨m, hm, hp⟩⟩
    have spec : P (LEAST P) ∧ ∀ m, m < LEAST P → ¬P m := by
      rw [LEAST, if_pos h]
      exact Classical.epsilon_spec hex
    let rec loop (i : Nat) (hi : i ≤ LEAST P) :
        LEAST P = WHILE (fun x => ¬P x) (fun x => x+1) i := by
      unfold WHILE
      rw [(HOL.Aux.whileModel Nat).step]
      split
      · next hp =>
          have ne : i ≠ LEAST P := fun e => hp (e.symm ▸ spec.1)
          exact loop (i+1) (by omega)
      · next hp => exact Nat.le_antisymm (Nat.le_of_not_lt fun lt => hp (spec.2 i lt)) hi
    termination_by LEAST P - i
    exact loop 0 (Nat.zero_le _)
  · have e : P = fun _ => False := funext fun n => propext (iff_false_intro fun hp => h ⟨n,hp⟩)
    rw [e]
    simp only [not_false_eq_true]
    exact ((HOL.Aux.whileModel Nat).noExit rfl).symm

/- HOL4: !n m. FUNPOW (\x. x + 1) n m = n + m -/
theorem FUNPOW_LEMMA : ∀ n m : Nat, FUNPOW (fun x => x + 1) n m = n + m := by
  intro n m
  induction n generalizing m <;> simp [FUNPOW, *] <;> omega

end std_prelude
