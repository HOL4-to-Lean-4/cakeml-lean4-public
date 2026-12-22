-- Translation of CakeML `translator/other-examples/example_primality_testScript.sml` (milestone 7).
import CakeML.Basis.ListProg
import CakeML.Aux.M7PartB.Eval
import CakeML.Prelude.MillerRabin

noncomputable section
open Classical
namespace example_primality_test
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude
open extra_num prob_uniform expMod
open miller_rabin (factor_twos witness_tail witness miller_rabin_1)
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: ∀a0 a1 a2 a3.
    exp_mod_step_side a0 a1 a2 a3 ⇔
    (a2 = 0 ⇒ a2 ≠ 0) ∧
    ∀x2_n_.
      a2 = SUC x2_n_ ⇒
      (a1 = 0 ⇒ SUC x2_n_ ≠ 0) ∧
      ∀x1_n'_.
        a1 = SUC x1_n'_ ⇒
        (((T ∧ (¬EVEN (SUC x1_n'_) ⇒ SUC x2_n_ ≠ 0)) ∧
          exp_mod_step_side (a0 * a0 MOD SUC x2_n_) (SUC x1_n'_ DIV 2) (SUC x2_n_)
            (if EVEN (SUC x1_n'_) then a3 else a3 * a0 MOD SUC x2_n_)) ∧ T) ∧ SUC x2_n_ ≠ 0 -/
def exp_mod_step_side (a0 a1 a2 a3 : Nat) : Prop :=
  a2 ≠ 0 ∧
    (if _h : a1 = 0 then True
     else exp_mod_step_side (a0 * a0 % a2) (a1 / 2) a2 (if EVEN a1 then a3 else a3 * a0 % a2))
termination_by a1
decreasing_by omega
/- HOL4: ∀v1 v3 v2. exp_mod_binary_side v1 v3 v2 ⇔ exp_mod_step_side v1 v3 v2 1 -/
def exp_mod_binary_side (v1 v3 v2 : Nat) : Prop := exp_mod_step_side v1 v3 v2 1
/- HOL4: ∀a0 a1 a2.
    witness_tail_side a0 a1 a2 ⇔
    ∀x1_n_.
      a2 = SUC x1_n_ ⇒
      ((a1 * a1 MOD a0 = 1 ⇒ a1 ≠ 1 ⇒ 1 ≤ a0) ∧
       (a1 * a1 MOD a0 ≠ 1 ⇒ (T ∧ witness_tail_side a0 (a1 * a1 MOD a0) (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_)) ∧ a0 ≠ 0 -/
def witness_tail_side (a0 : Nat) : Nat → Nat → Prop
  | _, 0 => True
  | a1, r + 1 =>
    ((a1 * a1 % a0 = 1 → a1 ≠ 1 → 1 ≤ a0) ∧
      (a1 * a1 % a0 ≠ 1 → True ∧ witness_tail_side a0 (a1 * a1 % a0) r)) ∧ a0 ≠ 0
/- HOL4: ∀v5 v4.
    witness_side v5 v4 ⇔
    1 ≤ v5 ∧
    ∀v2 v1.
      factor_twos (v5 − 1) = (v2,v1) ⇒ witness_tail_side v5 (exp_mod_binary v4 v1 v5) v2 ∧ exp_mod_binary_side v4 v1 v5 -/
def witness_side (v5 v4 : Nat) : Prop :=
  1 ≤ v5 ∧
    ∀ v2 v1, factor_twos (v5 - 1) = (v2, v1) →
      witness_tail_side v5 (exp_mod_binary v4 v1 v5) v2 ∧ exp_mod_binary_side v4 v1 v5
/- HOL4: ∀a0 a1 a2.
    prob_uniform_cut_side a0 a1 a2 ⇔
    ((a0 = 0 ⇒ a1 = 0 ⇒ F) ∧
     ∀x4_n_.
       a0 = SUC x4_n_ ⇒
       (a1 = 0 ⇒ F) ∧
       ∀x3_n'_.
         a1 = SUC x3_n'_ ⇒
         1 ≤ SUC x3_n'_ ∧
         ∀x2_v2_ x1_v1_.
           prob_unif (SUC x3_n'_ − 1) a2 = (x2_v2_,x1_v1_) ⇒
           1 ≤ SUC x3_n'_ ∧
           (¬(x2_v2_ < (SUC x3_n'_ − 1) + 1) ⇒
            ((T ∧ prob_uniform_cut_side (SUC x4_n_ − 1) ((SUC x3_n'_ − 1) + 1) x1_v1_) ∧ 1 ≤ SUC x4_n_) ∧ 1 ≤ SUC x3_n'_)) ∧
    ((∃x5_n_. a0 = 0 ∧ a1 = SUC x5_n_) ∨ ∃x7_n'_ x6_t_. a0 = SUC x6_t_ ∧ a1 = SUC x7_n'_) -/
def prob_uniform_cut_side : Nat → Nat → (Nat → Prop) → Prop
  | _, 0, _ => False
  | 0, _ + 1, _ => True
  | t + 1, n + 1, a2 =>
    ∀ v2 v1, prob_unif n a2 = (v2, v1) → ¬ (v2 < n + 1) → True ∧ prob_uniform_cut_side t (n + 1) v1
/- HOL4: ∀v4 v5.
    miller_rabin_1_side v4 v5 ⇔
    v4 ≠ 2 ∧ v4 ≠ 1 ∧ ¬EVEN v4 ⇒
    ((prob_uniform_cut_side (2 * log2 (v4 − 1)) (v4 − 2) v5 ∧ 2 ≤ v4) ∧ 1 ≤ v4) ∧
    ∀v2 v1. prob_uniform_cut (2 * log2 (v4 − 1)) (v4 − 2) v5 = (v2,v1) ⇒ witness_side v4 (v2 + 2) -/
def miller_rabin_1_side (v4 : Nat) (v5 : Nat → Prop) : Prop :=
  v4 ≠ 2 ∧ v4 ≠ 1 ∧ ¬ EVEN v4 →
    ((prob_uniform_cut_side (2 * log2 (v4 - 1)) (v4 - 2) v5 ∧ 2 ≤ v4) ∧ 1 ≤ v4) ∧
    ∀ v2 v1, prob_uniform_cut (2 * log2 (v4 - 1)) (v4 - 2) v5 = (v2, v1) → witness_side v4 (v2 + 2)
/- HOL4: ∀v1 v2. miller_rabin_side v1 v2 ⇔ ∀x. miller_rabin_1_side v1 x (the bound variable is a generated name) -/
def miller_rabin_side (v1 _v2 : Nat) : Prop := ∀ x, miller_rabin_1_side v1 x
/- HOL4: even_1_v =
  Closure (merge_env ListProg_env_81 init_env) «v1»
    (App (Test Equal IntT) [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]; Lit (IntLit 0)]) -/
def even_1_v : v :=
  Closure (merge_env ListProg_env_81 init_env) (mlit "v1") (ast.App (ast.Test ast.Equal ast.IntT) [ast.App (ast.Arith (ast.Mod ast.RoundDown) ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 2)], ast.Lit (ast.IntLit 0)])
/- HOL4: example_primality_test_env = write «even_1» even_1_v ListProg_env_81 -/
def example_primality_test_env : sem_env v :=
  write (mlit "even_1") even_1_v ListProg_env_81
/- HOL4: unit_v =
  Closure (merge_env example_primality_test_env init_env) «v2»
    (Fun «v1» (Con NONE [Var (Short «v2»); Var (Short «v1»)])) -/
def unit_v : v :=
  Closure (merge_env example_primality_test_env init_env) (mlit "v2") (ast.Fun (mlit "v1") (ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))
/- HOL4: example_primality_test_env_0 = write «unit» unit_v example_primality_test_env -/
def example_primality_test_env_0 : sem_env v :=
  write (mlit "unit") unit_v example_primality_test_env
/- HOL4: bind_v =
  Closure (merge_env example_primality_test_env_0 init_env) «v4»
    (Fun «v3»
       (Fun «v5»
          (Mat (App Opapp [Var (Short «v4»); Var (Short «v5»)])
             [(Pcon NONE [Pvar «v2»; Pvar «v1»],
               App Opapp [App Opapp [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])]))) -/
def bind_v : v :=
  Closure (merge_env example_primality_test_env_0 init_env) (mlit "v4") (ast.Fun (mlit "v3") (ast.Fun (mlit "v5") (ast.Mat (ast.App ast.Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v5"))]) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])])))
/- HOL4: example_primality_test_env_1 = write «bind» bind_v example_primality_test_env_0 -/
def example_primality_test_env_1 : sem_env v :=
  write (mlit "bind") bind_v example_primality_test_env_0
/- HOL4: prob_while_cut_v =
  Recclosure (merge_env example_primality_test_env_1 init_env)
    [(«prob_while_cut»,«v4»,
      Fun «v3»
        (Fun «v5»
           (Fun «v2»
              (If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 0)])
                 (App Opapp [Var (Short «unit»); Var (Short «v2»)])
                 (If (App Opapp [Var (Short «v4»); Var (Short «v2»)])
                    (App Opapp
                       [App Opapp [Var (Short «bind»); App Opapp [Var (Short «v3»); Var (Short «v2»)]];
                        Fun «v1»
                          (App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «prob_while_cut»); Var (Short «v4»)]; Var (Short «v3»)];
                                 App (Arith Sub IntT) [Var (Short «v5»); Lit (IntLit 1)]]; Var (Short «v1»)])])
                    (App Opapp [Var (Short «unit»); Var (Short «v2»)]))))))] «prob_while_cut» -/
def prob_while_cut_v : v :=
  Recclosure (merge_env example_primality_test_env_1 init_env) [((mlit "prob_while_cut"), (mlit "v4"), ast.Fun (mlit "v3") (ast.Fun (mlit "v5") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 0)]) (ast.App ast.Opapp [ast.Var (Short (mlit "unit")), ast.Var (Short (mlit "v2"))]) (ast.If (ast.App ast.Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "bind")), ast.App ast.Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]], ast.Fun (mlit "v1") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "prob_while_cut")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v1"))])]) (ast.App ast.Opapp [ast.Var (Short (mlit "unit")), ast.Var (Short (mlit "v2"))]))))))] (mlit "prob_while_cut")
/- HOL4: example_primality_test_env_2 = write «prob_while_cut» prob_while_cut_v example_primality_test_env_1 -/
def example_primality_test_env_2 : sem_env v :=
  write (mlit "prob_while_cut") prob_while_cut_v example_primality_test_env_1
/- HOL4: k_v = Closure (merge_env example_primality_test_env_2 init_env) «v2_x_» (Fun «v1» (Var (Short «v2_x_»))) -/
def k_v : v :=
  Closure (merge_env example_primality_test_env_2 init_env) (mlit "v2_x_") (ast.Fun (mlit "v1") (ast.Var (Short (mlit "v2_x_"))))
/- HOL4: example_primality_test_env_3 = write «k» k_v example_primality_test_env_2 -/
def example_primality_test_env_3 : sem_env v :=
  write (mlit "k") k_v example_primality_test_env_2
/- HOL4: i_v = Closure (merge_env example_primality_test_env_3 init_env) «v1» (Var (Short «v1»)) -/
def i_v : v :=
  Closure (merge_env example_primality_test_env_3 init_env) (mlit "v1") (ast.Var (Short (mlit "v1")))
/- HOL4: example_primality_test_env_4 = write «i» i_v example_primality_test_env_3 -/
def example_primality_test_env_4 : sem_env v :=
  write (mlit "i") i_v example_primality_test_env_3
/- HOL4: many_v =
  Closure (merge_env example_primality_test_env_4 init_env) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp
                [App Opapp [Var (Short «prob_while_cut»); Var (Short «i»)];
                 App Opapp [Var (Short «k»); Var (Short «v1»)]]; Var (Short «v2»)];
           App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])) -/
def many_v : v :=
  Closure (merge_env example_primality_test_env_4 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "prob_while_cut")), ast.Var (Short (mlit "i"))], ast.App ast.Opapp [ast.Var (Short (mlit "k")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v2"))], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]]))
/- HOL4: example_primality_test_env_5 = write «many» many_v example_primality_test_env_4 -/
def example_primality_test_env_5 : sem_env v :=
  write (mlit "many") many_v example_primality_test_env_4
/- HOL4: log2_v =
  Recclosure (merge_env example_primality_test_env_5 init_env)
    [(«log2»,«v1»,
      If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Lit (IntLit 0))
        (App (Arith Add IntT)
           [App Opapp [Var (Short «log2»); App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]];
            Lit (IntLit 1)]))] «log2» -/
def log2_v : v :=
  Recclosure (merge_env example_primality_test_env_5 init_env) [((mlit "log2"), (mlit "v1"), ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]) (ast.Lit (ast.IntLit 0)) (ast.App (ast.Arith ast.Add ast.IntT) [ast.App ast.Opapp [ast.Var (Short (mlit "log2")), ast.App (ast.Arith (ast.Div ast.RoundDown) ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 2)]], ast.Lit (ast.IntLit 1)]))] (mlit "log2")
/- HOL4: example_primality_test_env_6 = write «log2» log2_v example_primality_test_env_5 -/
def example_primality_test_env_6 : sem_env v :=
  write (mlit "log2") log2_v example_primality_test_env_5
/- HOL4: factor_twos_v =
  Recclosure (merge_env example_primality_test_env_6 init_env)
    [(«factor_twos»,«v4»,
      If
        (Log Andalso (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Var (Short «v4»)])
           (App Opapp [Var (Short «even_1»); Var (Short «v4»)]))
        (Let (SOME «v3»)
           (App Opapp [Var (Short «factor_twos»); App (Arith (Div RoundDown) IntT) [Var (Short «v4»); Lit (IntLit 2)]])
           (Mat (Var (Short «v3»))
              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                Con NONE [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]; Var (Short «v1»)])]))
        (Con NONE [Lit (IntLit 0); Var (Short «v4»)]))] «factor_twos» -/
def factor_twos_v : v :=
  Recclosure (merge_env example_primality_test_env_6 init_env) [((mlit "factor_twos"), (mlit "v4"), ast.If (ast.Log ast.Andalso (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v4"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "even_1")), ast.Var (Short (mlit "v4"))])) (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "factor_twos")), ast.App (ast.Arith (ast.Div ast.RoundDown) ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 2)]]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v1"))])])) (ast.Con none [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v4"))]))] (mlit "factor_twos")
/- HOL4: example_primality_test_env_7 = write «factor_twos» factor_twos_v example_primality_test_env_6 -/
def example_primality_test_env_7 : sem_env v :=
  write (mlit "factor_twos") factor_twos_v example_primality_test_env_6
/- HOL4: exp_mod_step_v =
  Recclosure (merge_env example_primality_test_env_7 init_env)
    [(«exp_mod_step»,«v2»,
      Fun «v4»
        (Fun «v3»
           (Fun «v1»
              (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
                 (App (Arith (Mod RoundDown) IntT)
                    [App (Arith Mul IntT)
                       [Var (Short «v1»); App Opapp [App Opapp [Var (Short «exp»); Var (Short «v2»)]; Var (Short «v4»)]];
                     Var (Short «v3»)])
                 (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)])
                    (App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Var (Short «v3»)])
                    (App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp
                                [Var (Short «exp_mod_step»);
                                 App (Arith (Mod RoundDown) IntT)
                                   [App (Arith Mul IntT) [Var (Short «v2»); Var (Short «v2»)]; Var (Short «v3»)]];
                              App (Arith (Div RoundDown) IntT) [Var (Short «v4»); Lit (IntLit 2)]]; Var (Short «v3»)];
                        If (App Opapp [Var (Short «even_1»); Var (Short «v4»)]) (Var (Short «v1»))
                          (App (Arith (Mod RoundDown) IntT)
                             [App (Arith Mul IntT) [Var (Short «v1»); Var (Short «v2»)]; Var (Short «v3»)])]))))))]
    «exp_mod_step» -/
def exp_mod_step_v : v :=
  Recclosure (merge_env example_primality_test_env_7 init_env) [((mlit "exp_mod_step"), (mlit "v2"), ast.Fun (mlit "v4") (ast.Fun (mlit "v3") (ast.Fun (mlit "v1") (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Arith (ast.Mod ast.RoundDown) ast.IntT) [ast.App (ast.Arith ast.Mul ast.IntT) [ast.Var (Short (mlit "v1")), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "exp")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v4"))]], ast.Var (Short (mlit "v3"))]) (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Arith (ast.Mod ast.RoundDown) ast.IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v3"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "exp_mod_step")), ast.App (ast.Arith (ast.Mod ast.RoundDown) ast.IntT) [ast.App (ast.Arith ast.Mul ast.IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))]], ast.App (ast.Arith (ast.Div ast.RoundDown) ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 2)]], ast.Var (Short (mlit "v3"))], ast.If (ast.App ast.Opapp [ast.Var (Short (mlit "even_1")), ast.Var (Short (mlit "v4"))]) (ast.Var (Short (mlit "v1"))) (ast.App (ast.Arith (ast.Mod ast.RoundDown) ast.IntT) [ast.App (ast.Arith ast.Mul ast.IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))])]))))))] (mlit "exp_mod_step")
/- HOL4: example_primality_test_env_8 = write «exp_mod_step» exp_mod_step_v example_primality_test_env_7 -/
def example_primality_test_env_8 : sem_env v :=
  write (mlit "exp_mod_step") exp_mod_step_v example_primality_test_env_7
/- HOL4: exp_mod_binary_v =
  Closure (merge_env example_primality_test_env_8 init_env) «v1»
    (Fun «v3»
       (Fun «v2»
          (App Opapp
             [App Opapp
                [App Opapp [App Opapp [Var (Short «exp_mod_step»); Var (Short «v1»)]; Var (Short «v3»)];
                 Var (Short «v2»)]; Lit (IntLit 1)]))) -/
def exp_mod_binary_v : v :=
  Closure (merge_env example_primality_test_env_8 init_env) (mlit "v1") (ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "exp_mod_step")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 1)])))
/- HOL4: example_primality_test_env_9 = write «exp_mod_binary» exp_mod_binary_v example_primality_test_env_8 -/
def example_primality_test_env_9 : sem_env v :=
  write (mlit "exp_mod_binary") exp_mod_binary_v example_primality_test_env_8
/- HOL4: witness_tail_v =
  Recclosure (merge_env example_primality_test_env_9 init_env)
    [(«witness_tail»,«v3»,
      Fun «v2»
        (Fun «v4»
           (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)])
              (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)]])
              (Let (SOME «v1»)
                 (App (Arith (Mod RoundDown) IntT)
                    [App (Arith Mul IntT) [Var (Short «v2»); Var (Short «v2»)]; Var (Short «v3»)])
                 (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 1)])
                    (Log Andalso (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)]])
                       (App (Arith Not BoolT)
                          [App (Test Equal IntT)
                             [Var (Short «v2»); App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]]]))
                    (App Opapp
                       [App Opapp [App Opapp [Var (Short «witness_tail»); Var (Short «v3»)]; Var (Short «v1»)];
                        App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]]))))))] «witness_tail» -/
def witness_tail_v : v :=
  Recclosure (merge_env example_primality_test_env_9 init_env) [((mlit "witness_tail"), (mlit "v3"), ast.Fun (mlit "v2") (ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Arith ast.Not ast.BoolT) [ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]]) (ast.Let (some (mlit "v1")) (ast.App (ast.Arith (ast.Mod ast.RoundDown) ast.IntT) [ast.App (ast.Arith ast.Mul ast.IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))]) (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]) (ast.Log ast.Andalso (ast.App (ast.Arith ast.Not ast.BoolT) [ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]]) (ast.App (ast.Arith ast.Not ast.BoolT) [ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v2")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]]])) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "witness_tail")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]))))))] (mlit "witness_tail")
/- HOL4: example_primality_test_env_10 = write «witness_tail» witness_tail_v example_primality_test_env_9 -/
def example_primality_test_env_10 : sem_env v :=
  write (mlit "witness_tail") witness_tail_v example_primality_test_env_9
/- HOL4: witness_v =
  Closure (merge_env example_primality_test_env_10 init_env) «v5»
    (Fun «v4»
       (Let (SOME «v3») (App Opapp [Var (Short «factor_twos»); App (Arith Sub IntT) [Var (Short «v5»); Lit (IntLit 1)]])
          (Mat (Var (Short «v3»))
             [(Pcon NONE [Pvar «v2»; Pvar «v1»],
               App Opapp
                 [App Opapp
                    [App Opapp [Var (Short «witness_tail»); Var (Short «v5»)];
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «exp_mod_binary»); Var (Short «v4»)]; Var (Short «v1»)];
                        Var (Short «v5»)]]; Var (Short «v2»)])]))) -/
def witness_v : v :=
  Closure (merge_env example_primality_test_env_10 init_env) (mlit "v5") (ast.Fun (mlit "v4") (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "factor_twos")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 1)]]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "witness_tail")), ast.Var (Short (mlit "v5"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "exp_mod_binary")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v5"))]], ast.Var (Short (mlit "v2"))])])))
/- HOL4: example_primality_test_env_11 = write «witness» witness_v example_primality_test_env_10 -/
def example_primality_test_env_11 : sem_env v :=
  write (mlit "witness") witness_v example_primality_test_env_10
/- HOL4: shd_v = Closure (merge_env example_primality_test_env_11 init_env) «v1» (App Opapp [Var (Short «v1»); Lit (IntLit 0)]) -/
def shd_v : v :=
  Closure (merge_env example_primality_test_env_11 init_env) (mlit "v1") (ast.App ast.Opapp [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)])
/- HOL4: example_primality_test_env_12 = write «shd» shd_v example_primality_test_env_11 -/
def example_primality_test_env_12 : sem_env v :=
  write (mlit "shd") shd_v example_primality_test_env_11
/- HOL4: stl_v =
  Closure (merge_env example_primality_test_env_12 init_env) «v1»
    (Fun «v2» (App Opapp [Var (Short «v1»); App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]])) -/
def stl_v : v :=
  Closure (merge_env example_primality_test_env_12 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.Var (Short (mlit "v1")), ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]]))
/- HOL4: example_primality_test_env_13 = write «stl» stl_v example_primality_test_env_12 -/
def example_primality_test_env_13 : sem_env v :=
  write (mlit "stl") stl_v example_primality_test_env_12
/- HOL4: prob_unif_v =
  Recclosure (merge_env example_primality_test_env_13 init_env)
    [(«prob_unif»,«v4»,
      Fun «v5»
        (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Con NONE [Lit (IntLit 0); Var (Short «v5»)])
           (Let (SOME «v3»)
              (App Opapp
                 [App Opapp
                    [Var (Short «prob_unif»); App (Arith (Div RoundDown) IntT) [Var (Short «v4»); Lit (IntLit 2)]];
                  Var (Short «v5»)])
              (Mat (Var (Short «v3»))
                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                   Con NONE
                     [If (App Opapp [Var (Short «shd»); Var (Short «v1»)])
                        (App (Arith Add IntT) [App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v2»)]; Lit (IntLit 1)])
                        (App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v2»)]);
                      App Opapp [Var (Short «stl»); Var (Short «v1»)]])]))))] «prob_unif» -/
def prob_unif_v : v :=
  Recclosure (merge_env example_primality_test_env_13 init_env) [((mlit "prob_unif"), (mlit "v4"), ast.Fun (mlit "v5") (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.Con none [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v5"))]) (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "prob_unif")), ast.App (ast.Arith (ast.Div ast.RoundDown) ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 2)]], ast.Var (Short (mlit "v5"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.If (ast.App ast.Opapp [ast.Var (Short (mlit "shd")), ast.Var (Short (mlit "v1"))]) (ast.App (ast.Arith ast.Add ast.IntT) [ast.App (ast.Arith ast.Mul ast.IntT) [ast.Lit (ast.IntLit 2), ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 1)]) (ast.App (ast.Arith ast.Mul ast.IntT) [ast.Lit (ast.IntLit 2), ast.Var (Short (mlit "v2"))]), ast.App ast.Opapp [ast.Var (Short (mlit "stl")), ast.Var (Short (mlit "v1"))]])]))))] (mlit "prob_unif")
/- HOL4: example_primality_test_env_14 = write «prob_unif» prob_unif_v example_primality_test_env_13 -/
def example_primality_test_env_14 : sem_env v :=
  write (mlit "prob_unif") prob_unif_v example_primality_test_env_13
/- HOL4: prob_uniform_cut_v =
  Recclosure (merge_env example_primality_test_env_14 init_env)
    [(«prob_uniform_cut»,«v0»,
      Fun «v»
        (Fun «v4»
           (If (App (Test Equal IntT) [Var (Short «v0»); Lit (IntLit 0)])
              (If (App (Test Equal IntT) [Var (Short «v»); Lit (IntLit 0)]) (Raise (Con (SOME (Short «Bind»)) []))
                 (Con NONE [Lit (IntLit 0); Var (Short «v4»)]))
              (If (App (Test Equal IntT) [Var (Short «v»); Lit (IntLit 0)]) (Raise (Con (SOME (Short «Bind»)) []))
                 (Let (SOME «v3»)
                    (App Opapp
                       [App Opapp [Var (Short «prob_unif»); App (Arith Sub IntT) [Var (Short «v»); Lit (IntLit 1)]];
                        Var (Short «v4»)])
                    (Mat (Var (Short «v3»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Var (Short «v»)])
                           (Con NONE [Var (Short «v2»); Var (Short «v1»)])
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «prob_uniform_cut»);
                                     App (Arith Sub IntT) [Var (Short «v0»); Lit (IntLit 1)]]; Var (Short «v»)];
                               Var (Short «v1»)]))]))))))] «prob_uniform_cut» -/
def prob_uniform_cut_v : v :=
  Recclosure (merge_env example_primality_test_env_14 init_env) [((mlit "prob_uniform_cut"), (mlit "v0"), ast.Fun (mlit "v") (ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v0")), ast.Lit (ast.IntLit 0)]) (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v")), ast.Lit (ast.IntLit 0)]) (ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])) (ast.Con none [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v4"))])) (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v")), ast.Lit (ast.IntLit 0)]) (ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])) (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "prob_unif")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v4"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v"))]) (ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "prob_uniform_cut")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v0")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v"))], ast.Var (Short (mlit "v1"))]))]))))))] (mlit "prob_uniform_cut")
/- HOL4: example_primality_test_env_15 = write «prob_uniform_cut» prob_uniform_cut_v example_primality_test_env_14 -/
def example_primality_test_env_15 : sem_env v :=
  write (mlit "prob_uniform_cut") prob_uniform_cut_v example_primality_test_env_14
/- HOL4: miller_rabin_1_v =
  Closure (merge_env example_primality_test_env_15 init_env) «v4»
    (Fun «v5»
       (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 2)])
          (Con NONE [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v5»)])
          (If
             (Log Orelse (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 1)])
                (App Opapp [Var (Short «even_1»); Var (Short «v4»)]))
             (Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v5»)])
             (Let (SOME «v3»)
                (App Opapp
                   [App Opapp
                      [App Opapp
                         [Var (Short «prob_uniform_cut»);
                          App (Arith Mul IntT)
                            [Lit (IntLit 2);
                             App Opapp [Var (Short «log2»); App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]]]];
                       App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 2)]]; Var (Short «v5»)])
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con NONE
                       [App (Arith Not BoolT)
                          [App Opapp
                             [App Opapp [Var (Short «witness»); Var (Short «v4»)];
                              App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 2)]]]; Var (Short «v1»)])]))))) -/
def miller_rabin_1_v : v :=
  Closure (merge_env example_primality_test_env_15 init_env) (mlit "v4") (ast.Fun (mlit "v5") (ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 2)]) (ast.Con none [ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v5"))]) (ast.If (ast.Log ast.Orelse (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.Var (Short (mlit "even_1")), ast.Var (Short (mlit "v4"))])) (ast.Con none [ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v5"))]) (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "prob_uniform_cut")), ast.App (ast.Arith ast.Mul ast.IntT) [ast.Lit (ast.IntLit 2), ast.App ast.Opapp [ast.Var (Short (mlit "log2")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]]], ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 2)]], ast.Var (Short (mlit "v5"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.App (ast.Arith ast.Not ast.BoolT) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "witness")), ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 2)]]], ast.Var (Short (mlit "v1"))])])))))
/- HOL4: example_primality_test_env_16 = write «miller_rabin_1» miller_rabin_1_v example_primality_test_env_15 -/
def example_primality_test_env_16 : sem_env v :=
  write (mlit "miller_rabin_1") miller_rabin_1_v example_primality_test_env_15
/- HOL4: miller_rabin_v =
  Closure (merge_env example_primality_test_env_16 init_env) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [Var (Short «many»); App Opapp [Var (Short «miller_rabin_1»); Var (Short «v1»)]]; Var (Short «v2»)])) -/
def miller_rabin_v : v :=
  Closure (merge_env example_primality_test_env_16 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "many")), ast.App ast.Opapp [ast.Var (Short (mlit "miller_rabin_1")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v2"))]))
/- HOL4: example_primality_test_env_17 = write «miller_rabin» miller_rabin_v example_primality_test_env_16 -/
def example_primality_test_env_17 : sem_env v :=
  write (mlit "miller_rabin") miller_rabin_v example_primality_test_env_16

private structure TemporaryCode where
  temp_witness_code : ast.exp
  temp_unit_code : ast.exp
  temp_stl_code : ast.exp
  temp_shd_code : ast.exp
  temp_miller_rabin_code : ast.exp
  temp_miller_rabin_1_code : ast.exp
  temp_many_code : ast.exp
  temp_k_code : ast.exp
  temp_i_code : ast.exp
  temp_exp_mod_binary_code : ast.exp
  temp_even_1_code : ast.exp
  temp_bind_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: example_primality_test$@temp____witness_code____ : exp -/
def temp_witness_code : ast.exp := temporaryCode.temp_witness_code
/- HOL4: example_primality_test$@temp____unit_code____ : exp -/
def temp_unit_code : ast.exp := temporaryCode.temp_unit_code
/- HOL4: example_primality_test$@temp____stl_code____ : exp -/
def temp_stl_code : ast.exp := temporaryCode.temp_stl_code
/- HOL4: example_primality_test$@temp____shd_code____ : exp -/
def temp_shd_code : ast.exp := temporaryCode.temp_shd_code
/- HOL4: example_primality_test$@temp____miller_rabin_code____ : exp -/
def temp_miller_rabin_code : ast.exp := temporaryCode.temp_miller_rabin_code
/- HOL4: example_primality_test$@temp____miller_rabin_1_code____ : exp -/
def temp_miller_rabin_1_code : ast.exp := temporaryCode.temp_miller_rabin_1_code
/- HOL4: example_primality_test$@temp____many_code____ : exp -/
def temp_many_code : ast.exp := temporaryCode.temp_many_code
/- HOL4: example_primality_test$@temp____k_code____ : exp -/
def temp_k_code : ast.exp := temporaryCode.temp_k_code
/- HOL4: example_primality_test$@temp____i_code____ : exp -/
def temp_i_code : ast.exp := temporaryCode.temp_i_code
/- HOL4: example_primality_test$@temp____exp_mod_binary_code____ : exp -/
def temp_exp_mod_binary_code : ast.exp := temporaryCode.temp_exp_mod_binary_code
/- HOL4: example_primality_test$@temp____even_1_code____ : exp -/
def temp_even_1_code : ast.exp := temporaryCode.temp_even_1_code
/- HOL4: example_primality_test$@temp____bind_code____ : exp -/
def temp_bind_code : ast.exp := temporaryCode.temp_bind_code

/- HOL4: UNIT x s = (x,s) -/
end example_primality_test

namespace Aux.M7PartB
open HOL mlstring ast «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And

theorem closureArrow {α β : Type} {a : α → v → Prop} {b : β → v → Prop} {f : α → β}
    {e : sem_env v} {n : mlstring} {body : exp}
    (h : ∀ x u, a x u → Eval (write n u e) body (b (f x))) :
    Arrow a b f (Closure e n body) := by
  intro x u g rs po
  obtain ⟨y,more,p,t,w⟩ := h x u g rs po
  exact ⟨_,_,more,p,y,rfl,t,w⟩

theorem varHere {P : v → Prop} {u : v} (h : P u) (e : sem_env v) (n : mlstring) :
    Eval (write n u e) (Var (Short n)) P := by
  apply Eval_Var_Short _ _ h
  cases e with
  | mk v _ => cases v; simp [write,nsBind,nsLookup,ALOOKUP]

theorem varPrev {P : v → Prop} {u : v} (h : P u) (e : sem_env v) (n m : mlstring)
    (w : v) (d : m ≠ n) :
    Eval (write m w (write n u e)) (Var (Short n)) P := by
  apply Eval_Var_Short _ _ h
  cases e with
  | mk v _ => cases v; simp [write,nsBind,nsLookup,ALOOKUP,d]

open example_primality_test
theorem bindEval {α β γ : Type} (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (PAIR_TYPE b a)) (Arrow (Arrow b (Arrow a (PAIR_TYPE c a)))
      (Arrow a (PAIR_TYPE c a))) state_transformer.BIND bind_v := by
  apply closure
  intro g w hg
  apply Eval_Fun
  intro u f hf
  apply Eval_Fun
  intro z s hs
  refine pairMatch (Eval_Arrow _ _ g _ _ _ s (readVar hg ?_) (readVar hs ?_))
    (by apply litNe; decide) ?_
  · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  · apply hit
  intro i j hi hj
  refine Eval_Arrow _ _ _ _ _ _ (g s).2
    (Eval_Arrow _ _ f _ _ _ (g s).1 (readVar hf ?_) (readVar hi ?_)) (readVar hj ?_)
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)


theorem evenEval : Arrow NUM BOOL HOL.EVEN even_1_v := by
  apply closure
  intro n w hn
  have he : EVEN n ↔ n % 2 = 0 := by
    clear hn
    induction n with
    | zero => simp [EVEN]
    | succ n ih => rw [EVEN, ih]; omega
  rw [propext he]
  refine Eval_NUM_EQ _ _ _ (n % 2) 0
    (Eval_NUM_MOD _ _ _ n 2 (readVar hn ?_) (Eval_Val_NUM _ 2) (by unfold PRECONDITION; decide))
    (Eval_Val_NUM _ 0)
  apply hit

end Aux.M7PartB

namespace example_primality_test
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude
open extra_num prob_uniform expMod
open miller_rabin (factor_twos witness_tail witness miller_rabin_1)
open Aux.M7PartB

theorem UNIT_thm {α β : Type} (x : α) (s : β) : state_transformer.UNIT x s = (x, s) := by
  rfl

/- HOL4: prob_while_cut c b n = \x. prob_while_cut c b n x -/
theorem «lemma» {α β : Type} (c : β → Prop) (b : β → α → β × α) (n : Nat) :
    prob.prob_while_cut c b n = fun x => prob.prob_while_cut c b n x := by
  rfl

/- HOL4: ∀b n k acc. k ≠ 0 ⇒ exp_mod_step_side b n k acc -/
theorem exp_mod_step_side_thm : ∀ b n k acc : Nat, k ≠ 0 → exp_mod_step_side b n k acc := by
  intro b n k acc h
  induction n using Nat.strongRecOn generalizing b acc with
  | ind n ih =>
    rw [exp_mod_step_side]
    refine ⟨h,?_⟩
    split
    · trivial
    · apply ih; omega

/- HOL4: ∀r n a. 0 < n ⇒ witness_tail_side n a r -/
theorem witness_tail_side_thm : ∀ r n a : Nat, 0 < n → witness_tail_side n a r := by
  intro r n a h
  induction r generalizing a with
  | zero => trivial
  | succ r ih =>
    rw [witness_tail_side]
    exact ⟨⟨fun _ _ => h,fun _ => ⟨trivial,ih _⟩⟩,by omega⟩

/- HOL4: ∀n a. 0 < n ⇒ witness_side n a -/
theorem witness_side_thm : ∀ n a : Nat, 0 < n → witness_side n a := by
  intro n a h
  exact ⟨h,fun u v _ => ⟨witness_tail_side_thm _ _ _ h,exp_mod_step_side_thm _ _ _ _ (by omega)⟩⟩

/- HOL4: ∀t n s. 0 < n ⇒ prob_uniform_cut_side t n s -/
theorem prob_uniform_cut_side_thm : ∀ (t n : Nat) (s : Nat → Prop),
    0 < n → prob_uniform_cut_side t n s := by
  intro t n s h
  cases n with
  | zero => contradiction
  | succ n =>
    induction t generalizing s with
    | zero => trivial
    | succ t ih =>
      rw [prob_uniform_cut_side]
      exact fun a b _ _ => ⟨trivial,ih b⟩

/- HOL4: ∀n s. miller_rabin_1_side n s ⇔ T -/
theorem miller_rabin_1_side_thm : ∀ (n : Nat) (s : Nat → Prop),
    miller_rabin_1_side n s ↔ True := by
  intro n s
  rw [iff_true]
  rintro ⟨a,b,c⟩
  have d : n ≠ 0 := by rintro rfl; exact c (by simp [EVEN])
  exact ⟨⟨⟨prob_uniform_cut_side_thm _ _ _ (by omega),by omega⟩,by omega⟩,
    fun x y _ => witness_side_thm _ _ (by omega)⟩

/- HOL4: ∀n s. miller_rabin_side n s ⇔ T -/
theorem miller_rabin_side_thm : ∀ n s : Nat, miller_rabin_side n s ↔ True := by
  intro n s
  simp [miller_rabin_side,miller_rabin_1_side_thm]

end example_primality_test

namespace Aux.M7PartB
open example_primality_test HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude extra_num prob_uniform expMod
open miller_rabin (factor_twos witness_tail witness miller_rabin_1)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem factor_twosArrow : Arrow NUM (PAIR_TYPE NUM NUM) factor_twos factor_twos_v := by
  have heven := evenEval
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply recAt
    intro w hw
    refine Aux.M5PartA.ifBool
      (Eval_And _ _ _ True True (0 < n) (EVEN n)
        ⟨fun _ => Eval_NUM_LESS _ _ _ 0 n (Eval_Val_NUM _ 0) (readVar hw ?_),
          fun _ => Eval_Arrow _ _ HOL.EVEN _ _ _ n (readVar heven ?_) (readVar hw ?_)⟩
        ⟨trivial,fun _ => trivial⟩) ?_ ?_
    · apply hit
    · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    · apply hit
    · intro hp
      rw [factor_twos, dif_pos hp]
      have hlt : n/2 < n := by omega
      refine Aux.M5PartA.letEval
        (callAt (ih (n/2) hlt) ?_
          (Eval_NUM_DIV _ _ _ n 2 (readVar hw ?_) (Eval_Val_NUM _ 2)
            (by unfold PRECONDITION; decide))) ?_
      · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
      · apply hit
      intro u hu
      refine pairMatch (readVar hu ?_) (by apply litNe; decide) ?_
      · apply hit
      intro x y hx hy
      refine pair (Eval_NUM_ADD _ _ _ _ 1 (readVar hx ?_) (Eval_Val_NUM _ 1)) (readVar hy ?_)
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    · intro hp
      rw [factor_twos, dif_neg hp]
      refine pair (Eval_Val_NUM _ 0) (readVar hw ?_)
      apply hit

theorem exp_mod_stepArrow (v2 v4 v3 v1 : Nat) :
    PRECONDITION (exp_mod_step_side v2 v4 v3 v1) →
    Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq NUM v4)
      (Arrow (ml_translator.Eq NUM v3) (Arrow (ml_translator.Eq NUM v1) NUM)))
      exp_mod_step exp_mod_step_v := by
  intro h
  unfold PRECONDITION at h
  rw [exp_mod_step_side] at h
  have hk := h.1
  clear h
  induction v4 using Nat.strongRecOn generalizing v2 v1 with
  | ind n ih =>
    intro x
    apply recAt
    rintro u ⟨e,hx⟩
    subst x
    apply Eval_Fun
    rintro w y ⟨e,hy⟩
    subst y
    apply Eval_Fun
    rintro z k ⟨e,hz⟩
    subst k
    apply Eval_Fun
    rintro t acc ⟨e,ht⟩
    subst acc
    rw [exp_mod_step, if_neg hk]
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ v3 0 (readVar hz ?_) (Eval_Val_NUM _ 0))
      (fun he => False.elim (hk he)) ?_
    · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    intro _
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ n 0 (readVar hy ?_) (Eval_Val_NUM _ 0)) ?_ ?_
    · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    · intro hn
      rw [dif_pos hn]
      refine Eval_NUM_MOD _ _ _ _ _ (readVar ht ?_) (readVar hz ?_) hk
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    · intro hn
      rw [dif_neg hn]
      let r := if EVEN n then v1 else v1 * v2 % v3
      have step := ih (n/2) (by omega) (v2*v2%v3) r
      refine Eval_Arrow _ _ _ _ _ _ r
        (Eval_Arrow _ _ _ _ _ _ v3
          (Eval_Arrow _ _ _ _ _ _ (n/2)
            (Eval_Arrow _ _ exp_mod_step _ _ _ (v2*v2%v3)
              (readVar step ?_) (Eval_Eq _ _ NUM _
                (Eval_NUM_MOD _ _ _ _ _ (Eval_NUM_MULT _ _ _ v2 v2
                  (readVar hx ?_) (readVar hx ?_)) (readVar hz ?_) hk)))
            (Eval_Eq _ _ NUM _ (Eval_NUM_DIV _ _ _ n 2 (readVar hy ?_) (Eval_Val_NUM _ 2)
              (by unfold PRECONDITION; decide))))
          (Eval_Eq _ _ NUM _ (readVar hz ?_)))
        (Eval_Eq _ _ NUM _ (Eval_If _ _ _ _ True True True (EVEN n) NUM v1 (v1*v2%v3)
          ⟨fun _ => Eval_Arrow _ _ EVEN _ _ _ n (readVar evenEval ?_) (readVar hy ?_),
            fun _ => readVar ht ?_,
            fun _ => Eval_NUM_MOD _ _ _ _ _ (Eval_NUM_MULT _ _ _ v1 v2
              (readVar ht ?_) (readVar hx ?_)) (readVar hz ?_) hk⟩
          ⟨trivial,fun _ => trivial,fun _ => trivial⟩))
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

theorem exp_mod_binaryArrow (v1 v3 v2 : Nat) :
    PRECONDITION (exp_mod_binary_side v1 v3 v2) →
    Arrow (ml_translator.Eq NUM v1) (Arrow (ml_translator.Eq NUM v3)
      (Arrow (ml_translator.Eq NUM v2) NUM)) exp_mod_binary exp_mod_binary_v := by
  intro h
  apply closure
  rintro x u ⟨e,hx⟩
  subst x
  apply Eval_Fun
  rintro w y ⟨e,hy⟩
  subst y
  apply Eval_Fun
  rintro z t ⟨e,ht⟩
  subst t
  refine Eval_Arrow _ _ _ _ _ _ 1
    (Eval_Arrow _ _ _ _ _ _ v2
      (Eval_Arrow _ _ _ _ _ _ v3
        (Eval_Arrow _ _ exp_mod_step _ _ _ v1
          (readVar (exp_mod_stepArrow v1 v3 v2 1 h) ?_)
          (Eval_Eq _ _ NUM v1 (readVar hx ?_)))
        (Eval_Eq _ _ NUM v3 (readVar hy ?_)))
      (Eval_Eq _ _ NUM v2 (readVar ht ?_)))
    (Eval_Eq _ _ NUM 1 (Eval_Val_NUM _ 1))
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

theorem witness_tailArrow (v3 v2 v4 : Nat) :
    PRECONDITION (witness_tail_side v3 v2 v4) →
    Arrow (ml_translator.Eq NUM v3) (Arrow (ml_translator.Eq NUM v2)
      (Arrow (ml_translator.Eq NUM v4) BOOL)) witness_tail witness_tail_v := by
  intro h
  unfold PRECONDITION at h
  induction v4 generalizing v2 with
  | zero =>
    intro n
    apply recAt
    rintro w ⟨rfl,hw⟩
    apply Eval_Fun
    rintro u _ ⟨rfl,hu⟩
    apply Eval_Fun
    rintro t _ ⟨rfl,ht⟩
    rw [witness_tail]
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ 0 0 (readVar ht ?_) (Eval_Val_NUM _ 0))
      (fun _ => Eval_Bool_Not _ _ _ (Eval_NUM_EQ _ _ _ v2 1 (readVar hu ?_) (Eval_Val_NUM _ 1)))
      (fun e => False.elim (e rfl))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | succ r ih =>
    rw [witness_tail_side] at h
    intro n
    apply recAt
    rintro w ⟨rfl,hw⟩
    apply Eval_Fun
    rintro u _ ⟨rfl,hu⟩
    apply Eval_Fun
    rintro t _ ⟨rfl,ht⟩
    rw [witness_tail]
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ (r+1) 0 (readVar ht ?_) (Eval_Val_NUM _ 0))
      (fun e => False.elim (Nat.succ_ne_zero r e)) ?_
    · apply hit
    intro _
    refine Aux.M5PartA.letEval (Eval_NUM_MOD _ _ _ _ v3
      (Eval_NUM_MULT _ _ _ v2 v2 (readVar hu ?_) (readVar hu ?_)) (readVar hw ?_) h.2) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    intro p hp
    dsimp only
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ _ 1 (readVar hp ?_) (Eval_Val_NUM _ 1)) ?_ ?_
    · apply hit
    · intro e
      rw [if_pos e]
      refine Eval_And _ _ _ True True _ _
        ⟨fun _ => Eval_Bool_Not _ _ _ (Eval_NUM_EQ _ _ _ v2 1 (readVar hu ?_) (Eval_Val_NUM _ 1)),
         fun _ => Eval_Bool_Not _ _ _ (Eval_NUM_EQ _ _ _ v2 (v3-1) (readVar hu ?_)
           (Eval_NUM_SUB _ _ _ 1 v3 (readVar hw ?_) (Eval_Val_NUM _ 1)
             (Nat.one_le_iff_ne_zero.mpr h.2)))⟩ ⟨trivial,fun _ => trivial⟩
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    · intro e
      rw [if_neg e]
      have recCall := ih _ (h.1.2 e).2
      refine Eval_Arrow _ _ _ _ _ _ r
        (Eval_Arrow _ _ _ _ _ _ (v2*v2%v3)
          (Eval_Arrow _ _ witness_tail _ _ _ v3 (readVar recCall ?_) (Eval_Eq _ _ _ v3 (readVar hw ?_)))
          (Eval_Eq _ _ _ _ (readVar hp ?_)))
        (Eval_Eq _ _ NUM r (Eval_NUM_SUB _ _ _ 1 (r+1) (readVar ht ?_) (Eval_Val_NUM _ 1)
          (by unfold PRECONDITION; omega)))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

end Aux.M7PartB

namespace example_primality_test
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude
open extra_num prob_uniform expMod
open miller_rabin (factor_twos witness_tail witness miller_rabin_1)
open Aux.M7PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- HOL4: PRECONDITION (witness_side v5 v4) ⊢
  (Eq NUM v5 ⟶ Eq NUM v4 ⟶ BOOL) witness witness_v -/
theorem witness_v_thm (v5 v4 : Nat) :
    PRECONDITION (witness_side v5 v4) →
    Arrow (ml_translator.Eq NUM v5) (Arrow (ml_translator.Eq NUM v4) BOOL)
      witness witness_v := by
  rintro ⟨le,h⟩
  apply closure
  rintro _ u ⟨rfl,hu⟩
  apply Eval_Fun
  rintro w _ ⟨rfl,hw⟩
  let r := factor_twos (v5-1)
  have hspec := h r.1 r.2 rfl
  refine Aux.M5PartA.letEval (Eval_Arrow _ _ factor_twos _ _ _ (v5-1)
    (readVar factor_twosArrow ?_)
    (Eval_NUM_SUB _ _ _ 1 v5 (readVar hu ?_) (Eval_Val_NUM _ 1) le)) ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  intro p hp
  refine pairMatch (readVar hp ?_) (by apply litNe; decide) ?_
  · apply hit
  intro x y hx hy
  refine Eval_Arrow _ _ _ _ _ _ r.1
    (Eval_Arrow _ _ _ _ _ _ (exp_mod_binary v4 r.2 v5)
      (Eval_Arrow _ _ witness_tail _ _ _ v5
        (readVar (witness_tailArrow _ _ _ hspec.1) ?_) (Eval_Eq _ _ _ v5 (readVar hu ?_)))
      (Eval_Eq _ _ _ _ (Eval_Arrow _ _ _ _ _ _ v5
        (Eval_Arrow _ _ _ _ _ _ r.2
          (Eval_Arrow _ _ exp_mod_binary _ _ _ v4
            (readVar (exp_mod_binaryArrow _ _ _ hspec.2) ?_) (Eval_Eq _ _ _ v4 (readVar hw ?_)))
          (Eval_Eq _ _ _ _ (readVar hy ?_))) (Eval_Eq _ _ _ v5 (readVar hu ?_)))))
    (Eval_Eq _ _ _ _ (readVar hx ?_))
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: PRECONDITION (witness_tail_side v3 v2 v4) ⊢
  (Eq NUM v3 ⟶ Eq NUM v2 ⟶ Eq NUM v4 ⟶ BOOL) witness_tail witness_tail_v -/
theorem witness_tail_v_thm (v3 v2 v4 : Nat) :
    PRECONDITION (witness_tail_side v3 v2 v4) →
    Arrow (ml_translator.Eq NUM v3) (Arrow (ml_translator.Eq NUM v2)
      (Arrow (ml_translator.Eq NUM v4) BOOL)) witness_tail witness_tail_v := by
  intro h
  unfold PRECONDITION at h
  induction v4 generalizing v2 with
  | zero =>
    intro n
    apply recAt
    rintro w ⟨rfl,hw⟩
    apply Eval_Fun
    rintro u _ ⟨rfl,hu⟩
    apply Eval_Fun
    rintro t _ ⟨rfl,ht⟩
    rw [witness_tail]
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ 0 0 (readVar ht ?_) (Eval_Val_NUM _ 0))
      (fun _ => Eval_Bool_Not _ _ _ (Eval_NUM_EQ _ _ _ v2 1 (readVar hu ?_) (Eval_Val_NUM _ 1)))
      (fun e => False.elim (e rfl))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | succ r ih =>
    rw [witness_tail_side] at h
    intro n
    apply recAt
    rintro w ⟨rfl,hw⟩
    apply Eval_Fun
    rintro u _ ⟨rfl,hu⟩
    apply Eval_Fun
    rintro t _ ⟨rfl,ht⟩
    rw [witness_tail]
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ (r+1) 0 (readVar ht ?_) (Eval_Val_NUM _ 0))
      (fun e => False.elim (Nat.succ_ne_zero r e)) ?_
    · apply hit
    intro _
    refine Aux.M5PartA.letEval (Eval_NUM_MOD _ _ _ _ v3
      (Eval_NUM_MULT _ _ _ v2 v2 (readVar hu ?_) (readVar hu ?_)) (readVar hw ?_) h.2) ?_
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    intro p hp
    dsimp only
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ _ 1 (readVar hp ?_) (Eval_Val_NUM _ 1)) ?_ ?_
    · apply hit
    · intro e
      rw [if_pos e]
      refine Eval_And _ _ _ True True _ _
        ⟨fun _ => Eval_Bool_Not _ _ _ (Eval_NUM_EQ _ _ _ v2 1 (readVar hu ?_) (Eval_Val_NUM _ 1)),
         fun _ => Eval_Bool_Not _ _ _ (Eval_NUM_EQ _ _ _ v2 (v3-1) (readVar hu ?_)
           (Eval_NUM_SUB _ _ _ 1 v3 (readVar hw ?_) (Eval_Val_NUM _ 1)
             (Nat.one_le_iff_ne_zero.mpr h.2)))⟩ ⟨trivial,fun _ => trivial⟩
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    · intro e
      rw [if_neg e]
      have recCall := ih _ (h.1.2 e).2
      refine Eval_Arrow _ _ _ _ _ _ r
        (Eval_Arrow _ _ _ _ _ _ (v2*v2%v3)
          (Eval_Arrow _ _ witness_tail _ _ _ v3 (readVar recCall ?_) (Eval_Eq _ _ _ v3 (readVar hw ?_)))
          (Eval_Eq _ _ _ _ (readVar hp ?_)))
        (Eval_Eq _ _ NUM r (Eval_NUM_SUB _ _ _ 1 (r+1) (readVar ht ?_) (Eval_Val_NUM _ 1)
          (by unfold PRECONDITION; omega)))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: (a ⟶ b ⟶ PAIR_TYPE a b) UNIT unit_v -/
theorem unit_v_thm {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b (PAIR_TYPE a b)) state_transformer.UNIT unit_v := by
  unfold unit_v
  apply closureArrow
  intro x u h
  apply Eval_Fun
  intro w y g
  apply Eval_Con_NONE _ _ [(a x,Var (Short (mlit "v2"))),(b y,Var (Short (mlit "v1")))]
  constructor
  · exact ⟨varPrev h _ _ _ _ (by intro t; have e := congrArg explode t; simp only [mlit,explode_implode] at e; revert e; decide),varHere g _ _,trivial⟩
  · rintro (_|⟨v,(_|⟨z,(_|l)⟩)⟩) t <;> simp [LIST_REL] at t
    exact ⟨_,_,rfl,t.1,t.2⟩

/- HOL4: ((NUM ⟶ a) ⟶ NUM ⟶ a) stl stl_v -/
theorem stl_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (Arrow NUM a) (Arrow NUM a) sequence.stl stl_v := by
  apply closure
  intro f w hf
  apply Eval_Fun
  intro u n hn
  refine Eval_Arrow _ _ f _ _ _ (n+1) (readVar hf ?_)
    (Eval_NUM_ADD _ _ _ n 1 (readVar hn ?_) (Eval_Val_NUM _ 1))
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: ((NUM ⟶ a) ⟶ a) shd shd_v -/
theorem shd_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (Arrow NUM a) a sequence.shd shd_v := by
  apply closure
  intro f w hf
  refine Eval_Arrow _ _ f _ _ _ 0 (readVar hf ?_) (Eval_Val_NUM _ 0)
  apply hit

/- HOL4: ((b ⟶ BOOL) ⟶ (b ⟶ a ⟶ PAIR_TYPE b a) ⟶ NUM ⟶ b ⟶ a ⟶ PAIR_TYPE b a) prob_while_cut prob_while_cut_v -/
theorem prob_while_cut_v_thm {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b BOOL) (Arrow (Arrow b (Arrow a (PAIR_TYPE b a)))
      (Arrow NUM (Arrow b (Arrow a (PAIR_TYPE b a))))) prob.prob_while_cut prob_while_cut_v := by
  have loop : ∀ n, Arrow (Arrow b BOOL) (Arrow (Arrow b (Arrow a (PAIR_TYPE b a)))
      (Arrow (ml_translator.Eq NUM n) (Arrow b (Arrow a (PAIR_TYPE b a)))))
      prob.prob_while_cut prob_while_cut_v := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c
      apply recAt
      intro u hu
      apply Eval_Fun
      intro z f hf
      apply Eval_Fun
      rintro q m ⟨e,hn⟩
      subst m
      apply Eval_Fun
      intro y x hx
      refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ n 0 (readVar hn ?_) (Eval_Val_NUM _ 0)) ?_ ?_
      · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
      · rintro rfl
        rw [prob.prob_while_cut]
        refine Eval_Arrow _ _ state_transformer.UNIT _ _ _ x (readVar (unit_v_thm b a) ?_) (readVar hx ?_)
        all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
      · intro hp
        cases n with
        | zero => contradiction
        | succ n =>
          rw [prob.prob_while_cut]
          refine Aux.M5PartA.ifBool (Eval_Arrow _ _ c _ _ _ x (readVar hu ?_) (readVar hx ?_)) ?_ ?_
          · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
          · apply hit
          · intro hcx
            rw [if_pos hcx]
            refine Eval_Arrow _ _ _ _ _ _ (prob.prob_while_cut c f n)
              (Eval_Arrow _ _ state_transformer.BIND _ _ _ (f x)
                (readVar (bindEval a b b) ?_)
                (Eval_Arrow _ _ f _ _ _ x (readVar hf ?_) (readVar hx ?_))) ?_
            · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
            · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
            · apply hit
            apply Eval_Fun
            intro t v' ht
            refine Eval_Arrow _ _ _ _ _ _ v'
              (Eval_Arrow _ _ _ _ _ _ n
                (Eval_Arrow _ _ _ _ _ _ f
                  (Eval_Arrow _ _ prob.prob_while_cut _ _ _ c (readVar (ih n (by omega)) ?_) (readVar hu ?_))
                  (readVar hf ?_))
                (Eval_Eq _ _ NUM n (Eval_NUM_SUB _ _ _ 1 (n+1)
                  (readVar hn ?_) (Eval_Val_NUM _ 1) (by unfold PRECONDITION; omega))))
              (readVar ht ?_)
            all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
          · intro hcx
            rw [if_neg hcx]
            refine Eval_Arrow _ _ state_transformer.UNIT _ _ _ x (readVar (unit_v_thm b a) ?_) (readVar hx ?_)
            all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  apply mapArrow (collect (R := fun n => Arrow (Arrow b (Arrow a (PAIR_TYPE b a)))
    (Arrow (ml_translator.Eq NUM n) (Arrow b (Arrow a (PAIR_TYPE b a))))) loop)
  intro c w hc
  apply mapArrow (collect (R := fun n =>
    Arrow (ml_translator.Eq NUM n) (Arrow b (Arrow a (PAIR_TYPE b a)))) hc)
  intro f u hf
  exact unrestricted hf

end example_primality_test

namespace Aux.M7PartB
open HOL mlstring ast «namespace» semanticPrimitives ml_prog example_primality_test prob_uniform
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem unifArrow :
    Arrow NUM (Arrow (Arrow NUM BOOL) (PAIR_TYPE NUM (Arrow NUM BOOL))) prob_unif prob_unif_v := by
  apply unrestricted
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m
    apply recAt
    rintro w ⟨rfl,hw⟩
    apply Eval_Fun
    intro u s hu
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ n 0 (readVar hw ?_) (Eval_Val_NUM _ 0)) ?_ ?_
    · repeat (first | apply hit | apply skip; · apply litNe; decide)
    · intro e
      subst n
      rw [prob_unif]
      refine pair (Eval_Val_NUM _ 0) (readVar hu ?_)
      apply hit
    · intro e
      cases n with
      | zero => exact False.elim (e rfl)
      | succ n =>
        rw [prob_unif]
        refine Aux.M5PartA.letEval
          (Eval_Arrow _ _ _ _ _ _ s
            (Eval_Arrow _ _ prob_unif _ _ _ ((n+1)/2)
              (readVar (ih ((n+1)/2) (by omega)) ?_)
              (Eval_Eq _ _ NUM _ (Eval_NUM_DIV _ _ _ (n+1) 2 (readVar hw ?_)
                (Eval_Val_NUM _ 2) (by unfold PRECONDITION; decide))))
            (readVar hu ?_)) ?_
        all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
        intro p hp
        refine pairMatch (readVar hp ?_) (by apply litNe; decide) ?_
        · apply hit
        intro x y hx hy
        let r := prob_unif ((n+1)/2) s
        refine pair (Eval_If _ _ _ _ True True True (sequence.shd r.2) NUM (2*r.1+1) (2*r.1)
          ⟨fun _ => Eval_Arrow _ _ sequence.shd _ _ _ r.2 (readVar (shd_v_thm BOOL) ?_) (readVar hy ?_),
           fun _ => Eval_NUM_ADD _ _ _ _ 1
             (Eval_NUM_MULT _ _ _ 2 _ (Eval_Val_NUM _ 2) (readVar hx ?_)) (Eval_Val_NUM _ 1),
           fun _ => Eval_NUM_MULT _ _ _ 2 _ (Eval_Val_NUM _ 2) (readVar hx ?_)⟩
          ⟨trivial,fun _ => trivial,fun _ => trivial⟩)
          (Eval_Arrow _ _ sequence.stl _ _ _ r.2 (readVar (stl_v_thm BOOL) ?_) (readVar hy ?_))
        all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

end Aux.M7PartB

namespace example_primality_test
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude
open extra_num prob_uniform expMod
open miller_rabin (factor_twos witness_tail witness miller_rabin_1)
open Aux.M7PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- HOL4: PRECONDITION (prob_uniform_cut_side v0 v v4) ⊢
  (Eq NUM v0 ⟶ Eq NUM v ⟶ Eq (NUM ⟶ BOOL) v4 ⟶ PAIR_TYPE NUM (NUM ⟶ BOOL)) prob_uniform_cut prob_uniform_cut_v -/
theorem prob_uniform_cut_v_thm (v0 v1 : Nat) (v4 : Nat → Prop) :
    PRECONDITION (prob_uniform_cut_side v0 v1 v4) →
    Arrow (ml_translator.Eq NUM v0) (Arrow (ml_translator.Eq NUM v1)
      (Arrow (ml_translator.Eq (Arrow NUM BOOL) v4) (PAIR_TYPE NUM (Arrow NUM BOOL))))
      prob_uniform_cut prob_uniform_cut_v := by
  intro h
  unfold PRECONDITION at h
  cases v1 with
  | zero => simp [prob_uniform_cut_side] at h
  | succ n =>
    induction v0 generalizing v4 with
    | zero =>
      intro l
      apply recAt
      rintro u ⟨rfl,hu⟩
      apply Eval_Fun
      rintro w _ ⟨rfl,hw⟩
      apply Eval_Fun
      rintro t _ ⟨rfl,ht⟩
      rw [prob_uniform_cut]
      refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ 0 0 (readVar hu ?_) (Eval_Val_NUM _ 0))
        (fun _ => Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ (n+1) 0 (readVar hw ?_) (Eval_Val_NUM _ 0))
          (fun e => False.elim (Nat.succ_ne_zero n e))
          (fun _ => pair (Eval_Val_NUM _ 0) (readVar ht ?_)))
        (fun e => False.elim (e rfl))
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    | succ k ih =>
      rw [prob_uniform_cut_side] at h
      intro l
      apply recAt
      rintro u ⟨rfl,hu⟩
      apply Eval_Fun
      rintro w _ ⟨rfl,hw⟩
      apply Eval_Fun
      rintro t _ ⟨rfl,ht⟩
      rw [prob_uniform_cut]
      refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ (k+1) 0 (readVar hu ?_) (Eval_Val_NUM _ 0))
        (fun e => False.elim (Nat.succ_ne_zero k e))
        (fun _ => Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ (n+1) 0 (readVar hw ?_) (Eval_Val_NUM _ 0))
          (fun e => False.elim (Nat.succ_ne_zero n e)) ?_)
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      intro _
      refine Aux.M5PartA.letEval
        (Eval_Arrow _ _ _ _ _ _ v4
          (Eval_Arrow _ _ prob_unif _ _ _ n (readVar unifArrow ?_)
            (Eval_NUM_SUB _ _ _ 1 (n+1) (readVar hw ?_) (Eval_Val_NUM _ 1)
              (by unfold PRECONDITION; omega))) (readVar ht ?_)) ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      intro p hp
      refine pairMatch (readVar hp ?_) (by apply litNe; decide) ?_
      · apply hit
      intro x y hx hy
      let r := prob_unif n v4
      dsimp only
      refine Aux.M5PartA.ifBool (Eval_NUM_LESS _ _ _ r.1 (n+1) (readVar hx ?_) (readVar hw ?_)) ?_ ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      · intro e
        rw [if_pos e]
        refine pair (readVar hx ?_) (readVar hy ?_)
        all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
      · intro e
        rw [if_neg e]
        have recCall := ih r.2 (h r.1 r.2 rfl e).2
        refine Eval_Arrow _ _ _ _ _ _ r.2
          (Eval_Arrow _ _ _ _ _ _ (n+1)
            (Eval_Arrow _ _ prob_uniform_cut _ _ _ k (readVar recCall ?_)
              (Eval_Eq _ _ NUM k (Eval_NUM_SUB _ _ _ 1 (k+1) (readVar hu ?_) (Eval_Val_NUM _ 1)
                (by unfold PRECONDITION; omega))))
            (Eval_Eq _ _ NUM (n+1) (readVar hw ?_)))
          (Eval_Eq _ _ _ r.2 (readVar hy ?_))
        all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: (NUM ⟶ (NUM ⟶ BOOL) ⟶ PAIR_TYPE NUM (NUM ⟶ BOOL)) prob_unif prob_unif_v -/
theorem prob_unif_v_thm :
    Arrow NUM (Arrow (Arrow NUM BOOL) (PAIR_TYPE NUM (Arrow NUM BOOL))) prob_unif prob_unif_v := by
  exact unifArrow

end example_primality_test

namespace Aux.M7PartB
open example_primality_test HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude extra_num prob_uniform expMod
open miller_rabin (factor_twos witness_tail witness miller_rabin_1)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem manyArrow {α : Type} (a : α → v → Prop) :
    Arrow (Arrow a (PAIR_TYPE BOOL a)) (Arrow NUM (Arrow a (PAIR_TYPE BOOL a)))
      prob.many many_v := by
  have hi : Arrow BOOL BOOL HOL.I example_primality_test.i_v := by
    apply closure
    intro x u h
    exact varHere h _ _
  have hk : Arrow (Arrow a (PAIR_TYPE BOOL a)) (Arrow BOOL (Arrow a (PAIR_TYPE BOOL a))) HOL.K example_primality_test.k_v := by
    apply closure
    intro x u h
    apply Eval_Fun
    intro w y _
    apply readVar h
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  apply closure
  intro f w hf
  apply Eval_Fun
  intro u n hn
  refine Eval_Arrow _ _ _ _ _ _ True
    (Eval_Arrow _ _ _ _ _ _ n
      (Eval_Arrow _ _ _ _ _ _ (HOL.K f)
        (Eval_Arrow _ _ prob.prob_while_cut _ _ _ HOL.I
          (readVar (prob_while_cut_v_thm a BOOL) ?_) (readVar hi ?_))
        (Eval_Arrow _ _ HOL.K _ _ _ f (readVar hk ?_) (readVar hf ?_)))
      (readVar hn ?_))
    (Eval_Val_BOOL_T _)
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

theorem log2Arrow : Arrow NUM NUM extra_num.log2 log2_v := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply recAt
    intro w hw
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ n 0 (readVar hw ?_) (Eval_Val_NUM _ 0)) ?_ ?_
    · apply hit
    · rintro rfl
      rw [extra_num.log2]
      exact Eval_Val_NUM _ 0
    · intro hn
      have e : extra_num.log2 n = extra_num.log2 (n/2) + 1 := by
        cases n with
        | zero => contradiction
        | succ n => rw [extra_num.log2]
      rw [e]
      refine Eval_NUM_ADD _ _ _ _ 1
        (callAt (ih (n/2) (by omega)) ?_
          (Eval_NUM_DIV _ _ _ n 2 (readVar hw ?_) (Eval_Val_NUM _ 2)
            (by unfold PRECONDITION; decide))) (Eval_Val_NUM _ 1)
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

theorem roundArrow :
    Arrow NUM (Arrow (Arrow NUM BOOL) (PAIR_TYPE BOOL (Arrow NUM BOOL)))
      miller_rabin_1 miller_rabin_1_v := by
  apply closure
  intro n u hu
  apply Eval_Fun
  intro w s hw
  unfold miller_rabin_1
  refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ n 2 (readVar hu ?_) (Eval_Val_NUM _ 2)) ?_ ?_
  · repeat (first | apply hit | apply skip; · apply litNe; decide)
  · intro e
    rw [if_pos e]
    refine pair (Eval_Val_BOOL_T _) (readVar hw ?_)
    apply hit
  intro ne
  rw [if_neg ne]
  refine Aux.M5PartA.ifBool (Eval_Or _ _ _ True True (n = 1) (EVEN n)
    ⟨fun _ => Eval_NUM_EQ _ _ _ n 1 (readVar hu ?_) (Eval_Val_NUM _ 1),
     fun _ => Eval_Arrow _ _ HOL.EVEN _ _ _ n (readVar evenEval ?_) (readVar hu ?_)⟩
    ⟨trivial,fun _ => trivial⟩) ?_ ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  · intro e
    rw [if_pos e]
    refine pair (Eval_Val_BOOL_F _) (readVar hw ?_)
    apply hit
  intro he
  rw [if_neg he]
  obtain ⟨⟨⟨hc,le⟩,pos⟩,h⟩ := (miller_rabin_1_side_thm n s).mpr trivial
    ⟨ne,fun e => he (.inl e),fun e => he (.inr e)⟩
  let k := 2 * log2 (n-1)
  let r := prob_uniform_cut k (n-2) s
  refine Aux.M5PartA.letEval (Eval_Arrow _ _ _ _ _ _ s
    (Eval_Arrow _ _ _ _ _ _ (n-2)
      (Eval_Arrow _ _ prob_uniform_cut _ _ _ k (readVar (prob_uniform_cut_v_thm _ _ _ hc) ?_)
        (Eval_Eq _ _ NUM k (Eval_NUM_MULT _ _ _ 2 _ (Eval_Val_NUM _ 2)
          (Eval_Arrow _ _ log2 _ _ _ (n-1) (readVar log2Arrow ?_)
            (Eval_NUM_SUB _ _ _ 1 n (readVar hu ?_) (Eval_Val_NUM _ 1) pos)))))
      (Eval_Eq _ _ NUM (n-2) (Eval_NUM_SUB _ _ _ 2 n (readVar hu ?_) (Eval_Val_NUM _ 2) le)))
    (Eval_Eq _ _ _ s (readVar hw ?_))) ?_
  all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
  intro p hp
  refine pairMatch (readVar hp ?_) (by apply litNe; decide) ?_
  · apply hit
  intro x y hx hy
  refine pair (Eval_Bool_Not _ _ _ (Eval_Arrow _ _ _ _ _ _ (r.1+2)
    (Eval_Arrow _ _ witness _ _ _ n (readVar (witness_v_thm n (r.1+2) (h r.1 r.2 rfl)) ?_)
      (Eval_Eq _ _ NUM n (readVar hu ?_)))
    (Eval_Eq _ _ NUM (r.1+2) (Eval_NUM_ADD _ _ _ _ 2 (readVar hx ?_) (Eval_Val_NUM _ 2)))))
    (readVar hy ?_)
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

end Aux.M7PartB

namespace example_primality_test
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude
open extra_num prob_uniform expMod
open miller_rabin (factor_twos witness_tail witness miller_rabin_1)
open Aux.M7PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- HOL4: (NUM ⟶ NUM ⟶ (NUM ⟶ BOOL) ⟶ PAIR_TYPE BOOL (NUM ⟶ BOOL)) miller_rabin miller_rabin_v -/
theorem miller_rabin_v_thm :
    Arrow NUM (Arrow NUM (Arrow (Arrow NUM BOOL) (PAIR_TYPE BOOL (Arrow NUM BOOL))))
      miller_rabin.miller_rabin miller_rabin_v := by
  apply closure
  intro n u hu
  apply Eval_Fun
  intro t m ht
  refine Eval_Arrow _ _ _ _ _ _ m
    (Eval_Arrow _ _ prob.many _ _ _ (miller_rabin_1 n)
      (readVar (manyArrow (Arrow NUM BOOL)) ?_)
      (Eval_Arrow _ _ miller_rabin_1 _ _ _ n (readVar roundArrow ?_) (readVar hu ?_)))
    (readVar ht ?_)
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

/- HOL4: (NUM ⟶ (NUM ⟶ BOOL) ⟶ PAIR_TYPE BOOL (NUM ⟶ BOOL)) miller_rabin_1 miller_rabin_1_v -/
theorem miller_rabin_1_v_thm :
    Arrow NUM (Arrow (Arrow NUM BOOL) (PAIR_TYPE BOOL (Arrow NUM BOOL)))
      miller_rabin_1 miller_rabin_1_v := by
  exact roundArrow

/- HOL4: ((a ⟶ PAIR_TYPE BOOL a) ⟶ NUM ⟶ a ⟶ PAIR_TYPE BOOL a) many many_v -/
theorem many_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (Arrow a (PAIR_TYPE BOOL a)) (Arrow NUM (Arrow a (PAIR_TYPE BOOL a)))
      prob.many many_v := by
  have hi : Arrow BOOL BOOL HOL.I i_v := by
    apply closure
    intro x u h
    exact varHere h _ _
  have hk : Arrow (Arrow a (PAIR_TYPE BOOL a)) (Arrow BOOL (Arrow a (PAIR_TYPE BOOL a))) HOL.K k_v := by
    apply closure
    intro x u h
    apply Eval_Fun
    intro w y _
    apply readVar h
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  apply closure
  intro f w hf
  apply Eval_Fun
  intro u n hn
  refine Eval_Arrow _ _ _ _ _ _ True
    (Eval_Arrow _ _ _ _ _ _ n
      (Eval_Arrow _ _ _ _ _ _ (HOL.K f)
        (Eval_Arrow _ _ prob.prob_while_cut _ _ _ HOL.I
          (readVar (prob_while_cut_v_thm a BOOL) ?_) (readVar hi ?_))
        (Eval_Arrow _ _ HOL.K _ _ _ f (readVar hk ?_) (readVar hf ?_)))
      (readVar hn ?_))
    (Eval_Val_BOOL_T _)
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (NUM ⟶ NUM) log2 log2_v -/
theorem log2_v_thm : Arrow NUM NUM extra_num.log2 log2_v := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply recAt
    intro w hw
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ n 0 (readVar hw ?_) (Eval_Val_NUM _ 0)) ?_ ?_
    · apply hit
    · rintro rfl
      rw [extra_num.log2]
      exact Eval_Val_NUM _ 0
    · intro hn
      have e : extra_num.log2 n = extra_num.log2 (n/2) + 1 := by
        cases n with
        | zero => contradiction
        | succ n => rw [extra_num.log2]
      rw [e]
      refine Eval_NUM_ADD _ _ _ _ 1
        (callAt (ih (n/2) (by omega)) ?_
          (Eval_NUM_DIV _ _ _ n 2 (readVar hw ?_) (Eval_Val_NUM _ 2)
            (by unfold PRECONDITION; decide))) (Eval_Val_NUM _ 1)
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (a ⟶ b ⟶ a) K k_v -/
theorem k_v_thm {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b a) HOL.K k_v := by
  unfold k_v
  apply closureArrow
  intro x u h
  apply Eval_Fun
  intro w y _
  exact varPrev h _ _ _ _ (by intro t; have e := congrArg explode t; simp only [mlit,explode_implode] at e; revert e; decide)

/- HOL4: (a ⟶ a) I i_v -/
theorem i_v_thm {α : Type} (a : α → v → Prop) : Arrow a a HOL.I i_v := by
  unfold i_v
  apply closureArrow
  intro x u h
  exact varHere h _ _

/- HOL4: (NUM ⟶ PAIR_TYPE NUM NUM) factor_twos factor_twos_v -/
theorem factor_twos_v_thm : Arrow NUM (PAIR_TYPE NUM NUM) factor_twos factor_twos_v := by
  have heven := evenEval
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply recAt
    intro w hw
    refine Aux.M5PartA.ifBool
      (Eval_And _ _ _ True True (0 < n) (EVEN n)
        ⟨fun _ => Eval_NUM_LESS _ _ _ 0 n (Eval_Val_NUM _ 0) (readVar hw ?_),
          fun _ => Eval_Arrow _ _ HOL.EVEN _ _ _ n (readVar heven ?_) (readVar hw ?_)⟩
        ⟨trivial,fun _ => trivial⟩) ?_ ?_
    · apply hit
    · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    · apply hit
    · intro hp
      rw [factor_twos, dif_pos hp]
      have hlt : n/2 < n := by omega
      refine Aux.M5PartA.letEval
        (callAt (ih (n/2) hlt) ?_
          (Eval_NUM_DIV _ _ _ n 2 (readVar hw ?_) (Eval_Val_NUM _ 2)
            (by unfold PRECONDITION; decide))) ?_
      · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
      · apply hit
      intro u hu
      refine pairMatch (readVar hu ?_) (by apply litNe; decide) ?_
      · apply hit
      intro x y hx hy
      refine pair (Eval_NUM_ADD _ _ _ _ 1 (readVar hx ?_) (Eval_Val_NUM _ 1)) (readVar hy ?_)
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    · intro hp
      rw [factor_twos, dif_neg hp]
      refine pair (Eval_Val_NUM _ 0) (readVar hw ?_)
      apply hit

/- HOL4: PRECONDITION (exp_mod_step_side v2 v4 v3 v1) ⊢
  (Eq NUM v2 ⟶ Eq NUM v4 ⟶ Eq NUM v3 ⟶ Eq NUM v1 ⟶ NUM) exp_mod_step exp_mod_step_v -/
theorem exp_mod_step_v_thm (v2 v4 v3 v1 : Nat) :
    PRECONDITION (exp_mod_step_side v2 v4 v3 v1) →
    Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq NUM v4)
      (Arrow (ml_translator.Eq NUM v3) (Arrow (ml_translator.Eq NUM v1) NUM)))
      exp_mod_step exp_mod_step_v := by
  intro h
  unfold PRECONDITION at h
  rw [exp_mod_step_side] at h
  have hk := h.1
  clear h
  induction v4 using Nat.strongRecOn generalizing v2 v1 with
  | ind n ih =>
    intro x
    apply recAt
    rintro u ⟨e,hx⟩
    subst x
    apply Eval_Fun
    rintro w y ⟨e,hy⟩
    subst y
    apply Eval_Fun
    rintro z k ⟨e,hz⟩
    subst k
    apply Eval_Fun
    rintro t acc ⟨e,ht⟩
    subst acc
    rw [exp_mod_step, if_neg hk]
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ v3 0 (readVar hz ?_) (Eval_Val_NUM _ 0))
      (fun he => False.elim (hk he)) ?_
    · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    intro _
    refine Aux.M5PartA.ifBool (Eval_NUM_EQ _ _ _ n 0 (readVar hy ?_) (Eval_Val_NUM _ 0)) ?_ ?_
    · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    · intro hn
      rw [dif_pos hn]
      refine Eval_NUM_MOD _ _ _ _ _ (readVar ht ?_) (readVar hz ?_) hk
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    · intro hn
      rw [dif_neg hn]
      let r := if EVEN n then v1 else v1 * v2 % v3
      have step := ih (n/2) (by omega) (v2*v2%v3) r
      refine Eval_Arrow _ _ _ _ _ _ r
        (Eval_Arrow _ _ _ _ _ _ v3
          (Eval_Arrow _ _ _ _ _ _ (n/2)
            (Eval_Arrow _ _ exp_mod_step _ _ _ (v2*v2%v3)
              (readVar step ?_) (Eval_Eq _ _ NUM _
                (Eval_NUM_MOD _ _ _ _ _ (Eval_NUM_MULT _ _ _ v2 v2
                  (readVar hx ?_) (readVar hx ?_)) (readVar hz ?_) hk)))
            (Eval_Eq _ _ NUM _ (Eval_NUM_DIV _ _ _ n 2 (readVar hy ?_) (Eval_Val_NUM _ 2)
              (by unfold PRECONDITION; decide))))
          (Eval_Eq _ _ NUM _ (readVar hz ?_)))
        (Eval_Eq _ _ NUM _ (Eval_If _ _ _ _ True True True (EVEN n) NUM v1 (v1*v2%v3)
          ⟨fun _ => Eval_Arrow _ _ EVEN _ _ _ n (readVar evenEval ?_) (readVar hy ?_),
            fun _ => readVar ht ?_,
            fun _ => Eval_NUM_MOD _ _ _ _ _ (Eval_NUM_MULT _ _ _ v1 v2
              (readVar ht ?_) (readVar hx ?_)) (readVar hz ?_) hk⟩
          ⟨trivial,fun _ => trivial,fun _ => trivial⟩))
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: PRECONDITION (exp_mod_binary_side v1 v3 v2) ⊢
  (Eq NUM v1 ⟶ Eq NUM v3 ⟶ Eq NUM v2 ⟶ NUM) exp_mod_binary exp_mod_binary_v -/
theorem exp_mod_binary_v_thm (v1 v3 v2 : Nat) :
    PRECONDITION (exp_mod_binary_side v1 v3 v2) →
    Arrow (ml_translator.Eq NUM v1) (Arrow (ml_translator.Eq NUM v3)
      (Arrow (ml_translator.Eq NUM v2) NUM)) exp_mod_binary exp_mod_binary_v := by
  intro h
  apply closure
  rintro x u ⟨e,hx⟩
  subst x
  apply Eval_Fun
  rintro w y ⟨e,hy⟩
  subst y
  apply Eval_Fun
  rintro z t ⟨e,ht⟩
  subst t
  refine Eval_Arrow _ _ _ _ _ _ 1
    (Eval_Arrow _ _ _ _ _ _ v2
      (Eval_Arrow _ _ _ _ _ _ v3
        (Eval_Arrow _ _ exp_mod_step _ _ _ v1
          (readVar (exp_mod_step_v_thm v1 v3 v2 1 h) ?_)
          (Eval_Eq _ _ NUM v1 (readVar hx ?_)))
        (Eval_Eq _ _ NUM v3 (readVar hy ?_)))
      (Eval_Eq _ _ NUM v2 (readVar ht ?_)))
    (Eval_Eq _ _ NUM 1 (Eval_Val_NUM _ 1))
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (NUM ⟶ BOOL) EVEN even_1_v -/
theorem even_1_v_thm : Arrow NUM BOOL HOL.EVEN even_1_v := by
  exact evenEval

/- HOL4: ((a ⟶ PAIR_TYPE b a) ⟶ (b ⟶ a ⟶ PAIR_TYPE c a) ⟶ a ⟶ PAIR_TYPE c a) monad_bind bind_v -/
theorem bind_v_thm {α β γ : Type} (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (PAIR_TYPE b a)) (Arrow (Arrow b (Arrow a (PAIR_TYPE c a)))
      (Arrow a (PAIR_TYPE c a))) state_transformer.BIND bind_v := by
  exact bindEval a b c

end example_primality_test

