import CakeML.Translator.MlTranslator
import CakeML.Basis.Pure.Mlvector
import CakeML.Basis.IntProg
import CakeML.Basis.Pure.Mlrat
import CakeML.Basis.PrettyPrinterProg

noncomputable section
open Classical
namespace RatProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open PrettyPrinterProg mlrat
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀a b.
    div_gcd a b = (let d = gcd (num_of_int a) b in if d = 0 ∨ d = 1 then RatPair a b else RatPair (a / &d) (b DIV d)) -/
def div_gcd (a : Int) (b : Nat) :=
  let d := Nat.gcd (num_of_int a) b
  if d = 0 ∨ d = 1 then RatPair a b else RatPair (int_div a d) (b/d)
/- HOL4: ∀i n. RATIONAL_v (RatPair i n) = Conv (SOME (TypeStamp «Ratpair» 8 0)) [INT_v i; NUM_v n] -/
def RATIONAL_v : rational → v
  | .RatPair i n => Conv (some (TypeStamp (mlit "Ratpair") 8 0)) [INT_v i,NUM_v n]
/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    RATIONAL_TYPE (RatPair x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2. v = Conv (SOME (TypeStamp «Ratpair» 8 0)) [v1_1; v1_2] ∧ INT x_2_x1_1_ v1_1 ∧ NUM x_1_x1_2_ v1_2 -/
def RATIONAL_TYPE : rational → v → Prop
  | .RatPair i n,w => ∃ x y, w = Conv (some (TypeStamp (mlit "Ratpair") 8 0)) [x,y] ∧ INT i x ∧ NUM n y
/- HOL4: ∀r. RAT_TYPE r = (λv. ∃n d. r = rat_of_int n / &d ∧ coprime (Num (ABS n)) d ∧ d ≠ 0 ∧ RATIONAL_TYPE (RatPair n d) v) -/
def RAT_TYPE (r : rat) (w : v) := ∃ (n : Int) (d : Nat), r = rat_div (rat_of_int n) (rat_of_num d) ∧ Nat.Coprime n.natAbs d ∧ d ≠ 0 ∧ RATIONAL_TYPE (RatPair n d) w
/- HOL4: ∀r. REAL_TYPE r = (λv. ∃x. RAT_TYPE x v ∧ real_of_rat x = r) -/
def REAL_TYPE (r : real) (w : v) := ∃ x, RAT_TYPE x w ∧ mlrat.real_of_rat x = r
/- HOL4: pair_le (RatPair n1 d1) (RatPair n2 d2) ⇔ n1 * &d2 ≤ n2 * &d1 -/
def pair_le : rational → rational → Prop
  | .RatPair i n,.RatPair j d => i*d ≤ j*n
/- HOL4: pair_lt (RatPair n1 d1) (RatPair n2 d2) ⇔ n1 * &d2 < n2 * &d1 -/
def pair_lt : rational → rational → Prop
  | .RatPair i n,.RatPair j d => i*d < j*n
/- HOL4: pair_compare (RatPair n1 d1) (RatPair n2 d2) =
  (let x1 = n1 * &d2; x2 = n2 * &d1 in if x1 < x2 then Less else if x2 < x1 then Greater else Equal) -/
def pair_compare : rational → rational → ordering
  | .RatPair i n,.RatPair j d => if i*d < j*n then LESS else if j*n < i*d then GREATER else EQUAL
/- HOL4: pair_add (RatPair n1 d1) (RatPair n2 d2) = div_gcd (n1 * &d2 + n2 * &d1) (d1 * d2) -/
def pair_add : rational → rational → rational
  | .RatPair i n,.RatPair j d => div_gcd (i*d+j*n) (n*d)
/- HOL4: pair_sub (RatPair n1 d1) (RatPair n2 d2) = div_gcd (n1 * &d2 − n2 * &d1) (d1 * d2) -/
def pair_sub : rational → rational → rational
  | .RatPair i n,.RatPair j d => div_gcd (i*d-j*n) (n*d)
/- HOL4: pair_mul (RatPair n1 d1) (RatPair n2 d2) = div_gcd (n1 * n2) (d1 * d2) -/
def pair_mul : rational → rational → rational
  | .RatPair i n,.RatPair j d => div_gcd (i*j) (n*d)
/- HOL4: ∀r1 r2. rat_compare r1 r2 = if r1 < r2 then Less else if r2 < r1 then Greater else Equal -/
def rat_compare (x y : rat) := if x < y then LESS else if y < x then GREATER else EQUAL
/- HOL4: ∀n1 d1. pair_inv (RatPair n1 d1) = RatPair (if n1 < 0 then (-&d1) else (&d1)) (num_of_int n1) -/
def pair_inv : rational → rational
  | .RatPair i n => RatPair (if i < 0 then -(n : Int) else n) (num_of_int i)
/- HOL4: ∀r. pp_rat r = pp_token (toString r) -/
def pp_rat (r : rational) := mlprettyprinter.pp_token (mlrat.toString r)
/- HOL4: ∀i n. pair_num (RatPair i n) = i -/
def pair_num : rational → Int | .RatPair i _ => i
/- HOL4: ∀i n. pair_denom (RatPair i n) = n -/
def pair_denom : rational → Nat | .RatPair _ n => n
/- HOL4: ∀n d. pair_floor (RatPair n d) = n / &d -/
def pair_floor (r : rational) := int_div (pair_num r) (pair_denom r)
/- HOL4: ∀v3. pair_floor_side v3 ⇔ ∀v2. v3 ≠ RatPair v2 0 -/
def pair_floor_side (r : rational) := pair_denom r ≠ 0
/- HOL4: ∀r. RAT_INT_FLOOR r = ⌊real_of_rat r⌋ -/
def RAT_INT_FLOOR (r : rat) := INT_FLOOR (mlrat.real_of_rat r)
/- HOL4: ∀r. RAT_INT_CEILING r = ⌈real_of_rat r⌉ -/
def RAT_INT_CEILING (r : rat) := INT_CEILING (mlrat.real_of_rat r)
/- HOL4: ∀n d. pair_is_int (RatPair n d) ⇔ d = 1 -/
def pair_is_int (r : rational) := pair_denom r = 1
/- HOL4: ∀x. RAT_is_int x ⇔ x = rat_of_int (RAT_INT_FLOOR x) -/
def RAT_is_int (r : rat) := r = rat_of_int (RAT_INT_FLOOR r)
/- HOL4: ∀v1 v2. rat_div_side v1 v2 ⇔ v2 ≠ 0 -/
def rat_div_side (_ y : rat) := y ≠ 0
/- HOL4: RatProg_env = write_cons «Ratpair» (2,TypeStamp «Ratpair» 8 0) empty_env -/
def RatProg_env : sem_env v :=
  write_cons (mlit "Ratpair") (2,TypeStamp (mlit "Ratpair") 8 0) empty_env
/- HOL4: div_gcd_v =
  Closure (merge_env RatProg_env (merge_env PrettyPrinterProg_env_43 init_env)) «v2»
    (Fun «v3»
       (Let (SOME «v1»)
          (App Opapp
             [App Opapp
                [Var (Long «Int» (Short «gcd»));
                 Let (SOME «k») (Var (Short «v2»))
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                      (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))]; Var (Short «v3»)])
          (If
             (Log Orelse (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
                (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 1)]))
             (Con (SOME (Short «Ratpair»)) [Var (Short «v2»); Var (Short «v3»)])
             (Con (SOME (Short «Ratpair»))
                [App (Arith (Div RoundDown) IntT) [Var (Short «v2»); Var (Short «v1»)];
                 App (Arith (Div RoundDown) IntT) [Var (Short «v3»); Var (Short «v1»)]])))) -/
def div_gcd_v : v :=
  Closure (merge_env RatProg_env (merge_env PrettyPrinterProg_env_43 init_env)) (mlit "v2") (ast.Fun (mlit "v3") (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Int") (Short (mlit "gcd"))), ast.Let (some (mlit "k")) (ast.Var (Short (mlit "v2"))) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "k")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Arith ast.Sub IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "k"))]) (ast.Var (Short (mlit "k"))))], ast.Var (Short (mlit "v3"))]) (ast.If (ast.Log Orelse (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)])) (ast.Con (some (Short (mlit "Ratpair"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]) (ast.Con (some (Short (mlit "Ratpair"))) [ast.App (ast.Arith (ast.Div RoundDown) IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith (ast.Div RoundDown) IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]]))))
/- HOL4: RatProg_env_0 = write «div_gcd» div_gcd_v RatProg_env -/
def RatProg_env_0 : sem_env v :=
  write (mlit "div_gcd") div_gcd_v RatProg_env
/- HOL4: rational_of_int_v =
  Closure
    (merge_env empty_env (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env))))
    «v1» (Con (SOME (Short «Ratpair»)) [Var (Short «v1»); Lit (IntLit 1)]) -/
def rational_of_int_v : v :=
  Closure (merge_env empty_env (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v1") (ast.Con (some (Short (mlit "Ratpair"))) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)])
/- HOL4: RatProg_env_1 = write «fromInt» rational_of_int_v empty_env -/
def RatProg_env_1 : sem_env v :=
  write (mlit "fromInt") rational_of_int_v empty_env
/- HOL4: pair_le_v =
  Closure
    (merge_env RatProg_env_1
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v6»
    (Fun «v5»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Ratpair»)) [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «Ratpair»)) [Pvar «v2»; Pvar «v1»],
                App (Test (Compare Leq) IntT)
                  [App (Arith Mul IntT) [Var (Short «v4»); Var (Short «v1»)];
                   App (Arith Mul IntT) [Var (Short «v2»); Var (Short «v3»)]])])])) -/
def pair_le_v : v :=
  Closure (merge_env RatProg_env_1 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v6") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]])])]))
/- HOL4: RatProg_env_2 = write «<=» pair_le_v RatProg_env_1 -/
def RatProg_env_2 : sem_env v :=
  write (mlit "<=") pair_le_v RatProg_env_1
/- HOL4: rat_geq_v =
  Closure
    (merge_env RatProg_env_2
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v1»
    (Fun «v2» (App Opapp [App Opapp [Var (Short «<=»); Var (Short «v2»)]; Var (Short «v1»)])) -/
def rat_geq_v : v :=
  Closure (merge_env RatProg_env_2 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "<=")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]))
/- HOL4: RatProg_env_3 = write «>=» rat_geq_v RatProg_env_2 -/
def RatProg_env_3 : sem_env v :=
  write (mlit ">=") rat_geq_v RatProg_env_2
/- HOL4: pair_lt_v =
  Closure
    (merge_env RatProg_env_3
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v6»
    (Fun «v5»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Ratpair»)) [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «Ratpair»)) [Pvar «v2»; Pvar «v1»],
                App (Test (Compare Lt) IntT)
                  [App (Arith Mul IntT) [Var (Short «v4»); Var (Short «v1»)];
                   App (Arith Mul IntT) [Var (Short «v2»); Var (Short «v3»)]])])])) -/
def pair_lt_v : v :=
  Closure (merge_env RatProg_env_3 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v6") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]])])]))
/- HOL4: RatProg_env_4 = write «<» pair_lt_v RatProg_env_3 -/
def RatProg_env_4 : sem_env v :=
  write (mlit "<") pair_lt_v RatProg_env_3
/- HOL4: rat_gre_v =
  Closure
    (merge_env RatProg_env_4
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v1»
    (Fun «v2» (App Opapp [App Opapp [Var (Short «<»); Var (Short «v2»)]; Var (Short «v1»)])) -/
def rat_gre_v : v :=
  Closure (merge_env RatProg_env_4 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]))
/- HOL4: RatProg_env_5 = write «>» rat_gre_v RatProg_env_4 -/
def RatProg_env_5 : sem_env v :=
  write (mlit ">") rat_gre_v RatProg_env_4
/- HOL4: pair_compare_v =
  Closure
    (merge_env RatProg_env_5
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v8»
    (Fun «v7»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Ratpair»)) [Pvar «v6»; Pvar «v5»],
            Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «Ratpair»)) [Pvar «v4»; Pvar «v3»],
                Let (SOME «v2») (App (Arith Mul IntT) [Var (Short «v6»); Var (Short «v3»)])
                  (Let (SOME «v1») (App (Arith Mul IntT) [Var (Short «v4»); Var (Short «v5»)])
                     (If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Var (Short «v1»)])
                        (Con (SOME (Short «Less»)) [])
                        (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v2»)])
                           (Con (SOME (Short «Greater»)) []) (Con (SOME (Short «Equal»)) [])))))])])) -/
def pair_compare_v : v :=
  Closure (merge_env RatProg_env_5 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v8") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Let (some (mlit "v2")) (ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v3"))]) (ast.Let (some (mlit "v1")) (ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v5"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]) (ast.Con (some (Short (mlit "Less"))) []) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Greater"))) []) (ast.Con (some (Short (mlit "Equal"))) [])))))])]))
/- HOL4: RatProg_env_6 = write «compare» pair_compare_v RatProg_env_5 -/
def RatProg_env_6 : sem_env v :=
  write (mlit "compare") pair_compare_v RatProg_env_5
/- HOL4: rat_min_v =
  Closure
    (merge_env RatProg_env_6
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v1»
    (Fun «v2»
       (If (App Opapp [App Opapp [Var (Short «<»); Var (Short «v1»)]; Var (Short «v2»)]) (Var (Short «v1»))
          (Var (Short «v2»)))) -/
def rat_min_v : v :=
  Closure (merge_env RatProg_env_6 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v1"))) (ast.Var (Short (mlit "v2")))))
/- HOL4: RatProg_env_7 = write «min» rat_min_v RatProg_env_6 -/
def RatProg_env_7 : sem_env v :=
  write (mlit "min") rat_min_v RatProg_env_6
/- HOL4: rat_max_v =
  Closure
    (merge_env RatProg_env_7
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v1»
    (Fun «v2»
       (If (App Opapp [App Opapp [Var (Short «>»); Var (Short «v1»)]; Var (Short «v2»)]) (Var (Short «v1»))
          (Var (Short «v2»)))) -/
def rat_max_v : v :=
  Closure (merge_env RatProg_env_7 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit ">")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v1"))) (ast.Var (Short (mlit "v2")))))
/- HOL4: RatProg_env_8 = write «max» rat_max_v RatProg_env_7 -/
def RatProg_env_8 : sem_env v :=
  write (mlit "max") rat_max_v RatProg_env_7
/- HOL4: pair_add_v =
  Closure
    (merge_env RatProg_env_8
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v6»
    (Fun «v5»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Ratpair»)) [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «Ratpair»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [Var (Short «div_gcd»);
                      App (Arith Add IntT)
                        [App (Arith Mul IntT) [Var (Short «v4»); Var (Short «v1»)];
                         App (Arith Mul IntT) [Var (Short «v2»); Var (Short «v3»)]]];
                   App (Arith Mul IntT) [Var (Short «v3»); Var (Short «v1»)]])])])) -/
def pair_add_v : v :=
  Closure (merge_env RatProg_env_8 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v6") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "div_gcd")), ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]]], ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]])])]))
/- HOL4: RatProg_env_9 = write «+» pair_add_v RatProg_env_8 -/
def RatProg_env_9 : sem_env v :=
  write (mlit "+") pair_add_v RatProg_env_8
/- HOL4: pair_sub_v =
  Closure
    (merge_env RatProg_env_9
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v6»
    (Fun «v5»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Ratpair»)) [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «Ratpair»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [Var (Short «div_gcd»);
                      App (Arith Sub IntT)
                        [App (Arith Mul IntT) [Var (Short «v4»); Var (Short «v1»)];
                         App (Arith Mul IntT) [Var (Short «v2»); Var (Short «v3»)]]];
                   App (Arith Mul IntT) [Var (Short «v3»); Var (Short «v1»)]])])])) -/
def pair_sub_v : v :=
  Closure (merge_env RatProg_env_9 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v6") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "div_gcd")), ast.App (ast.Arith ast.Sub IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]]], ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]])])]))
/- HOL4: RatProg_env_10 = write «-» pair_sub_v RatProg_env_9 -/
def RatProg_env_10 : sem_env v :=
  write (mlit "-") pair_sub_v RatProg_env_9
/- HOL4: rat_ainv_v =
  Closure
    (merge_env RatProg_env_10
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v1»
    (App Opapp [App Opapp [Var (Short «-»); App Opapp [Var (Short «fromInt»); Lit (IntLit 0)]]; Var (Short «v1»)]) -/
def rat_ainv_v : v :=
  Closure (merge_env RatProg_env_10 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "-")), ast.App Opapp [ast.Var (Short (mlit "fromInt")), ast.Lit (ast.IntLit 0)]], ast.Var (Short (mlit "v1"))])
/- HOL4: RatProg_env_11 = write «~» rat_ainv_v RatProg_env_10 -/
def RatProg_env_11 : sem_env v :=
  write (mlit "~") rat_ainv_v RatProg_env_10
/- HOL4: pair_mul_v =
  Closure
    (merge_env RatProg_env_11
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v6»
    (Fun «v5»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Ratpair»)) [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «Ratpair»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp [Var (Short «div_gcd»); App (Arith Mul IntT) [Var (Short «v4»); Var (Short «v2»)]];
                   App (Arith Mul IntT) [Var (Short «v3»); Var (Short «v1»)]])])])) -/
def pair_mul_v : v :=
  Closure (merge_env RatProg_env_11 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v6") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "div_gcd")), ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]], ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]])])]))
/- HOL4: RatProg_env_12 = write «*» pair_mul_v RatProg_env_11 -/
def RatProg_env_12 : sem_env v :=
  write (mlit "*") pair_mul_v RatProg_env_11
/- HOL4: pair_inv_v =
  Closure
    (merge_env RatProg_env_12
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Ratpair»)) [Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «Ratpair»))
           [If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 0)])
              (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «v1»)]) (Var (Short «v1»));
            Let (SOME «k») (Var (Short «v2»))
              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                 (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))])]) -/
def pair_inv_v : v :=
  Closure (merge_env RatProg_env_12 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Ratpair"))) [ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Arith ast.Sub IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v1"))]) (ast.Var (Short (mlit "v1"))), ast.Let (some (mlit "k")) (ast.Var (Short (mlit "v2"))) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "k")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Arith ast.Sub IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "k"))]) (ast.Var (Short (mlit "k"))))])])
/- HOL4: RatProg_env_13 = write «inv» pair_inv_v RatProg_env_12 -/
def RatProg_env_13 : sem_env v :=
  write (mlit "inv") pair_inv_v RatProg_env_12
/- HOL4: rat_div_v =
  Closure
    (merge_env RatProg_env_13
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v1»
    (Fun «v2»
       (App Opapp [App Opapp [Var (Short «*»); Var (Short «v1»)]; App Opapp [Var (Short «inv»); Var (Short «v2»)]])) -/
def rat_div_v : v :=
  Closure (merge_env RatProg_env_13 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "*")), ast.Var (Short (mlit "v1"))], ast.App Opapp [ast.Var (Short (mlit "inv")), ast.Var (Short (mlit "v2"))]]))
/- HOL4: RatProg_env_14 = write «/» rat_div_v RatProg_env_13 -/
def RatProg_env_14 : sem_env v :=
  write (mlit "/") rat_div_v RatProg_env_13
/- HOL4: tostring_v =
  Closure
    (merge_env RatProg_env_14
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Ratpair»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 1)])
           (App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v2»)])
           (App Strcat
              [Con (SOME (Short «::»))
                 [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v2»)];
                  Con (SOME (Short «::»))
                    [Lit (StrLit «/»);
                     Con (SOME (Short «::»))
                       [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]]))]) -/
def tostring_v : v :=
  Closure (merge_env RatProg_env_14 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.Var (Long (mlit "Int") (Short (mlit "toString"))), ast.Var (Short (mlit "v2"))]) (ast.App Strcat [ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Long (mlit "Int") (Short (mlit "toString"))), ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.StrLit (mlit "/")), ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Long (mlit "Int") (Short (mlit "toString"))), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "[]"))) []]]]]))])
/- HOL4: RatProg_env_15 = write «toString» tostring_v RatProg_env_14 -/
def RatProg_env_15 : sem_env v :=
  write (mlit "toString") tostring_v RatProg_env_14
/- HOL4: pp_rat_v =
  Closure
    (merge_env RatProg_env_15
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v1»
    (App Opapp [Var (Long «PrettyPrinter» (Short «token»)); App Opapp [Var (Short «toString»); Var (Short «v1»)]]) -/
def pp_rat_v : v :=
  Closure (merge_env RatProg_env_15 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v1") (ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "token"))), ast.App Opapp [ast.Var (Short (mlit "toString")), ast.Var (Short (mlit "v1"))]])
/- HOL4: RatProg_env_16 = write «pp_rat» pp_rat_v RatProg_env_15 -/
def RatProg_env_16 : sem_env v :=
  write (mlit "pp_rat") pp_rat_v RatProg_env_15
/- HOL4: pair_num_v =
  Closure
    (merge_env RatProg_env_16
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Ratpair»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def pair_num_v : v :=
  Closure (merge_env RatProg_env_16 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])
/- HOL4: RatProg_env_17 = write «numerator» pair_num_v RatProg_env_16 -/
def RatProg_env_17 : sem_env v :=
  write (mlit "numerator") pair_num_v RatProg_env_16
/- HOL4: pair_denom_v =
  Closure
    (merge_env RatProg_env_17
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Ratpair»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def pair_denom_v : v :=
  Closure (merge_env RatProg_env_17 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: RatProg_env_18 = write «denominator» pair_denom_v RatProg_env_17 -/
def RatProg_env_18 : sem_env v :=
  write (mlit "denominator") pair_denom_v RatProg_env_17
/- HOL4: pair_floor_v =
  Closure
    (merge_env RatProg_env_18
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Ratpair»)) [Pvar «v2»; Pvar «v1»],
         App (Arith (Div RoundDown) IntT) [Var (Short «v2»); Var (Short «v1»)])]) -/
def pair_floor_v : v :=
  Closure (merge_env RatProg_env_18 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Arith (ast.Div RoundDown) IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])])
/- HOL4: RatProg_env_19 = write «floor» pair_floor_v RatProg_env_18 -/
def RatProg_env_19 : sem_env v :=
  write (mlit "floor") pair_floor_v RatProg_env_18
/- HOL4: rat_int_ceiling_v =
  Closure
    (merge_env RatProg_env_19
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v2»
    (Let (SOME «v1») (App Opapp [Var (Short «floor»); Var (Short «v2»)])
       (If (App Equality [App Opapp [Var (Short «fromInt»); Var (Short «v1»)]; Var (Short «v2»)]) (Var (Short «v1»))
          (App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]))) -/
def rat_int_ceiling_v : v :=
  Closure (merge_env RatProg_env_19 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "floor")), ast.Var (Short (mlit "v2"))]) (ast.If (ast.App Equality [ast.App Opapp [ast.Var (Short (mlit "fromInt")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v1"))) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)])))
/- HOL4: RatProg_env_20 = write «ceiling» rat_int_ceiling_v RatProg_env_19 -/
def RatProg_env_20 : sem_env v :=
  write (mlit "ceiling") rat_int_ceiling_v RatProg_env_19
/- HOL4: pair_is_int_v =
  Closure
    (merge_env RatProg_env_20
       (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Ratpair»)) [Pvar «v2»; Pvar «v1»],App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 1)])]) -/
def pair_is_int_v : v :=
  Closure (merge_env RatProg_env_20 (merge_env empty_env (merge_env RatProg_env_0 (merge_env PrettyPrinterProg_env_43 init_env)))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Ratpair"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)])])
/- HOL4: RatProg_env_21 = write «is_int» pair_is_int_v RatProg_env_20 -/
def RatProg_env_21 : sem_env v :=
  write (mlit "is_int") pair_is_int_v RatProg_env_20
/- HOL4: RatProg_env_22 = write_mod «Rat» RatProg_env_21 empty_env -/
def RatProg_env_22 : sem_env v :=
  write_mod (mlit "Rat") RatProg_env_21 empty_env
/- HOL4: RatProg_env_23 = merge_env RatProg_env_22 PrettyPrinterProg_env_43 -/
def RatProg_env_23 : sem_env v :=
  merge_env RatProg_env_22 PrettyPrinterProg_env_43
/- HOL4: ∀ffi po.
    RatProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 9; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := pp_fun_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def RatProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 9, next_exn_stamp := 5, ptr_eq_oracle := pp_fun_po x.2}

private structure TemporaryCode where
  temp_tostring_code : ast.exp
  temp_rational_of_int_code : ast.exp
  temp_rat_min_code : ast.exp
  temp_rat_max_code : ast.exp
  temp_rat_int_ceiling_code : ast.exp
  temp_rat_gre_code : ast.exp
  temp_rat_geq_code : ast.exp
  temp_rat_div_code : ast.exp
  temp_rat_ainv_code : ast.exp
  temp_pp_rat_code : ast.exp
  temp_pair_sub_code : ast.exp
  temp_pair_num_code : ast.exp
  temp_pair_mul_code : ast.exp
  temp_pair_lt_code : ast.exp
  temp_pair_le_code : ast.exp
  temp_pair_is_int_code : ast.exp
  temp_pair_inv_code : ast.exp
  temp_pair_floor_code : ast.exp
  temp_pair_denom_code : ast.exp
  temp_pair_compare_code : ast.exp
  temp_pair_add_code : ast.exp
  temp_div_gcd_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: RatProg$@temp____tostring_code____ : exp -/
def temp_tostring_code : ast.exp := temporaryCode.temp_tostring_code
/- HOL4: RatProg$@temp____rational_of_int_code____ : exp -/
def temp_rational_of_int_code : ast.exp := temporaryCode.temp_rational_of_int_code
/- HOL4: RatProg$@temp____rat_min_code____ : exp -/
def temp_rat_min_code : ast.exp := temporaryCode.temp_rat_min_code
/- HOL4: RatProg$@temp____rat_max_code____ : exp -/
def temp_rat_max_code : ast.exp := temporaryCode.temp_rat_max_code
/- HOL4: RatProg$@temp____rat_int_ceiling_code____ : exp -/
def temp_rat_int_ceiling_code : ast.exp := temporaryCode.temp_rat_int_ceiling_code
/- HOL4: RatProg$@temp____rat_gre_code____ : exp -/
def temp_rat_gre_code : ast.exp := temporaryCode.temp_rat_gre_code
/- HOL4: RatProg$@temp____rat_geq_code____ : exp -/
def temp_rat_geq_code : ast.exp := temporaryCode.temp_rat_geq_code
/- HOL4: RatProg$@temp____rat_div_code____ : exp -/
def temp_rat_div_code : ast.exp := temporaryCode.temp_rat_div_code
/- HOL4: RatProg$@temp____rat_ainv_code____ : exp -/
def temp_rat_ainv_code : ast.exp := temporaryCode.temp_rat_ainv_code
/- HOL4: RatProg$@temp____pp_rat_code____ : exp -/
def temp_pp_rat_code : ast.exp := temporaryCode.temp_pp_rat_code
/- HOL4: RatProg$@temp____pair_sub_code____ : exp -/
def temp_pair_sub_code : ast.exp := temporaryCode.temp_pair_sub_code
/- HOL4: RatProg$@temp____pair_num_code____ : exp -/
def temp_pair_num_code : ast.exp := temporaryCode.temp_pair_num_code
/- HOL4: RatProg$@temp____pair_mul_code____ : exp -/
def temp_pair_mul_code : ast.exp := temporaryCode.temp_pair_mul_code
/- HOL4: RatProg$@temp____pair_lt_code____ : exp -/
def temp_pair_lt_code : ast.exp := temporaryCode.temp_pair_lt_code
/- HOL4: RatProg$@temp____pair_le_code____ : exp -/
def temp_pair_le_code : ast.exp := temporaryCode.temp_pair_le_code
/- HOL4: RatProg$@temp____pair_is_int_code____ : exp -/
def temp_pair_is_int_code : ast.exp := temporaryCode.temp_pair_is_int_code
/- HOL4: RatProg$@temp____pair_inv_code____ : exp -/
def temp_pair_inv_code : ast.exp := temporaryCode.temp_pair_inv_code
/- HOL4: RatProg$@temp____pair_floor_code____ : exp -/
def temp_pair_floor_code : ast.exp := temporaryCode.temp_pair_floor_code
/- HOL4: RatProg$@temp____pair_denom_code____ : exp -/
def temp_pair_denom_code : ast.exp := temporaryCode.temp_pair_denom_code
/- HOL4: RatProg$@temp____pair_compare_code____ : exp -/
def temp_pair_compare_code : ast.exp := temporaryCode.temp_pair_compare_code
/- HOL4: RatProg$@temp____pair_add_code____ : exp -/
def temp_pair_add_code : ast.exp := temporaryCode.temp_pair_add_code
/- HOL4: RatProg$@temp____div_gcd_code____ : exp -/
def temp_div_gcd_code : ast.exp := temporaryCode.temp_div_gcd_code


/- HOL4: (!r1. real_of_rat (f1 r1) = f2 (real_of_rat r1)) ==>
   !v. (RAT_TYPE --> RAT_TYPE) f1 v ==>
       (REAL_TYPE --> REAL_TYPE) f2 v -/
theorem RAT_RAT (f1 : rat → rat) (f2 : real → real) :
    (∀ r1, mlrat.real_of_rat (f1 r1) = f2 (mlrat.real_of_rat r1)) →
    ∀ w, Arrow RAT_TYPE RAT_TYPE f1 w → Arrow REAL_TYPE REAL_TYPE f2 w := by
  rintro he w hw x u ⟨a,ha,rfl⟩ rs po
  obtain ⟨e,t,m,q,y,h1,h2,h3⟩ := hw a u ha rs po
  refine ⟨e,t,m,q,y,h1,h2,?_⟩
  exact ⟨_,h3,he a⟩

/- HOL4: (!r1 r2. real_of_rat (f1 r1 r2) = f2 (real_of_rat r1) (real_of_rat r2)) ==>
   !v. (RAT_TYPE --> RAT_TYPE --> RAT_TYPE) f1 v ==>
       (REAL_TYPE --> REAL_TYPE --> REAL_TYPE) f2 v -/
theorem RAT_RAT_RAT (f1 : rat → rat → rat) (f2 : real → real → real) :
    (∀ r1 r2, mlrat.real_of_rat (f1 r1 r2) = f2 (mlrat.real_of_rat r1) (mlrat.real_of_rat r2)) →
    ∀ w, Arrow RAT_TYPE (Arrow RAT_TYPE RAT_TYPE) f1 w → Arrow REAL_TYPE (Arrow REAL_TYPE REAL_TYPE) f2 w := by
  rintro he w hw x u ⟨a,ha,rfl⟩ rs po
  obtain ⟨e,t,m,q,y,h1,h2,h3⟩ := hw a u ha rs po
  refine ⟨e,t,m,q,y,h1,h2,?_⟩
  rintro z v' ⟨b,hb,rfl⟩ rs' po'
  obtain ⟨e',t',m',q',y',h1',h2',h3'⟩ := h3 b v' hb rs' po'
  refine ⟨e',t',m',q',y',h1',h2',?_⟩
  exact ⟨_,h3',he a b⟩

/- HOL4: (!r1 r2. f1 r1 r2 <=> f2 (real_of_rat r1) (real_of_rat r2)) ==>
   !v. (RAT_TYPE --> RAT_TYPE --> BOOL) f1 v ==>
       (REAL_TYPE --> REAL_TYPE --> BOOL) f2 v -/
theorem RAT_RAT_BOOL (f1 : rat → rat → Prop) (f2 : real → real → Prop) :
    (∀ r1 r2, f1 r1 r2 ↔ f2 (mlrat.real_of_rat r1) (mlrat.real_of_rat r2)) →
    ∀ w, Arrow RAT_TYPE (Arrow RAT_TYPE BOOL) f1 w → Arrow REAL_TYPE (Arrow REAL_TYPE BOOL) f2 w := by
  rintro he w hw x u ⟨a,ha,rfl⟩ rs po
  obtain ⟨e,t,m,q,y,h1,h2,h3⟩ := hw a u ha rs po
  refine ⟨e,t,m,q,y,h1,h2,?_⟩
  rintro z v' ⟨b,hb,rfl⟩ rs' po'
  obtain ⟨e',t',m',q',y',h1',h2',h3'⟩ := h3 b v' hb rs' po'
  refine ⟨e',t',m',q',y',h1',h2',?_⟩
  rw [← propext (he a b)]
  assumption

/- HOL4: (!r1. (f1 r1) = f2 (real_of_rat r1)) ==>
   !v. (RAT_TYPE --> BOOL) f1 v ==>
       (REAL_TYPE --> BOOL) f2 v -/
theorem RAT_BOOL (f1 : rat → Prop) (f2 : real → Prop) :
    (∀ r1, f1 r1 = f2 (mlrat.real_of_rat r1)) →
    ∀ w, Arrow RAT_TYPE BOOL f1 w → Arrow REAL_TYPE BOOL f2 w := by
  rintro he w hw x u ⟨a,ha,rfl⟩ rs po
  obtain ⟨e,t,m,q,y,h1,h2,h3⟩ := hw a u ha rs po
  refine ⟨e,t,m,q,y,h1,h2,?_⟩
  rw [← he a]
  assumption

/- HOL4: (!r1. (f1 r1) = f2 (real_of_rat r1)) ==>
   !v. (RAT_TYPE --> INT) f1 v ==>
       (REAL_TYPE --> INT) f2 v -/
theorem RAT_INT (f1 : rat → Int) (f2 : real → Int) :
    (∀ r1, f1 r1 = f2 (mlrat.real_of_rat r1)) →
    ∀ w, Arrow RAT_TYPE INT f1 w → Arrow REAL_TYPE INT f2 w := by
  rintro he w hw x u ⟨a,ha,rfl⟩ rs po
  obtain ⟨e,t,m,q,y,h1,h2,h3⟩ := hw a u ha rs po
  refine ⟨e,t,m,q,y,h1,h2,?_⟩
  rw [← he a]
  assumption

/- HOL4: !m n. n <> 0 ==> gcd$gcd m n <= n -/
theorem gcd_LESS_EQ : ∀ m n, n ≠ 0 → gcd m n ≤ n := by
  intro m n h
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.gcd_dvd_right m n)

/- HOL4: 0 < n ==> ((m DIV n = 0) <=> m < n) -/
theorem DIV_EQ_0 (m n : Nat) : 0 < n → (m / n = 0 ↔ m < n) := by
  intro h
  exact ⟨fun he => Nat.lt_of_not_ge fun hn => Nat.not_le_of_gt (Nat.div_pos hn h) (Nat.le_of_eq he), Nat.div_eq_of_lt⟩

/- HOL4: (0 < m ==> 0 < m DIV gcd m n) /\ (0 < n ==> 0 < n DIV gcd m n) -/
theorem DIV_GCD_NONZERO (m n : Nat) :
    (0 < m → 0 < m / gcd m n) ∧ (0 < n → 0 < n / gcd m n) := by
  constructor
  · intro h
    exact Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_left m n)) (Nat.gcd_pos_of_pos_left n h)
  · intro h
    exact Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_right m n)) (Nat.gcd_pos_of_pos_right m h)

/- HOL4: 0 < (x:num) ==> (-&(x * y):int / &x = -&y) -/
theorem INT_NEG_DIV_FACTOR (x y : Nat) :
    0 < x → int_div (-((x * y : Nat) : Int)) (x : Int) = -(y : Int) := by
  intro h
  have hx : (x : Int) ≠ 0 := by omega
  rw [int_div, if_neg hx, Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.natCast_mul,
    ← Int.mul_neg, Int.mul_ediv_cancel_left _ hx]

/- HOL4: r = rat_of_int m / & n /\ n <> 0 ==>
    RATIONAL_TYPE (div_gcd m n) v ==> RAT_TYPE r v -/
theorem PAIR_TYPE_IMP_RAT_TYPE (r : rat) (m : Int) (n : Nat) (w : v) :
    r = rat_div (rat_of_int m) (rat_of_num n) ∧ n ≠ 0 →
    RATIONAL_TYPE (div_gcd m n) w → RAT_TYPE r w := by
  rintro ⟨rfl,hn⟩ h
  let q := Rat.normalize m n hn
  refine ⟨q.num,q.den,?_,q.reduced,q.den_nz,?_⟩
  · rw [Aux.M6PartB.castDen _ _ hn, Aux.M6PartB.castDen _ _ q.den_nz, Rat.num_divInt_den]
    exact Aux.M6PartB.normRat _ _ hn
  · suffices he : div_gcd m n = RatPair q.num q.den by rw [← he]; exact h
    have hg := Nat.gcd_pos_of_pos_right m.natAbs (Nat.pos_of_ne_zero hn)
    unfold div_gcd num_of_int q
    rw [Rat.normalize_eq]
    dsimp only
    split
    · have he : Nat.gcd m.natAbs n = 1 := by omega
      simp [he]
    · rw [int_div,if_neg (by omega),Int.fdiv_eq_ediv_of_nonneg _ (by omega)]

/- HOL4: !r. ?f. abs_rat f = r -/
theorem abs_rat_ONTO : ∀ r, ∃ f, abs_rat f = r := by
  intro r
  refine ⟨(r.num,⟨r.den,Nat.pos_of_ne_zero r.den_nz⟩), ?_⟩
  unfold abs_rat
  simp only [← Rat.intCast_natCast, ← Rat.divInt_eq_div]
  exact (Rat.mk_eq_divInt (nz := r.den_nz) (c := r.reduced)).symm

/- HOL4: !(x:rat). - x = 0 - x -/
theorem rat_neg_lem : ∀ x : rat, -x = 0 - x := by
  intro x; grind

/- HOL4: real_of_rat r ≠ 0 ⇒ r ≠ 0 -/
theorem real_of_rat_eq_0 (r : rat) : mlrat.real_of_rat r ≠ 0 → r ≠ 0 := by
  intro h he
  apply h
  rw [he]
  exact mlrat.real_of_rat_int 0

/- HOL4: !v. (∀v1 v2. PRECONDITION (rat_div_side v1 v2) ⇒
               (Eq RAT_TYPE v1 --> Eq RAT_TYPE v2 --> RAT_TYPE) (/) v) ==>
      PRECONDITION (r ≠ 0) ⇒ (REAL_TYPE --> Eq REAL_TYPE r --> REAL_TYPE) (/) v -/
theorem Eval_REAL_DIV_lemma (r : real) :
    ∀ w, (∀ v1 v2, PRECONDITION (rat_div_side v1 v2) →
      Arrow (ml_translator.Eq RAT_TYPE v1) (Arrow (ml_translator.Eq RAT_TYPE v2) RAT_TYPE) rat_div w) →
    PRECONDITION (r ≠ 0) →
    Arrow REAL_TYPE (Arrow (ml_translator.Eq REAL_TYPE r) REAL_TYPE) (· / ·) w := by
  intro w h hr
  have hex : ∃ b : rat, b ≠ 0 ∧ (∀ z, REAL_TYPE r z → RAT_TYPE b z ∧ mlrat.real_of_rat b = r) := by
    by_cases he : ∃ z, REAL_TYPE r z
    · obtain ⟨_,b,_,rfl⟩ := he
      refine ⟨b, real_of_rat_eq_0 _ hr, ?_⟩
      rintro z ⟨a,ha,he⟩
      rw [mlrat.real_of_rat_eq] at he
      subst a
      exact ⟨ha,rfl⟩
    · exact ⟨1,by grind,fun z hz => False.elim (he ⟨z,hz⟩)⟩
  obtain ⟨b,hb,hb'⟩ := hex
  rintro _ u ⟨a,ha,rfl⟩ rs po
  obtain ⟨e,t,m,q,y,h1,h2,h3⟩ := h a b hb a u ⟨rfl,ha⟩ rs po
  refine ⟨e,t,m,q,y,h1,h2,?_⟩
  rintro _ z ⟨rfl,hz⟩ rs' po'
  obtain ⟨hbz,he⟩ := hb' z hz
  obtain ⟨e',t',m',q',y',h4,h5,h6⟩ := h3 b z ⟨rfl,hbz⟩ rs' po'
  exact ⟨e',t',m',q',y',h4,h5,_,h6,by rw [mlrat.real_of_rat_div _ _ hb,he]⟩

/-- `Num` on a nonnegative integer (the only case the proofs below use). -/
private theorem num_spec_rat {i : Int} (hp : 0 ≤ i) : i = (Num i : Int) := by
  have h' := Classical.epsilon_spec (p := fun n : Nat => if 0 ≤ i then i = (n : Int) else i = -(n : Int))
    ⟨i.toNat, by simp only [if_pos hp]; omega⟩
  simp only [if_pos hp] at h'
  unfold Num; simp only [if_pos hp]; exact h'

/- HOL4: (RATIONAL_TYPE --> STRING_TYPE) toString v ⇒
  (REAL_TYPE --> STRING_TYPE) real_to_str v -/
theorem real_to_str_lemma (w : v) :
    Arrow RATIONAL_TYPE STRING_TYPE mlrat.toString w →
    Arrow REAL_TYPE STRING_TYPE real_to_str w := by
  rintro h _ u ⟨x,⟨n,d,he,hc,hd,hw⟩,rfl⟩
  have hx : mlrat.real_to_rational (mlrat.real_of_rat x) = RatPair n d := by
    change mlrat.real_to_rational (real_of_int x.num / real_of_num x.den) = _
    rw [Aux.M6PartB.embed]
    unfold real_to_rational
    rw [Aux.M6PartB.chooseRat]
    rw [he,Aux.M6PartB.castDen _ _ hd,← Rat.mk_eq_divInt (nz := hd) (c := hc)]
  unfold real_to_str
  rw [hx]
  exact h _ u hw

end RatProg

open HOL Classical mlstring ast «namespace» semanticPrimitives ml_prog mlint IntProg RatProg
open ml_translator hiding Eq And
namespace Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β : Type}

theorem listStart (A : α → v → Prop) (e : sem_env v)
    (h : nsLookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0)) :
    Eval e (Con (some (Short (mlit "[]"))) []) (LIST_TYPE A []) := by
  apply Eval_Con _ _ _ [] (TypeStamp (mlit "[]") 1 0)
  refine ⟨h,trivial,?_⟩
  intro xs hx
  cases xs <;> simp_all [LIST_REL,LIST_TYPE]

theorem listPush {A : α → v → Prop} {e : sem_env v} {a : α} {l : List α} {x y : exp}
    (h : nsLookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (hx : Eval e x (A a)) (hy : Eval e y (LIST_TYPE A l)) :
    Eval e (Con (some (Short (mlit "::"))) [x,y]) (LIST_TYPE A (a::l)) := by
  apply Eval_Con _ _ _ [(A a,x),(LIST_TYPE A l,y)] (TypeStamp (mlit "::") 1 1)
  refine ⟨h,⟨hx,hy,trivial⟩,?_⟩
  intro xs he
  cases xs with
  | nil => contradiction
  | cons b xs =>
    cases xs with
    | nil => simp [LIST_REL] at he
    | cons t xs =>
      cases xs <;> simp [LIST_REL] at he
      exact ⟨b,t,rfl,he⟩

theorem digitEval {e : sem_env v} {x : exp} {n : Nat}
    (h : nsLookup e.v (Short (mlit "tochar")) = some tochar_v)
    (hx : Eval e x (NUM n)) (hn : n < 10) :
    Eval e (App Opapp [Var (Short (mlit "tochar")),x]) (CHAR (toChar n)) := by
  apply Eval_Arrow (fun _ : Unit => NUM n) CHAR (fun _ => toChar n) _ _ _ () _ hx
  apply Eval_Var_Short _ tochar_v _ _ _ h
  intro _
  apply closureEval
  intro w hw
  apply ifEval (Eval_NUM_LESS _ _ _ n 10 (Eval_Var_Short _ w hw _ _ (by rw [shortLookup]; rfl)) (Eval_Val_NUM _ 10))
  · intro _
    rw [toChar,if_pos hn]
    apply Eval_Chr
    · exact Eval_NUM_ADD _ _ _ _ _ (Eval_Ord _ _ _ (Eval_Val_CHAR _ (CHR 48)))
        (Eval_Var_Short _ w hw _ _ (by rw [shortLookup]; rfl))
    · change 48 + n < 256; omega
  · exact fun h => (h hn).elim

theorem digitStep (i j k : Nat) (acc : HOL.string) (hj : j ≠ 0) (h : ¬ (k < 10 ∧ i = 0)) :
    num_to_chars i j k acc = num_to_chars i (j-1) (k/10) (toChar (k%10)::acc) := by
  cases j with
  | zero => contradiction
  | succ j =>
    have eq : i * 10^(j+1) = i * 10^j * 10 := by rw [Nat.pow_succ,Nat.mul_assoc]
    have pos : 10 ≤ k+i*10^(j+1) := by
      by_cases hi : i = 0
      · omega
      have hj' : 0 < 10^j := Nat.pow_pos (by decide)
      have := Nat.mul_pos (show 0 < i by omega) hj'
      omega
    unfold num_to_chars num_to_dec_string n2s
    rw [n2l]
    rw [eq]
    simp [show ¬k+i*10^j*10 < 10 by omega]
    rw [show (k+i*10^j*10)/10 = k/10+i*10^j by omega]
    simp [HEX,toChar,show k%10 < 10 by omega]
    rfl

def returnsOne (P Q : v → Prop) := Arrow (fun _ : Unit => P) (fun _ => Q) (_root_.id : Unit → Unit)

theorem useOne {env : sem_env v} {a b : exp} {P Q : v → Prop}
    (ha : Eval env a (returnsOne P Q)) (hb : Eval env b P) :
    Eval env (App Opapp [a,b]) Q :=
  Eval_Arrow (fun _ : Unit => P) (fun _ => Q) _root_.id _ _ _ () ha hb

def charsSpec (i j k : Nat) (l : HOL.string) :=
  returnsOne (NUM i) (returnsOne (NUM j) (returnsOne (NUM k)
    (returnsOne (LIST_TYPE CHAR l) (LIST_TYPE CHAR (num_to_chars i j k l)))))

theorem charsEval {i j k : Nat} {l : HOL.string} {e : sem_env v} {x y z w : exp}
    (ih : charsSpec i j k l num_to_chars_v)
    (hl : nsLookup e.v (Short (mlit "num_to_chars")) = some num_to_chars_v)
    (hi : Eval e x (NUM i)) (hj : Eval e y (NUM j)) (hk : Eval e z (NUM k))
    (hacc : Eval e w (LIST_TYPE CHAR l)) :
    Eval e (App Opapp [App Opapp [App Opapp [App Opapp [Var (Short (mlit "num_to_chars")),x],y],z],w])
      (LIST_TYPE CHAR (num_to_chars i j k l)) :=
  useOne (useOne (useOne (useOne (Eval_Var_Short _ num_to_chars_v ih _ _ hl) hi) hj) hk) hacc

theorem charsArrow (i j k : Nat) (l : HOL.string) : charsSpec i j k l num_to_chars_v := by
  induction i,j,k,l using num_to_chars_side.induct
  all_goals
    intro u1 x hx rs po
    unfold num_to_chars_v
    apply returnFun
    intro u2
    apply closureEval
    intro y hy
    apply Eval_Fun
    intro z u3 hz
    apply Eval_Fun
    intro w u4 hw
    dsimp only
  case case1 i k l ih =>
    apply ifEval (Eval_NUM_EQ _ _ _ 0 0 (Eval_Var_Short _ y hy _ _ (by rw [shortLookup]; rfl)) (Eval_Val_NUM _ 0))
    · intro _
      rw [show num_to_chars i 0 k l = num_to_chars (i/100000000) exp_for_dec_enc (i%100000000+k) l by
        unfold num_to_chars
        congr 2
        change k + i*1 = _ + i/100000000 * 100000000
        omega]
      apply charsEval ih
      · rw [shortLookup]; rfl
      · exact Eval_NUM_DIV _ _ _ i 100000000 (Eval_Var_Short _ x hx _ _ (by rw [shortLookup]; rfl)) (Eval_Val_NUM _ _) (by unfold PRECONDITION; decide)
      · apply Eval_Var_Short (NUM exp_for_dec_enc) (NUM_v exp_for_dec_enc) rfl; rw [shortLookup]; rfl
      · exact Eval_NUM_ADD _ _ _ _ _ (Eval_NUM_MOD _ _ _ i 100000000
          (Eval_Var_Short _ x hx _ _ (by rw [shortLookup]; rfl)) (Eval_Val_NUM _ _) (by unfold PRECONDITION; decide))
          (Eval_Var_Short _ z hz _ _ (by rw [shortLookup]; rfl))
      · apply Eval_Var_Short _ w hw; rw [shortLookup]; rfl
    · exact fun h => (h rfl).elim
  all_goals
    apply ifEval (Eval_NUM_EQ _ _ _ _ 0 (Eval_Var_Short _ y hy _ _ (by rw [shortLookup]; rfl)) (Eval_Val_NUM _ 0))
    · intro; contradiction
    intro hn0
    apply ifEval (Eval_And _ _ _ True True _ _ ⟨fun _ => Eval_NUM_LESS _ _ _ _ 10
        (Eval_Var_Short _ z hz _ _ (by rw [shortLookup]; rfl)) (Eval_Val_NUM _ 10),
        fun _ => Eval_NUM_EQ _ _ _ _ 0 (Eval_Var_Short _ x hx _ _ (by rw [shortLookup]; rfl)) (Eval_Val_NUM _ 0)⟩
        ⟨trivial,fun _ => trivial⟩)
    all_goals intro hcond; try contradiction
  case case2 i j k l hj hi =>
    rw [show num_to_chars i j k l = toChar k :: l by
      rw [hi.2]; simp [num_to_chars,num_to_dec_string,n2s]
      rw [n2l]; simp [hi.1,HEX,toChar,Nat.mod_eq_of_lt hi.1]; rfl]
    apply listPush
    · rw [shortLookup]; rfl
    · apply digitEval _ _ hi.1
      · rw [shortLookup]; rfl
      · apply Eval_Var_Short _ z hz; rw [shortLookup]; rfl
    · apply Eval_Var_Short _ w hw; rw [shortLookup]; rfl
  case case3 i j k l hj hi ih =>
    rw [digitStep i j k l hj hi]
    apply charsEval ih
    · rw [shortLookup]; rfl
    · apply Eval_Var_Short _ x hx; rw [shortLookup]; rfl
    · exact Eval_NUM_SUB _ _ _ 1 j (Eval_Var_Short _ y hy _ _ (by rw [shortLookup]; rfl)) (Eval_Val_NUM _ _) (show 1 ≤ j by omega)
    · exact Eval_NUM_DIV _ _ _ k 10 (Eval_Var_Short _ z hz _ _ (by rw [shortLookup]; rfl)) (Eval_Val_NUM _ _) (by unfold PRECONDITION; decide)
    · apply listPush
      · rw [shortLookup]; rfl
      · apply digitEval _ _ (Nat.mod_lt k (by decide))
        · rw [shortLookup]; rfl
        · exact Eval_NUM_MOD _ _ _ k 10 (Eval_Var_Short _ z hz _ _ (by rw [shortLookup]; rfl)) (Eval_Val_NUM _ _) (by unfold PRECONDITION; decide)
      · apply Eval_Var_Short _ w hw; rw [shortLookup]; rfl

theorem intCharsArrow : Arrow CHAR (Arrow INT STRING_TYPE) int_to_string int_to_string_v := by
  intro c
  apply closureEval
  intro cv hc
  apply Eval_Fun
  intro iv i hi
  apply ifEval (Eval_INT_LESS_EQ _ _ _ 0 i (Eval_Val_INT _ _) (Eval_Var_Short _ iv hi _ _ (by rw [shortLookup]; rfl)))
  · intro hp
    rw [int_to_string,if_pos hp]
    apply Eval_implode
    apply charsEval (charsArrow (Num i) 0 0 [])
    · rw [shortLookup]; rfl
    · have he : i = (Num i : Int) := num_spec_rat (by omega)
      apply Eval_Var_Short _ iv
      · change INT (Num i) iv; rw [← he]; exact hi
      · rw [shortLookup]; rfl
    · exact Eval_Val_NUM _ 0
    · exact Eval_Val_NUM _ 0
    · apply listStart; rw [shortLookup]; rfl
  · intro hn
    rw [int_to_string,if_neg hn]
    apply Eval_implode
    apply listPush
    · rw [shortLookup]; rfl
    · apply Eval_Var_Short _ cv hc; rw [shortLookup]; rfl
    apply charsEval (charsArrow i.natAbs 0 0 [])
    · rw [shortLookup]; rfl
    · apply Eval_Let INT NUM Int.natAbs _ _ _ _ i
      refine ⟨Eval_Var_Short _ iv hi _ _ (by rw [shortLookup]; rfl),?_⟩
      intro v hv
      apply ifEval (Eval_INT_LESS _ _ _ i 0 (Eval_Var_Short _ v hv _ _ (by rw [shortLookup]; rfl)) (Eval_Val_INT _ _))
      · intro _
        change Eval _ _ (INT (i.natAbs : Int))
        rw [show (i.natAbs : Int) = 0-i by omega]
        exact Eval_INT_SUB _ _ _ _ _ (Eval_Val_INT _ _) (Eval_Var_Short _ v hv _ _ (by rw [shortLookup]; rfl))
      · intro; omega
    · exact Eval_Val_NUM _ 0
    · exact Eval_Val_NUM _ 0
    · apply listStart; rw [shortLookup]; rfl

theorem integerArrow : Arrow INT STRING_TYPE mlint.toString IntProg.tostring_v := by
  intro i
  apply closureEval
  intro x hx
  apply Eval_Arrow INT STRING_TYPE (int_to_string (chr '~')) _ _ _ i
  · apply Eval_Arrow CHAR (Arrow INT STRING_TYPE) int_to_string _ _ _ (chr '~')
    · apply Eval_Var_Short _ _ intCharsArrow; rw [shortLookup]; rfl
    · exact Eval_Val_CHAR _ (CHR 126)
  · apply Eval_Var_Short _ x hx; rw [shortLookup]; rfl

theorem moduleLookup (e : «namespace» mlstring mlstring α) (m k : mlstring) :
    nsLookup e (Long m (Short k)) =
      match nameFind m (match e with | .Bind _ l => l) with
      | none => none
      | some n => nameFind k (match n with | .Bind l _ => l) := by
  cases e with
  | Bind l ms =>
    rw [nsLookup]
    have h : ALOOKUP ms m = nameFind m ms :=
      shortLookup («namespace».Bind ms [] : «namespace» mlstring mlstring _) m
    rw [h]
    cases nameFind m ms with
    | none => rfl
    | some n => exact shortLookup n k

theorem matchRat {e : sem_env v} {a : exp} {u w : v} {Q : v → Prop}
    (hc : nsLookup e.c (Short (mlit "Ratpair")) = some (2,TypeStamp (mlit "Ratpair") 8 0))
    (hx : nsLookup e.v (Short (mlit "v3")) = some (Conv (some (TypeStamp (mlit "Ratpair") 8 0)) [u,w]))
    (h : Eval {e with v := nsAppend (alist_to_ns [(mlit "v1",w),(mlit "v2",u)]) e.v} a Q) :
    Eval e (Mat (Var (Short (mlit "v3"))) [(Pcon (some (Short (mlit "Ratpair")))
      [Pvar (mlit "v2"),Pvar (mlit "v1")],a)]) Q := by
  intro rs po
  obtain ⟨res,more,po',⟨he,k,l,hr⟩,hq⟩ := h rs po
  refine ⟨res,more,po',⟨he,k,l,?_⟩,hq⟩
  rw [evaluate.evaluate.eq_12,(evaluate.fix_clock_evaluate _ _ _ []).1,evaluate.evaluate,hx]
  simp [HD,MAP,can_pmatch_all,pmatch,pmatch_list,hc,same_type,same_ctor,LENGTH,
    evaluate.evaluate_match,pat_bindings,pats_bindings,ALL_DISTINCT,
    show mlit "v1" ≠ mlit "v2" by (intro he; cases he)]
  exact hr

theorem rationalArrow : Arrow RATIONAL_TYPE STRING_TYPE mlrat.toString RatProg.tostring_v := by
  intro r
  cases r with
  | RatPair i n =>
    apply closureEval
    rintro v ⟨u,w,rfl,hu,hw⟩
    apply matchRat (u := u) (w := w)
    · rw [shortLookup]; rfl
    · rw [shortLookup]; rfl
    apply ifEval (Eval_NUM_EQ _ _ _ n 1 (Eval_Var_Short _ w hw _ _ (by rw [shortLookup]; rfl)) (Eval_Val_NUM _ _))
    · intro hn
      rw [mlrat.toString,if_pos hn]
      apply Eval_Arrow INT STRING_TYPE mlint.toString _ _ _ i
      · apply Eval_Var_Long _ _ integerArrow; rw [moduleLookup]; rfl
      · apply Eval_Var_Short _ _ hu; rw [shortLookup]; rfl
    · intro hn
      rw [mlrat.toString,if_neg hn]
      apply Eval_concat
      apply listPush
      · rw [shortLookup]; rfl
      · apply Eval_Arrow INT STRING_TYPE mlint.toString _ _ _ i
        · apply Eval_Var_Long _ _ integerArrow; rw [moduleLookup]; rfl
        · apply Eval_Var_Short _ _ hu; rw [shortLookup]; rfl
      apply listPush
      · rw [shortLookup]; rfl
      · exact Eval_Val_STRING _ _
      apply listPush
      · rw [shortLookup]; rfl
      · apply Eval_Arrow INT STRING_TYPE mlint.toString _ _ _ n
        · apply Eval_Var_Long _ _ integerArrow; rw [moduleLookup]; rfl
        · apply Eval_Var_Short (INT n) w hw; rw [shortLookup]; rfl
      · apply listStart; rw [shortLookup]; rfl

end Aux.M6PartB

namespace RatProg
open ml_translator mlrat
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- HOL4: (REAL_TYPE --> STRING_TYPE) real_to_str tostring_v -/
theorem real_to_str_v_thm : Arrow REAL_TYPE STRING_TYPE real_to_str tostring_v := by
  exact real_to_str_lemma _ Aux.M6PartB.rationalArrow

/- HOL4: rat_of_int n * &(m:num) = rat_of_int (n * &m) ∧
  &(m:num) * rat_of_int n = rat_of_int (&m * n) -/
theorem rat_of_int_MUL_num (n : Int) (m : Nat) :
    rat_of_int n * rat_of_num m = rat_of_int (n * (m : Int)) ∧
    rat_of_num m * rat_of_int n = rat_of_int ((m : Int) * n) := by
  simp [rat_of_int,rat_of_num,Rat.intCast_mul,Rat.intCast_natCast]

/- HOL4: SGN n * ABS n = n -/
theorem SGN_ABS (n : Int) : SGN n * ABS n = n := by
  unfold SGN ABS
  split <;> split <;> simp_all <;> grind

/- HOL4: &Num(ABS n) = ABS n -/
theorem Int_Num_ABS (n : Int) : (Num (ABS n) : Int) = ABS n := by
  have h : 0 ≤ ABS n := by unfold ABS; split <;> omega
  exact (num_spec_rat h).symm

/- HOL4: x ≤ y ∧ x ≥ 0 ⇒
  Num x ≤ Num y -/
theorem Num_le (x y : Int) : x ≤ y ∧ x ≥ 0 → Num x ≤ Num y := by
  rintro ⟨h,hx⟩
  have he : ∀ z : Int, 0 ≤ z → z = (Num z : Int) :=
    fun z hz => num_spec_rat hz
  have := he x hx
  have := he y (by omega)
  omega

/- HOL4: x int_divides y ⇒
  x int_divides (ABS y) -/
theorem int_divides_ABS (x y : Int) : int_divides x y → int_divides x (ABS y) := by
  rintro ⟨k,rfl⟩
  unfold ABS
  split
  · exact ⟨-k, by rw [Int.neg_mul]⟩
  · exact ⟨k,rfl⟩

/- HOL4: gcd (Num (ABS n)) d = 1 ∧ 0 < d ⇒
  RATN (rat_of_int n / &d) = n ∧
  RATD (rat_of_int n / &d) = d -/
theorem gcd_RATND (n : Int) (d : Nat) :
    gcd (Num (ABS n)) d = 1 ∧ 0 < d →
    RATN (rat_div (rat_of_int n) (rat_of_num d)) = n ∧
    RATD (rat_div (rat_of_int n) (rat_of_num d)) = d := by
  rintro ⟨hc,hd⟩
  exact Aux.M6PartB.castRed n d hc (by omega)

/- HOL4: RAT_INT_FLOOR r =
  RATN r / & RATD r -/
theorem RAT_INT_FLOOR_compute (r : rat) : RAT_INT_FLOOR r = int_div (RATN r) (RATD r : Int) := by
  have hu (j : Int) : (real_of_int j ≤ mlrat.real_of_rat r ∧ mlrat.real_of_rat r < real_of_int (j+1)) ↔ j = r.floor := by
    change (¬ mlrat.real_of_rat r < real_of_int j) ∧ _ ↔ _
    simp only [mlrat.real_of_rat,RATN,RATD,Aux.M6PartB.embed]
    simp only [real_of_int,rat_of_int, Aux.M6PartB.cutLt]
    have h1 := Rat.floor_le r
    have h2 := Rat.lt_floor_add_one r
    have h3 := Rat.intCast_lt_intCast (a := j) (b := r.floor+1)
    have h4 := Rat.intCast_lt_intCast (a := r.floor) (b := j+1)
    grind
  have hh := (hu _).mp (Classical.epsilon_spec (p := fun j => real_of_int j ≤ mlrat.real_of_rat r ∧ mlrat.real_of_rat r < real_of_int (j+1)) ⟨r.floor,(hu _).mpr rfl⟩)
  have hd := r.den_nz
  rw [RAT_INT_FLOOR,INT_FLOOR,hh,Rat.floor_def,int_div,RATN,RATD,if_neg (by omega), Int.fdiv_eq_ediv_of_nonneg _ (by omega)]

/- HOL4: RAT_INT_CEILING r =
  let i = RAT_INT_FLOOR r in
    if rat_of_int i = r then i else i + 1 -/
theorem RAT_INT_CEILING_compute (r : rat) :
    RAT_INT_CEILING r =
      (let i := RAT_INT_FLOOR r
       if rat_of_int i = r then i else i + 1) := by
  have he (q : rat) : RAT_INT_FLOOR q = q.floor := by
    rw [RAT_INT_FLOOR_compute,RATD,RATN,int_div,if_neg (by have := q.den_nz; omega),
      Int.fdiv_eq_ediv_of_nonneg _ (by omega),Rat.floor_def]
  unfold RAT_INT_CEILING INT_CEILING
  rw [← real_of_rat_ainv]
  change -RAT_INT_FLOOR (-r) = _
  rw [he,he]
  dsimp only [rat_of_int]
  have := Rat.floor_le r
  have := Rat.lt_floor_add_one r
  have := Rat.floor_le (-r)
  have := Rat.lt_floor_add_one (-r)
  split
  · rename_i heq
    have hn : -r = ((-r.floor : Int) : Rat) := by rw [Rat.intCast_neg, heq]
    rw [hn, Rat.floor_intCast, Int.neg_neg]
  · have hl := (Rat.intCast_lt_intCast (a := (-r).floor) (b := -r.floor)).mp (by grind)
    have hu := (Rat.intCast_lt_intCast (a := -(-r).floor) (b := r.floor+2)).mp (by grind)
    omega

/- HOL4: RAT_is_int x ⇔ RATD x = 1 -/
theorem RAT_is_int_compute (x : rat) : RAT_is_int x ↔ RATD x = 1 := by
  constructor
  · intro h
    rw [show x = _ from h]
    exact Rat.den_intCast _
  · intro h
    have he : x = rat_of_int x.num := by
      have he := Rat.num_divInt_den x
      rw [show x.den = 1 from h] at he
      rw [Rat.divInt_eq_div] at he
      unfold rat_of_int
      grind
    unfold RAT_is_int RAT_INT_FLOOR
    rw [he,← mlrat.real_of_int_of_rat,mlrat.INT_FLOOR_real_of_int]

/- HOL4: EqualityType RAT_TYPE -/
theorem EqualityType_RAT_TYPE : EqualityType RAT_TYPE := by
  refine ⟨?_,?_,?_⟩
  · rintro _ u ⟨n,d,_,_,_,hr⟩
    rw [RATIONAL_TYPE] at hr
    rcases hr with ⟨x,y,rfl,hx,hy⟩
    rw [show x = _ from hx,show y = _ from hy]
    simp [no_closures, INT_v, NUM_v]
  · rintro _ u _ w ⟨⟨n,d,rfl,hc,hd,hr⟩,⟨n',d',rfl,hc',hd',hr'⟩⟩
    rw [RATIONAL_TYPE] at hr hr'
    rcases hr with ⟨x,y,rfl,hx,hy⟩
    rcases hr' with ⟨a,b,rfl,ha,hb⟩
    rw [show x = _ from hx,show y = _ from hy,show a = _ from ha,show b = _ from hb]
    simp only [INT_v, NUM_v, v.Conv.injEq,List.cons.injEq,v.Litv.injEq]
    constructor
    · simp; grind
    · intro he
      obtain ⟨rfl,rfl⟩ := mlrat.rat_of_int_eq n n' d d' ⟨by rw [Aux.M6PartB.numAbs]; exact hc,hd,
        by rw [Aux.M6PartB.numAbs]; exact hc',hd',he⟩
      simp
  · rintro _ u _ w ⟨⟨n,d,_,_,_,hr⟩,⟨n',d',_,_,_,hr'⟩⟩
    rw [RATIONAL_TYPE] at hr hr'
    rcases hr with ⟨x,y,rfl,hx,hy⟩
    rcases hr' with ⟨a,b,rfl,ha,hb⟩
    rw [show x = _ from hx,show y = _ from hy,show a = _ from ha,show b = _ from hb]
    simp [types_match,types_match_list,ctor_same_type,same_type,lit_same_type,INT_v,NUM_v]

/- HOL4: EqualityType REAL_TYPE -/
theorem EqualityType_REAL_TYPE : EqualityType REAL_TYPE := by
  obtain ⟨h1,h2,h3⟩ := EqualityType_RAT_TYPE
  refine ⟨?_,?_,?_⟩
  · rintro x u ⟨a,h,_⟩
    exact h1 a u h
  · rintro _ u _ w ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
    rw [mlrat.real_of_rat_eq]
    exact h2 a u b w ⟨ha,hb⟩
  · rintro _ u _ w ⟨⟨a,ha,_⟩,⟨b,hb,_⟩⟩
    exact h3 a u b w ⟨ha,hb⟩

end RatProg
