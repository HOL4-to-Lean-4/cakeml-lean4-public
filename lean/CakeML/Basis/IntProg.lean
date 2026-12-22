import CakeML.Basis.Pure.Mlint
import CakeML.Basis.MlbasicsProg

noncomputable section
open Classical
namespace IntProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open mlbasicsProg 
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: Int_plus = $+ -/
def Int_plus (x y : Int) := x + y
/- HOL4: Int_minus = $- -/
def Int_minus (x y : Int) := x - y
/- HOL4: Int_times = $* -/
def Int_times (x y : Int) := x * y
/- HOL4: Int_lt = $< -/
def Int_lt (x y : Int) := x < y
/- HOL4: Int_gt = $> -/
def Int_gt (x y : Int) := x > y
/- HOL4: Int_le = $<= -/
def Int_le (x y : Int) := x ≤ y
/- HOL4: Int_ge = $>= -/
def Int_ge (x y : Int) := x ≥ y
/- HOL4: Int_div = $/ -/
def Int_div (x y : Int) := int_div x y
/- HOL4: Int_mod = $% -/
def Int_mod (x y : Int) := int_mod x y
/- HOL4: Int_quot = $quot -/
def Int_quot (x y : Int) := int_quot x y
/- HOL4: Int_rem = $rem -/
def Int_rem (x y : Int) := int_rem x y
/- HOL4: Int_uminus = (λi. -i) -/
def Int_uminus (x : Int) := -x
/- HOL4: ∀v1 v2. int_div_side v1 v2 ⇔ v2 ≠ 0 -/
def int_div_side (_ y : Int) := y ≠ 0
/- HOL4: ∀v1 v2. int_rem_side v1 v2 ⇔ v2 ≠ 0 -/
def int_rem_side (_ y : Int) := y ≠ 0
/- HOL4: ∀v1 v2. int_mod_side v1 v2 ⇔ v2 ≠ 0 -/
def int_mod_side (_ y : Int) := y ≠ 0
/- HOL4: ∀v1 v2. int_quot_side v1 v2 ⇔ v2 ≠ 0 -/
def int_quot_side (_ y : Int) := y ≠ 0
/- HOL4: ∀v1. tochar_side v1 ⇔ ¬(v1 < 10) ⇒ v1 + 65 < 266 -/
def tochar_side (n : Nat) := n < 201
/- HOL4: ∀a0 a1 a2 a3.
    num_to_chars_side a0 a1 a2 a3 ⇔
    (a1 = 0 ⇒ (T ∧ num_to_chars_side (a0 DIV 100000000) exp_for_dec_enc (a0 MOD 100000000 + a2) a3) ∧ T) ∧
    ∀x1_n_.
      a1 = SUC x1_n_ ⇒
      (a2 < 10 ∧ a0 = 0 ⇒ tochar_side a2) ∧
      (¬(a2 < 10 ∧ a0 = 0) ⇒
       (((T ∧ num_to_chars_side a0 (SUC x1_n_ − 1) (a2 DIV 10) (STRING (toChar (a2 MOD 10)) a3)) ∧ 1 ≤ SUC x1_n_) ∧ T) ∧
       tochar_side (a2 MOD 10)) -/
def num_to_chars_side (i j k : Nat) (acc : string) : Prop :=
  if j = 0 then
    num_to_chars_side (i / 100000000) mlint.exp_for_dec_enc (i % 100000000 + k) acc
  else if k < 10 ∧ i = 0 then tochar_side k
  else num_to_chars_side i (j - 1) (k / 10) (mlint.toChar (k % 10) :: acc) ∧
    1 ≤ j ∧ tochar_side (k % 10)
termination_by (i, k, if i = 0 then (if j = 0 then 1 else 0) else j)
decreasing_by
  · by_cases hi : i = 0
    · subst i
      simp [mlint.exp_for_dec_enc, *]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by decide))
    · apply Prod.Lex.left
      omega
  · apply Prod.Lex.right
    by_cases hk : k = 0
    · subst k
      have hi : i ≠ 0 := by omega
      apply Prod.Lex.right
      simp only [if_neg hi]
      omega
    · apply Prod.Lex.left
      omega
/- HOL4: ∀a0 a1 a2.
    fromchars_range_side a0 a1 a2 ⇔
    ∀x1_n_.
      a1 = SUC x1_n_ ⇒
      ((T ∧ a0 + (SUC x1_n_ − 1) < strlen a2 ∧ 1 ≤ SUC x1_n_) ∧ fromchars_range_side a0 (SUC x1_n_ − 1) a2) ∧
      1 ≤ SUC x1_n_ -/
def fromchars_range_side (i n : Nat) (s : mlstring) := n = 0 ∨ i+n ≤ strlen s
/- HOL4: ∀a0 a1 a2.
    fromchars_range_unsafe_side a0 a1 a2 ⇔
    ∀x1_n_.
      a1 = SUC x1_n_ ⇒
      ((T ∧ a0 + (SUC x1_n_ − 1) < strlen a2) ∧ fromchars_range_unsafe_side a0 (SUC x1_n_ − 1) a2) ∧ 1 ≤ SUC x1_n_ -/
def fromchars_range_unsafe_side := fromchars_range_side
/- HOL4: ∀a0 a1.
    fromchars_side a0 a1 ⇔
    ∀x1_n_.
      a0 = SUC x1_n_ ⇒
      1 ≤ SUC x1_n_ ∧ (SUC x1_n_ − 1 + 1 ≤ 8 ⇒ fromchars_range_side 0 (SUC x1_n_ − 1 + 1) a1 ∧ 1 ≤ SUC x1_n_) ∧
      (¬(SUC x1_n_ − 1 + 1 ≤ 8) ⇒
       (((T ∧ fromchars_range_side (SUC x1_n_ − 1 + 1 − 8) 8 a1) ∧ fromchars_side (SUC x1_n_ − 1 + 1 − 8) a1) ∧
        8 ≤ SUC x1_n_ − 1 + 1) ∧ 1 ≤ SUC x1_n_) -/
def fromchars_side (n : Nat) (s : mlstring) := n ≤ strlen s
/- HOL4: ∀a0 a1.
    fromchars_unsafe_side a0 a1 ⇔
    ∀x1_n_.
      a0 = SUC x1_n_ ⇒
      1 ≤ SUC x1_n_ ∧ (SUC x1_n_ − 1 + 1 ≤ 8 ⇒ fromchars_range_unsafe_side 0 (SUC x1_n_ − 1 + 1) a1 ∧ 1 ≤ SUC x1_n_) ∧
      (¬(SUC x1_n_ − 1 + 1 ≤ 8) ⇒
       (((T ∧ fromchars_range_unsafe_side (SUC x1_n_ − 1 + 1 − 8) 8 a1) ∧
         fromchars_unsafe_side (SUC x1_n_ − 1 + 1 − 8) a1) ∧ 8 ≤ SUC x1_n_ − 1 + 1) ∧ 1 ≤ SUC x1_n_) -/
def fromchars_unsafe_side := fromchars_side
/- HOL4: ∀v5.
    fromstring_side v5 ⇔
    strlen v5 ≠ 0 ⇒
    (strsub v5 0 = #"~" ∨ strsub v5 0 = #"-" ⇒ fromchars_side (strlen v5 − 1) (substring v5 1 (strlen v5 − 1))) ∧
    (strsub v5 0 ≠ #"~" ∧ strsub v5 0 ≠ #"-" ⇒
     (strsub v5 0 = #"+" ⇒ fromchars_side (strlen v5 − 1) (substring v5 1 (strlen v5 − 1))) ∧
     (strsub v5 0 ≠ #"+" ⇒ fromchars_side (strlen v5) v5)) -/
def fromstring_side (s : mlstring) :=
  strlen s ≠ 0 →
    if strsub s 0 = chr '~' ∨ strsub s 0 = chr '-' ∨ strsub s 0 = chr '+' then
      fromchars_side (strlen s - 1) (substring s 1 (strlen s - 1))
    else fromchars_side (strlen s) s
/- HOL4: ∀v1.
    fromstring_unsafe_side v1 ⇔
    strlen v1 ≠ 0 ⇒
    (strsub v1 0 = #"~" ⇒ fromchars_unsafe_side (strlen v1 − 1) (substring v1 1 (strlen v1 − 1))) ∧
    (strsub v1 0 ≠ #"~" ⇒ fromchars_unsafe_side (strlen v1) v1) -/
def fromstring_unsafe_side (s : mlstring) :=
  strlen s ≠ 0 →
    if strsub s 0 = chr '~' then fromchars_unsafe_side (strlen s - 1) (substring s 1 (strlen s - 1))
    else fromchars_unsafe_side (strlen s) s
/- HOL4: NUM padLen_DEC padlen_dec_v -/
def padlen_dec_v := NUM_v mlint.padLen_DEC
/- HOL4: ∀po. padlen_dec_refs po = [] -/
def padlen_dec_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure padlen_decOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: padlen_dec_po -/
def padlen_dec_po := (Classical.choice (inferInstance : Nonempty padlen_decOracle)).fn
/- HOL4: NUM exp_for_dec_enc exp_for_dec_enc_v -/
def exp_for_dec_enc_v := NUM_v mlint.exp_for_dec_enc
/- HOL4: ∀po. exp_for_dec_enc_refs po = [] -/
def exp_for_dec_enc_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure exp_for_dec_encOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: exp_for_dec_enc_po -/
def exp_for_dec_enc_po := (Classical.choice (inferInstance : Nonempty exp_for_dec_encOracle)).fn
/- HOL4: NUM maxSmall_DEC maxsmall_dec_v -/
def maxsmall_dec_v := NUM_v mlint.maxSmall_DEC
/- HOL4: ∀po. maxsmall_dec_refs po = [] -/
def maxsmall_dec_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure maxsmall_decOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: maxsmall_dec_po -/
def maxsmall_dec_po := (Classical.choice (inferInstance : Nonempty maxsmall_decOracle)).fn
/- HOL4: int_plus_v =
  Closure (merge_env empty_env (merge_env mlbasicsProg_env_27 init_env)) «v1»
    (Fun «v2» (App (Arith Add IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def int_plus_v : v :=
  Closure (merge_env empty_env (merge_env mlbasicsProg_env_27 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: IntProg_env = write «+» int_plus_v empty_env -/
def IntProg_env : sem_env v :=
  write (mlit "+") int_plus_v empty_env
/- HOL4: int_minus_v =
  Closure (merge_env IntProg_env (merge_env mlbasicsProg_env_27 init_env)) «v1»
    (Fun «v2» (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def int_minus_v : v :=
  Closure (merge_env IntProg_env (merge_env mlbasicsProg_env_27 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: IntProg_env_0 = write «-» int_minus_v IntProg_env -/
def IntProg_env_0 : sem_env v :=
  write (mlit "-") int_minus_v IntProg_env
/- HOL4: int_times_v =
  Closure (merge_env IntProg_env_0 (merge_env mlbasicsProg_env_27 init_env)) «v1»
    (Fun «v2» (App (Arith Mul IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def int_times_v : v :=
  Closure (merge_env IntProg_env_0 (merge_env mlbasicsProg_env_27 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: IntProg_env_1 = write «*» int_times_v IntProg_env_0 -/
def IntProg_env_1 : sem_env v :=
  write (mlit "*") int_times_v IntProg_env_0
/- HOL4: int_div_v =
  Closure (merge_env IntProg_env_1 (merge_env mlbasicsProg_env_27 init_env)) «v1»
    (Fun «v2» (App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def int_div_v : v :=
  Closure (merge_env IntProg_env_1 (merge_env mlbasicsProg_env_27 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Div RoundDown) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: IntProg_env_2 = write «div» int_div_v IntProg_env_1 -/
def IntProg_env_2 : sem_env v :=
  write (mlit "div") int_div_v IntProg_env_1
/- HOL4: int_mod_v =
  Closure (merge_env IntProg_env_2 (merge_env mlbasicsProg_env_27 init_env)) «v1»
    (Fun «v2» (App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def int_mod_v : v :=
  Closure (merge_env IntProg_env_2 (merge_env mlbasicsProg_env_27 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Mod RoundDown) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: IntProg_env_3 = write «mod» int_mod_v IntProg_env_2 -/
def IntProg_env_3 : sem_env v :=
  write (mlit "mod") int_mod_v IntProg_env_2
/- HOL4: int_quot_v =
  Closure (merge_env IntProg_env_3 (merge_env mlbasicsProg_env_27 init_env)) «v1»
    (Fun «v2» (App (Arith (Div TowardsZero) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def int_quot_v : v :=
  Closure (merge_env IntProg_env_3 (merge_env mlbasicsProg_env_27 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Div TowardsZero) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: IntProg_env_4 = write «quot» int_quot_v IntProg_env_3 -/
def IntProg_env_4 : sem_env v :=
  write (mlit "quot") int_quot_v IntProg_env_3
/- HOL4: int_rem_v =
  Closure (merge_env IntProg_env_4 (merge_env mlbasicsProg_env_27 init_env)) «v1»
    (Fun «v2» (App (Arith (Mod TowardsZero) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def int_rem_v : v :=
  Closure (merge_env IntProg_env_4 (merge_env mlbasicsProg_env_27 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Mod TowardsZero) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: IntProg_env_5 = write «rem» int_rem_v IntProg_env_4 -/
def IntProg_env_5 : sem_env v :=
  write (mlit "rem") int_rem_v IntProg_env_4
/- HOL4: int_lt_v =
  Closure (merge_env IntProg_env_5 (merge_env mlbasicsProg_env_27 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def int_lt_v : v :=
  Closure (merge_env IntProg_env_5 (merge_env mlbasicsProg_env_27 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: IntProg_env_6 = write «<» int_lt_v IntProg_env_5 -/
def IntProg_env_6 : sem_env v :=
  write (mlit "<") int_lt_v IntProg_env_5
/- HOL4: int_gt_v =
  Closure (merge_env IntProg_env_6 (merge_env mlbasicsProg_env_27 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Gt) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def int_gt_v : v :=
  Closure (merge_env IntProg_env_6 (merge_env mlbasicsProg_env_27 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Gt) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: IntProg_env_7 = write «>» int_gt_v IntProg_env_6 -/
def IntProg_env_7 : sem_env v :=
  write (mlit ">") int_gt_v IntProg_env_6
/- HOL4: int_le_v =
  Closure (merge_env IntProg_env_7 (merge_env mlbasicsProg_env_27 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Leq) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def int_le_v : v :=
  Closure (merge_env IntProg_env_7 (merge_env mlbasicsProg_env_27 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: IntProg_env_8 = write «<=» int_le_v IntProg_env_7 -/
def IntProg_env_8 : sem_env v :=
  write (mlit "<=") int_le_v IntProg_env_7
/- HOL4: int_ge_v =
  Closure (merge_env IntProg_env_8 (merge_env mlbasicsProg_env_27 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Geq) IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def int_ge_v : v :=
  Closure (merge_env IntProg_env_8 (merge_env mlbasicsProg_env_27 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: IntProg_env_9 = write «>=» int_ge_v IntProg_env_8 -/
def IntProg_env_9 : sem_env v :=
  write (mlit ">=") int_ge_v IntProg_env_8
/- HOL4: int_uminus_v =
  Closure (merge_env IntProg_env_9 (merge_env mlbasicsProg_env_27 init_env)) «v1»
    (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «v1»)]) -/
def int_uminus_v : v :=
  Closure (merge_env IntProg_env_9 (merge_env mlbasicsProg_env_27 init_env)) (mlit "v1") (ast.App (ast.Arith ast.Sub IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v1"))])
/- HOL4: IntProg_env_10 = write «~» int_uminus_v IntProg_env_9 -/
def IntProg_env_10 : sem_env v :=
  write (mlit "~") int_uminus_v IntProg_env_9
/- HOL4: abs_v =
  Closure (merge_env IntProg_env_10 (merge_env mlbasicsProg_env_27 init_env)) «v1»
    (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 0)])
       (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «v1»)]) (Var (Short «v1»))) -/
def abs_v : v :=
  Closure (merge_env IntProg_env_10 (merge_env mlbasicsProg_env_27 init_env)) (mlit "v1") (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Arith ast.Sub IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v1"))]) (ast.Var (Short (mlit "v1"))))
/- HOL4: IntProg_env_11 = write «abs» abs_v IntProg_env_10 -/
def IntProg_env_11 : sem_env v :=
  write (mlit "abs") abs_v IntProg_env_10
/- HOL4: IntProg_env_12 = write «exp_for_dec_enc» exp_for_dec_enc_v empty_env -/
def IntProg_env_12 : sem_env v :=
  write (mlit "exp_for_dec_enc") exp_for_dec_enc_v empty_env
/- HOL4: tochar_v =
  Closure (merge_env IntProg_env_12 (merge_env IntProg_env_11 (merge_env mlbasicsProg_env_27 init_env))) «v1»
    (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 10)])
       (App (FromTo IntT CharT) [App (Arith Add IntT) [App (FromTo CharT IntT) [Lit (Char #"0")]; Var (Short «v1»)]])
       (App (FromTo IntT CharT)
          [App (Arith Sub IntT)
             [App (Arith Add IntT) [App (FromTo CharT IntT) [Lit (Char #"A")]; Var (Short «v1»)]; Lit (IntLit 10)]])) -/
def tochar_v : v :=
  Closure (merge_env IntProg_env_12 (merge_env IntProg_env_11 (merge_env mlbasicsProg_env_27 init_env))) (mlit "v1") (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 10)]) (ast.App (ast.FromTo IntT CharT) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.FromTo CharT IntT) [ast.Lit (ast.Char (HOL.CHR 48))], ast.Var (Short (mlit "v1"))]]) (ast.App (ast.FromTo IntT CharT) [ast.App (ast.Arith ast.Sub IntT) [ast.App (ast.Arith ast.Add IntT) [ast.App (ast.FromTo CharT IntT) [ast.Lit (ast.Char (HOL.CHR 65))], ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 10)]]))
/- HOL4: IntProg_env_13 = write «tochar» tochar_v IntProg_env_12 -/
def IntProg_env_13 : sem_env v :=
  write (mlit "tochar") tochar_v IntProg_env_12
/- HOL4: num_to_chars_v =
  Recclosure (merge_env IntProg_env_13 (merge_env IntProg_env_11 (merge_env mlbasicsProg_env_27 init_env)))
    [(«num_to_chars»,«v1»,
      Fun «v2»
        (Fun «v3»
           (Fun «v4»
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
                 (App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp
                             [Var (Short «num_to_chars»);
                              App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 100000000)]];
                           Var (Short «exp_for_dec_enc»)];
                        App (Arith Add IntT)
                          [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 100000000)];
                           Var (Short «v3»)]]; Var (Short «v4»)])
                 (If
                    (Log Andalso (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 10)])
                       (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]))
                    (Con (SOME (Short «::»)) [App Opapp [Var (Short «tochar»); Var (Short «v3»)]; Var (Short «v4»)])
                    (App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «num_to_chars»); Var (Short «v1»)];
                              App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                           App (Arith (Div RoundDown) IntT) [Var (Short «v3»); Lit (IntLit 10)]];
                        Con (SOME (Short «::»))
                          [App Opapp
                             [Var (Short «tochar»);
                              App (Arith (Mod RoundDown) IntT) [Var (Short «v3»); Lit (IntLit 10)]]; Var (Short «v4»)]]))))))]
    «num_to_chars» -/
def num_to_chars_v : v :=
  Recclosure (merge_env IntProg_env_13 (merge_env IntProg_env_11 (merge_env mlbasicsProg_env_27 init_env))) [((mlit "num_to_chars"),(mlit "v1"), ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 0)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "num_to_chars")), ast.App (ast.Arith (ast.Div RoundDown) IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 100000000)]], ast.Var (Short (mlit "exp_for_dec_enc"))], ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith (ast.Mod RoundDown) IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 100000000)], ast.Var (Short (mlit "v3"))]], ast.Var (Short (mlit "v4"))]) (ast.If (ast.Log Andalso (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 10)]) (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)])) (ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "tochar")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "num_to_chars")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith (ast.Div RoundDown) IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 10)]], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "tochar")), ast.App (ast.Arith (ast.Mod RoundDown) IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 10)]], ast.Var (Short (mlit "v4"))]]))))))] (mlit "num_to_chars")
/- HOL4: IntProg_env_14 = write «num_to_chars» num_to_chars_v IntProg_env_13 -/
def IntProg_env_14 : sem_env v :=
  write (mlit "num_to_chars") num_to_chars_v IntProg_env_13
/- HOL4: int_to_string_v =
  Closure
    (merge_env empty_env (merge_env IntProg_env_14 (merge_env IntProg_env_11 (merge_env mlbasicsProg_env_27 init_env))))
    «v2»
    (Fun «v1»
       (If (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Var (Short «v1»)])
          (App Implode
             [App Opapp
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «num_to_chars»); Var (Short «v1»)]; Lit (IntLit 0)];
                    Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]])
          (App Implode
             [Con (SOME (Short «::»))
                [Var (Short «v2»);
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «num_to_chars»);
                             Let (SOME «k») (Var (Short «v1»))
                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                  (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))];
                          Lit (IntLit 0)]; Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]]))) -/
def int_to_string_v : v :=
  Closure (merge_env empty_env (merge_env IntProg_env_14 (merge_env IntProg_env_11 (merge_env mlbasicsProg_env_27 init_env)))) (mlit "v2") (ast.Fun (mlit "v1") (ast.If (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v1"))]) (ast.App Implode [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "num_to_chars")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)], ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "[]"))) []]]) (ast.App Implode [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "num_to_chars")), ast.Let (some (mlit "k")) (ast.Var (Short (mlit "v1"))) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "k")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Arith ast.Sub IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "k"))]) (ast.Var (Short (mlit "k"))))], ast.Lit (ast.IntLit 0)], ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "[]"))) []]]])))
/- HOL4: IntProg_env_15 = write «int_to_string» int_to_string_v empty_env -/
def IntProg_env_15 : sem_env v :=
  write (mlit "int_to_string") int_to_string_v empty_env
/- HOL4: tostring_v =
  Closure
    (merge_env IntProg_env_15
       (merge_env IntProg_env_14 (merge_env IntProg_env_11 (merge_env mlbasicsProg_env_27 init_env)))) «v1»
    (App Opapp [App Opapp [Var (Short «int_to_string»); Lit (Char #"~")]; Var (Short «v1»)]) -/
def tostring_v : v :=
  Closure (merge_env IntProg_env_15 (merge_env IntProg_env_14 (merge_env IntProg_env_11 (merge_env mlbasicsProg_env_27 init_env)))) (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "int_to_string")), ast.Lit (ast.Char (HOL.CHR 126))], ast.Var (Short (mlit "v1"))])
/- HOL4: IntProg_env_16 = write «toString» tostring_v IntProg_env_15 -/
def IntProg_env_16 : sem_env v :=
  write (mlit "toString") tostring_v IntProg_env_15
/- HOL4: IntProg_env_17 = merge_env IntProg_env_16 IntProg_env_11 -/
def IntProg_env_17 : sem_env v :=
  merge_env IntProg_env_16 IntProg_env_11
/- HOL4: fromchar_unsafe_v =
  Closure (merge_env empty_env (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env))) «v1»
    (Let (SOME «k») (App (Arith Sub IntT) [App (FromTo CharT IntT) [Var (Short «v1»)]; Lit (IntLit 48)])
       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»)))) -/
def fromchar_unsafe_v : v :=
  Closure (merge_env empty_env (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env))) (mlit "v1") (ast.Let (some (mlit "k")) (ast.App (ast.Arith ast.Sub IntT) [ast.App (ast.FromTo CharT IntT) [ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 48)]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "k")), ast.Lit (ast.IntLit 0)]) (ast.Lit (ast.IntLit 0)) (ast.Var (Short (mlit "k")))))
/- HOL4: IntProg_env_18 = write «fromchar_unsafe» fromchar_unsafe_v empty_env -/
def IntProg_env_18 : sem_env v :=
  write (mlit "fromchar_unsafe") fromchar_unsafe_v empty_env
/- HOL4: fromchars_range_unsafe_v =
  Recclosure (merge_env IntProg_env_18 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env)))
    [(«fromchars_range_unsafe»,«v1»,
      Fun «v2»
        (Fun «v3»
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Lit (IntLit 0))
              (App (Arith Add IntT)
                 [App (Arith Mul IntT)
                    [App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «fromchars_range_unsafe»); Var (Short «v1»)];
                           App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]]; Var (Short «v3»)]; Lit (IntLit 10)];
                  App Opapp
                    [Var (Short «fromchar_unsafe»);
                     App Strsub
                       [Var (Short «v3»);
                        App (Arith Add IntT) [Var (Short «v1»); App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]]]]]))))]
    «fromchars_range_unsafe» -/
def fromchars_range_unsafe_v : v :=
  Recclosure (merge_env IntProg_env_18 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env))) [((mlit "fromchars_range_unsafe"),(mlit "v1"), ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 0)]) (ast.Lit (ast.IntLit 0)) (ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromchars_range_unsafe")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v3"))], ast.Lit (ast.IntLit 10)], ast.App Opapp [ast.Var (Short (mlit "fromchar_unsafe")), ast.App Strsub [ast.Var (Short (mlit "v3")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]]]]]))))] (mlit "fromchars_range_unsafe")
/- HOL4: IntProg_env_19 = write «fromchars_range_unsafe» fromchars_range_unsafe_v IntProg_env_18 -/
def IntProg_env_19 : sem_env v :=
  write (mlit "fromchars_range_unsafe") fromchars_range_unsafe_v IntProg_env_18
/- HOL4: IntProg_env_20 = write «padlen_dec» padlen_dec_v IntProg_env_19 -/
def IntProg_env_20 : sem_env v :=
  write (mlit "padlen_dec") padlen_dec_v IntProg_env_19
/- HOL4: IntProg_env_21 = write «maxsmall_dec» maxsmall_dec_v IntProg_env_20 -/
def IntProg_env_21 : sem_env v :=
  write (mlit "maxsmall_dec") maxsmall_dec_v IntProg_env_20
/- HOL4: fromchars_unsafe_v =
  Recclosure (merge_env IntProg_env_21 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env)))
    [(«fromchars_unsafe»,«v4»,
      Fun «v5»
        (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Lit (IntLit 0))
           (If (App (Test (Compare Leq) IntT) [Var (Short «v4»); Lit (IntLit 8)])
              (App Opapp
                 [App Opapp [App Opapp [Var (Short «fromchars_range_unsafe»); Lit (IntLit 0)]; Var (Short «v4»)];
                  Var (Short «v5»)])
              (Let (SOME «v3») (App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 8)])
                 (Let (SOME «v2»)
                    (App (Arith Mul IntT)
                       [App Opapp [App Opapp [Var (Short «fromchars_unsafe»); Var (Short «v3»)]; Var (Short «v5»)];
                        Lit (IntLit 100000000)])
                    (Let (SOME «v1»)
                       (App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «fromchars_range_unsafe»); Var (Short «v3»)]; Lit (IntLit 8)];
                           Var (Short «v5»)]) (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])))))))]
    «fromchars_unsafe» -/
def fromchars_unsafe_v : v :=
  Recclosure (merge_env IntProg_env_21 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env))) [((mlit "fromchars_unsafe"),(mlit "v4"), ast.Fun (mlit "v5") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.Lit (ast.IntLit 0)) (ast.If (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 8)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromchars_range_unsafe")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))]) (ast.Let (some (mlit "v3")) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 8)]) (ast.Let (some (mlit "v2")) (ast.App (ast.Arith ast.Mul IntT) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromchars_unsafe")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v5"))], ast.Lit (ast.IntLit 100000000)]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromchars_range_unsafe")), ast.Var (Short (mlit "v3"))], ast.Lit (ast.IntLit 8)], ast.Var (Short (mlit "v5"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))))))] (mlit "fromchars_unsafe")
/- HOL4: IntProg_env_22 = write «fromchars_unsafe» fromchars_unsafe_v IntProg_env_21 -/
def IntProg_env_22 : sem_env v :=
  write (mlit "fromchars_unsafe") fromchars_unsafe_v IntProg_env_21
/- HOL4: fromstring_unsafe_v =
  Closure (merge_env IntProg_env_22 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env))) «v1»
    (If (App (Test Equal IntT) [App Strlen [Var (Short «v1»)]; Lit (IntLit 0)]) (Lit (IntLit 0))
       (If (App (Test Equal CharT) [App Strsub [Var (Short «v1»); Lit (IntLit 0)]; Lit (Char #"~")])
          (App (Arith Sub IntT)
             [Lit (IntLit 0);
              App Opapp
                [App Opapp
                   [Var (Short «fromchars_unsafe»);
                    App (Arith Sub IntT) [App Strlen [Var (Short «v1»)]; Lit (IntLit 1)]];
                 App CopyStrStr
                   [Var (Short «v1»); Lit (IntLit 1);
                    App (Arith Sub IntT) [App Strlen [Var (Short «v1»)]; Lit (IntLit 1)]]]])
          (App Opapp [App Opapp [Var (Short «fromchars_unsafe»); App Strlen [Var (Short «v1»)]]; Var (Short «v1»)]))) -/
def fromstring_unsafe_v : v :=
  Closure (merge_env IntProg_env_22 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env))) (mlit "v1") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.App Strlen [ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)]) (ast.Lit (ast.IntLit 0)) (ast.If (ast.App (ast.Test ast.Equal CharT) [ast.App Strsub [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)], ast.Lit (ast.Char (HOL.CHR 126))]) (ast.App (ast.Arith ast.Sub IntT) [ast.Lit (ast.IntLit 0), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromchars_unsafe")), ast.App (ast.Arith ast.Sub IntT) [ast.App Strlen [ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 1)]], ast.App CopyStrStr [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1), ast.App (ast.Arith ast.Sub IntT) [ast.App Strlen [ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 1)]]]]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromchars_unsafe")), ast.App Strlen [ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v1"))])))
/- HOL4: IntProg_env_23 = write «fromstring_unsafe» fromstring_unsafe_v IntProg_env_22 -/
def IntProg_env_23 : sem_env v :=
  write (mlit "fromstring_unsafe") fromstring_unsafe_v IntProg_env_22
/- HOL4: fromchar_v =
  Closure (merge_env IntProg_env_23 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env))) «v2»
    (Let (SOME «v1») (App (FromTo CharT IntT) [Var (Short «v2»)])
       (If
          (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit 48); Var (Short «v1»)])
             (App (Test (Compare Leq) IntT) [Var (Short «v1»); Lit (IntLit 57)]))
          (Con (SOME (Short «Some»)) [App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 48)]])
          (Con (SOME (Short «None»)) []))) -/
def fromchar_v : v :=
  Closure (merge_env IntProg_env_23 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env))) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App (ast.FromTo CharT IntT) [ast.Var (Short (mlit "v2"))]) (ast.If (ast.Log Andalso (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 48), ast.Var (Short (mlit "v1"))]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 57)])) (ast.Con (some (Short (mlit "Some"))) [ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 48)]]) (ast.Con (some (Short (mlit "None"))) [])))
/- HOL4: IntProg_env_24 = write «fromchar» fromchar_v IntProg_env_23 -/
def IntProg_env_24 : sem_env v :=
  write (mlit "fromchar") fromchar_v IntProg_env_23
/- HOL4: fromchars_range_v =
  Recclosure (merge_env IntProg_env_24 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env)))
    [(«fromchars_range»,«v6»,
      Fun «v7»
        (Fun «v8»
           (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)]) (Con (SOME (Short «Some»)) [Lit (IntLit 0)])
              (Let (SOME «v4_%%genvar%%1570_»)
                 (App Opapp
                    [App Opapp
                       [Var (Long «Option» (Short «map»));
                        Fun «v5» (App (Arith Mul IntT) [Lit (IntLit 10); Var (Short «v5»)])];
                     App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «fromchars_range»); Var (Short «v6»)];
                           App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)]]; Var (Short «v8»)]])
                 (Let (SOME «v3_%%genvar%%1571_»)
                    (App Opapp
                       [Var (Short «fromchar»);
                        App Strsub
                          [Var (Short «v8»);
                           App (Arith Add IntT)
                             [Var (Short «v6»); App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)]]]])
                    (App Opapp
                       [App Opapp
                          [App Opapp
                             [Var (Long «Option» (Short «map2»));
                              Fun «v2» (Fun «v1» (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)]))];
                           Var (Short «v4_%%genvar%%1570_»)]; Var (Short «v3_%%genvar%%1571_»)]))))))] «fromchars_range» -/
def fromchars_range_v : v :=
  Recclosure (merge_env IntProg_env_24 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env))) [((mlit "fromchars_range"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v7")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "Some"))) [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "v4_%%genvar%%1570_")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Option") (Short (mlit "map"))), ast.Fun (mlit "v5") (ast.App (ast.Arith ast.Mul IntT) [ast.Lit (ast.IntLit 10), ast.Var (Short (mlit "v5"))])], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromchars_range")), ast.Var (Short (mlit "v6"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v7")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v8"))]]) (ast.Let (some (mlit "v3_%%genvar%%1571_")) (ast.App Opapp [ast.Var (Short (mlit "fromchar")), ast.App Strsub [ast.Var (Short (mlit "v8")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v6")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v7")), ast.Lit (ast.IntLit 1)]]]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Option") (Short (mlit "map2"))), ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))], ast.Var (Short (mlit "v4_%%genvar%%1570_"))], ast.Var (Short (mlit "v3_%%genvar%%1571_"))]))))))] (mlit "fromchars_range")
/- HOL4: IntProg_env_25 = write «fromchars_range» fromchars_range_v IntProg_env_24 -/
def IntProg_env_25 : sem_env v :=
  write (mlit "fromchars_range") fromchars_range_v IntProg_env_24
/- HOL4: fromchars_v =
  Recclosure (merge_env IntProg_env_25 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env)))
    [(«fromchars»,«v7»,
      Fun «v8»
        (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)]) (Con (SOME (Short «None»)) [])
           (If (App (Test (Compare Leq) IntT) [Var (Short «v7»); Lit (IntLit 8)])
              (App Opapp
                 [App Opapp [App Opapp [Var (Short «fromchars_range»); Lit (IntLit 0)]; Var (Short «v7»)];
                  Var (Short «v8»)])
              (Let (SOME «v6») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 8)])
                 (Let (SOME «v4»)
                    (App Opapp
                       [App Opapp
                          [Var (Long «Option» (Short «map»));
                           Fun «v5» (App (Arith Mul IntT) [Lit (IntLit 100000000); Var (Short «v5»)])];
                        App Opapp [App Opapp [Var (Short «fromchars»); Var (Short «v6»)]; Var (Short «v8»)]])
                    (Let (SOME «v3»)
                       (App Opapp
                          [App Opapp [App Opapp [Var (Short «fromchars_range»); Var (Short «v6»)]; Lit (IntLit 8)];
                           Var (Short «v8»)])
                       (App Opapp
                          [App Opapp
                             [App Opapp
                                [Var (Long «Option» (Short «map2»));
                                 Fun «v2» (Fun «v1» (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)]))];
                              Var (Short «v4»)]; Var (Short «v3»)])))))))] «fromchars» -/
def fromchars_v : v :=
  Recclosure (merge_env IntProg_env_25 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env))) [((mlit "fromchars"),(mlit "v7"), ast.Fun (mlit "v8") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v7")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "None"))) []) (ast.If (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Var (Short (mlit "v7")), ast.Lit (ast.IntLit 8)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromchars_range")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v8"))]) (ast.Let (some (mlit "v6")) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v7")), ast.Lit (ast.IntLit 8)]) (ast.Let (some (mlit "v4")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Option") (Short (mlit "map"))), ast.Fun (mlit "v5") (ast.App (ast.Arith ast.Mul IntT) [ast.Lit (ast.IntLit 100000000), ast.Var (Short (mlit "v5"))])], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromchars")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v8"))]]) (ast.Let (some (mlit "v3")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromchars_range")), ast.Var (Short (mlit "v6"))], ast.Lit (ast.IntLit 8)], ast.Var (Short (mlit "v8"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Option") (Short (mlit "map2"))), ast.Fun (mlit "v2") (ast.Fun (mlit "v1") (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))])))))))] (mlit "fromchars")
/- HOL4: IntProg_env_26 = write «fromchars» fromchars_v IntProg_env_25 -/
def IntProg_env_26 : sem_env v :=
  write (mlit "fromchars") fromchars_v IntProg_env_25
/- HOL4: fromstring_v =
  Closure
    (merge_env empty_env (merge_env IntProg_env_26 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env))))
    «v5»
    (If (App (Test Equal IntT) [App Strlen [Var (Short «v5»)]; Lit (IntLit 0)]) (Con (SOME (Short «None»)) [])
       (If
          (Log Orelse (App (Test Equal CharT) [App Strsub [Var (Short «v5»); Lit (IntLit 0)]; Lit (Char #"~")])
             (App (Test Equal CharT) [App Strsub [Var (Short «v5»); Lit (IntLit 0)]; Lit (Char #"-")]))
          (App Opapp
             [App Opapp
                [Var (Long «Option» (Short «map»));
                 App Opapp
                   [App Opapp [Var (Short «o»); Fun «v1» (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «v1»)])];
                    Fun «v2» (Var (Short «v2»))]];
              App Opapp
                [App Opapp
                   [Var (Short «fromchars»); App (Arith Sub IntT) [App Strlen [Var (Short «v5»)]; Lit (IntLit 1)]];
                 App CopyStrStr
                   [Var (Short «v5»); Lit (IntLit 1);
                    App (Arith Sub IntT) [App Strlen [Var (Short «v5»)]; Lit (IntLit 1)]]]])
          (If (App (Test Equal CharT) [App Strsub [Var (Short «v5»); Lit (IntLit 0)]; Lit (Char #"+")])
             (App Opapp
                [App Opapp [Var (Long «Option» (Short «map»)); Fun «v3» (Var (Short «v3»))];
                 App Opapp
                   [App Opapp
                      [Var (Short «fromchars»); App (Arith Sub IntT) [App Strlen [Var (Short «v5»)]; Lit (IntLit 1)]];
                    App CopyStrStr
                      [Var (Short «v5»); Lit (IntLit 1);
                       App (Arith Sub IntT) [App Strlen [Var (Short «v5»)]; Lit (IntLit 1)]]]])
             (App Opapp
                [App Opapp [Var (Long «Option» (Short «map»)); Fun «v4» (Var (Short «v4»))];
                 App Opapp [App Opapp [Var (Short «fromchars»); App Strlen [Var (Short «v5»)]]; Var (Short «v5»)]])))) -/
def fromstring_v : v :=
  Closure (merge_env empty_env (merge_env IntProg_env_26 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env)))) (mlit "v5") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.App Strlen [ast.Var (Short (mlit "v5"))], ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "None"))) []) (ast.If (ast.Log Orelse (ast.App (ast.Test ast.Equal CharT) [ast.App Strsub [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 0)], ast.Lit (ast.Char (HOL.CHR 126))]) (ast.App (ast.Test ast.Equal CharT) [ast.App Strsub [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 0)], ast.Lit (ast.Char (HOL.CHR 45))])) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Option") (Short (mlit "map"))), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "o")), ast.Fun (mlit "v1") (ast.App (ast.Arith ast.Sub IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v1"))])], ast.Fun (mlit "v2") (ast.Var (Short (mlit "v2")))]], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromchars")), ast.App (ast.Arith ast.Sub IntT) [ast.App Strlen [ast.Var (Short (mlit "v5"))], ast.Lit (ast.IntLit 1)]], ast.App CopyStrStr [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 1), ast.App (ast.Arith ast.Sub IntT) [ast.App Strlen [ast.Var (Short (mlit "v5"))], ast.Lit (ast.IntLit 1)]]]]) (ast.If (ast.App (ast.Test ast.Equal CharT) [ast.App Strsub [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 0)], ast.Lit (ast.Char (HOL.CHR 43))]) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Option") (Short (mlit "map"))), ast.Fun (mlit "v3") (ast.Var (Short (mlit "v3")))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromchars")), ast.App (ast.Arith ast.Sub IntT) [ast.App Strlen [ast.Var (Short (mlit "v5"))], ast.Lit (ast.IntLit 1)]], ast.App CopyStrStr [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 1), ast.App (ast.Arith ast.Sub IntT) [ast.App Strlen [ast.Var (Short (mlit "v5"))], ast.Lit (ast.IntLit 1)]]]]) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Option") (Short (mlit "map"))), ast.Fun (mlit "v4") (ast.Var (Short (mlit "v4")))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fromchars")), ast.App Strlen [ast.Var (Short (mlit "v5"))]], ast.Var (Short (mlit "v5"))]]))))
/- HOL4: IntProg_env_27 = write «fromString» fromstring_v empty_env -/
def IntProg_env_27 : sem_env v :=
  write (mlit "fromString") fromstring_v empty_env
/- HOL4: fromnatstring_v =
  Closure
    (merge_env IntProg_env_27
       (merge_env IntProg_env_26 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env)))) «v2»
    (Mat (App Opapp [Var (Short «fromString»); Var (Short «v2»)])
       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Some»)) [Pvar «v1»],
         If (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Var (Short «v1»)])
           (Con (SOME (Short «Some»)) [Var (Short «v1»)]) (Con (SOME (Short «None»)) []))]) -/
def fromnatstring_v : v :=
  Closure (merge_env IntProg_env_27 (merge_env IntProg_env_26 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env)))) (mlit "v2") (ast.Mat (ast.App Opapp [ast.Var (Short (mlit "fromString")), ast.Var (Short (mlit "v2"))]) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v1"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v1"))]) (ast.Con (some (Short (mlit "None"))) []))])
/- HOL4: IntProg_env_28 = write «fromNatString» fromnatstring_v IntProg_env_27 -/
def IntProg_env_28 : sem_env v :=
  write (mlit "fromNatString") fromnatstring_v IntProg_env_27
/- HOL4: num_gcd_v =
  Recclosure
    (merge_env empty_env
       (merge_env IntProg_env_28
          (merge_env IntProg_env_26 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env)))))
    [(«num_gcd»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Var (Short «v2»))
           (App Opapp
              [App Opapp [Var (Short «num_gcd»); App (Arith (Mod RoundDown) IntT) [Var (Short «v2»); Var (Short «v1»)]];
               Var (Short «v1»)])))] «num_gcd» -/
def num_gcd_v : v :=
  Recclosure (merge_env empty_env (merge_env IntProg_env_28 (merge_env IntProg_env_26 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env))))) [((mlit "num_gcd"),(mlit "v1"), ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v2"))) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "num_gcd")), ast.App (ast.Arith (ast.Mod RoundDown) IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v1"))])))] (mlit "num_gcd")
/- HOL4: IntProg_env_29 = write «num_gcd» num_gcd_v empty_env -/
def IntProg_env_29 : sem_env v :=
  write (mlit "num_gcd") num_gcd_v empty_env
/- HOL4: int_gcd_v =
  Closure
    (merge_env empty_env
       (merge_env IntProg_env_29
          (merge_env IntProg_env_28
             (merge_env IntProg_env_26 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env)))))) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [Var (Short «num_gcd»);
              Let (SOME «k») (Var (Short «v1»))
                (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                   (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))];
           Let (SOME «k») (Var (Short «v2»))
             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))])) -/
def int_gcd_v : v :=
  Closure (merge_env empty_env (merge_env IntProg_env_29 (merge_env IntProg_env_28 (merge_env IntProg_env_26 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env)))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "num_gcd")), ast.Let (some (mlit "k")) (ast.Var (Short (mlit "v1"))) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "k")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Arith ast.Sub IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "k"))]) (ast.Var (Short (mlit "k"))))], ast.Let (some (mlit "k")) (ast.Var (Short (mlit "v2"))) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "k")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Arith ast.Sub IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "k"))]) (ast.Var (Short (mlit "k"))))]))
/- HOL4: IntProg_env_30 = write «gcd» int_gcd_v empty_env -/
def IntProg_env_30 : sem_env v :=
  write (mlit "gcd") int_gcd_v empty_env
/- HOL4: int_cmp_v =
  Closure
    (merge_env IntProg_env_30
       (merge_env IntProg_env_29
          (merge_env IntProg_env_28
             (merge_env IntProg_env_26 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env)))))) «v1»
    (Fun «v2»
       (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v2»)]) (Con (SOME (Short «Less»)) [])
          (If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Var (Short «v1»)]) (Con (SOME (Short «Greater»)) [])
             (Con (SOME (Short «Equal»)) [])))) -/
def int_cmp_v : v :=
  Closure (merge_env IntProg_env_30 (merge_env IntProg_env_29 (merge_env IntProg_env_28 (merge_env IntProg_env_26 (merge_env IntProg_env_17 (merge_env mlbasicsProg_env_27 init_env)))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Less"))) []) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]) (ast.Con (some (Short (mlit "Greater"))) []) (ast.Con (some (Short (mlit "Equal"))) []))))
/- HOL4: IntProg_env_31 = write «compare» int_cmp_v IntProg_env_30 -/
def IntProg_env_31 : sem_env v :=
  write (mlit "compare") int_cmp_v IntProg_env_30
/- HOL4: IntProg_env_32 = merge_env IntProg_env_31 IntProg_env_28 -/
def IntProg_env_32 : sem_env v :=
  merge_env IntProg_env_31 IntProg_env_28
/- HOL4: IntProg_env_33 = merge_env IntProg_env_32 IntProg_env_17 -/
def IntProg_env_33 : sem_env v :=
  merge_env IntProg_env_32 IntProg_env_17
/- HOL4: IntProg_env_34 = write_mod «Int» IntProg_env_33 mlbasicsProg_env_27 -/
def IntProg_env_34 : sem_env v :=
  write_mod (mlit "Int") IntProg_env_33 mlbasicsProg_env_27
/- HOL4: ∀ffi po.
    IntProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := exp_for_dec_enc_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def IntProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 6, next_exn_stamp := 5, ptr_eq_oracle := exp_for_dec_enc_po x.2}
/- HOL4: ∀ffi po.
    IntProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := padlen_dec_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def IntProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 6, next_exn_stamp := 5, ptr_eq_oracle := padlen_dec_po x.2}
/- HOL4: ∀ffi po.
    IntProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := maxsmall_dec_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def IntProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 6, next_exn_stamp := 5, ptr_eq_oracle := maxsmall_dec_po x.2}

private structure TemporaryCode where
  temp_tostring_code : ast.exp
  temp_tochar_code : ast.exp
  temp_padlen_dec_code : ast.exp
  temp_maxsmall_dec_code : ast.exp
  temp_int_uminus_code : ast.exp
  temp_int_to_string_code : ast.exp
  temp_int_times_code : ast.exp
  temp_int_rem_code : ast.exp
  temp_int_quot_code : ast.exp
  temp_int_plus_code : ast.exp
  temp_int_mod_code : ast.exp
  temp_int_minus_code : ast.exp
  temp_int_lt_code : ast.exp
  temp_int_le_code : ast.exp
  temp_int_gt_code : ast.exp
  temp_int_ge_code : ast.exp
  temp_int_gcd_code : ast.exp
  temp_int_div_code : ast.exp
  temp_int_cmp_code : ast.exp
  temp_fromstring_unsafe_code : ast.exp
  temp_fromstring_code : ast.exp
  temp_fromnatstring_code : ast.exp
  temp_fromchar_unsafe_code : ast.exp
  temp_fromchar_code : ast.exp
  temp_exp_for_dec_enc_code : ast.exp
  temp_abs_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: IntProg$@temp____tostring_code____ : exp -/
def temp_tostring_code : ast.exp := temporaryCode.temp_tostring_code
/- HOL4: IntProg$@temp____tochar_code____ : exp -/
def temp_tochar_code : ast.exp := temporaryCode.temp_tochar_code
/- HOL4: IntProg$@temp____padlen_dec_code____ : exp -/
def temp_padlen_dec_code : ast.exp := temporaryCode.temp_padlen_dec_code
/- HOL4: IntProg$@temp____maxsmall_dec_code____ : exp -/
def temp_maxsmall_dec_code : ast.exp := temporaryCode.temp_maxsmall_dec_code
/- HOL4: IntProg$@temp____int_uminus_code____ : exp -/
def temp_int_uminus_code : ast.exp := temporaryCode.temp_int_uminus_code
/- HOL4: IntProg$@temp____int_to_string_code____ : exp -/
def temp_int_to_string_code : ast.exp := temporaryCode.temp_int_to_string_code
/- HOL4: IntProg$@temp____int_times_code____ : exp -/
def temp_int_times_code : ast.exp := temporaryCode.temp_int_times_code
/- HOL4: IntProg$@temp____int_rem_code____ : exp -/
def temp_int_rem_code : ast.exp := temporaryCode.temp_int_rem_code
/- HOL4: IntProg$@temp____int_quot_code____ : exp -/
def temp_int_quot_code : ast.exp := temporaryCode.temp_int_quot_code
/- HOL4: IntProg$@temp____int_plus_code____ : exp -/
def temp_int_plus_code : ast.exp := temporaryCode.temp_int_plus_code
/- HOL4: IntProg$@temp____int_mod_code____ : exp -/
def temp_int_mod_code : ast.exp := temporaryCode.temp_int_mod_code
/- HOL4: IntProg$@temp____int_minus_code____ : exp -/
def temp_int_minus_code : ast.exp := temporaryCode.temp_int_minus_code
/- HOL4: IntProg$@temp____int_lt_code____ : exp -/
def temp_int_lt_code : ast.exp := temporaryCode.temp_int_lt_code
/- HOL4: IntProg$@temp____int_le_code____ : exp -/
def temp_int_le_code : ast.exp := temporaryCode.temp_int_le_code
/- HOL4: IntProg$@temp____int_gt_code____ : exp -/
def temp_int_gt_code : ast.exp := temporaryCode.temp_int_gt_code
/- HOL4: IntProg$@temp____int_ge_code____ : exp -/
def temp_int_ge_code : ast.exp := temporaryCode.temp_int_ge_code
/- HOL4: IntProg$@temp____int_gcd_code____ : exp -/
def temp_int_gcd_code : ast.exp := temporaryCode.temp_int_gcd_code
/- HOL4: IntProg$@temp____int_div_code____ : exp -/
def temp_int_div_code : ast.exp := temporaryCode.temp_int_div_code
/- HOL4: IntProg$@temp____int_cmp_code____ : exp -/
def temp_int_cmp_code : ast.exp := temporaryCode.temp_int_cmp_code
/- HOL4: IntProg$@temp____fromstring_unsafe_code____ : exp -/
def temp_fromstring_unsafe_code : ast.exp := temporaryCode.temp_fromstring_unsafe_code
/- HOL4: IntProg$@temp____fromstring_code____ : exp -/
def temp_fromstring_code : ast.exp := temporaryCode.temp_fromstring_code
/- HOL4: IntProg$@temp____fromnatstring_code____ : exp -/
def temp_fromnatstring_code : ast.exp := temporaryCode.temp_fromnatstring_code
/- HOL4: IntProg$@temp____fromchar_unsafe_code____ : exp -/
def temp_fromchar_unsafe_code : ast.exp := temporaryCode.temp_fromchar_unsafe_code
/- HOL4: IntProg$@temp____fromchar_code____ : exp -/
def temp_fromchar_code : ast.exp := temporaryCode.temp_fromchar_code
/- HOL4: IntProg$@temp____exp_for_dec_enc_code____ : exp -/
def temp_exp_for_dec_enc_code : ast.exp := temporaryCode.temp_exp_for_dec_enc_code
/- HOL4: IntProg$@temp____abs_code____ : exp -/
def temp_abs_code : ast.exp := temporaryCode.temp_abs_code


/- HOL4: i < 10 ==> tochar_side i -/
theorem tochar_side_dec (i : Nat) : i < 10 → tochar_side i := by
  unfold tochar_side
  omega

/- HOL4: !i j k acc. num_to_chars_side i j k acc -/
theorem num_to_chars_side_thm : ∀ i j k acc, num_to_chars_side i j k acc := by
  intro i j k acc
  induction i, j, k, acc using num_to_chars_side.induct <;>
    rw [num_to_chars_side] <;> simp_all only [↓reduceIte]
  · exact tochar_side_dec _ (by omega)
  · exact ⟨trivial,by omega,tochar_side_dec _ (by omega)⟩

/- HOL4: ∀P. (∀str. P 0 str) ∧ (∀v2 str. (∀n'. ¬(SUC v2 ≤ 8) ∧ n' = SUC v2 − 8 ⇒ P n' str) ⇒ P (SUC v2) str) ⇒ ∀v v1. P v v1 -/
theorem fromChars_unsafe_ind :
    ∀ P : Nat → mlstring → Prop,
      (∀ str, P 0 str) ∧
      (∀ v2 str, (∀ n', ¬ (v2 + 1 ≤ 8) ∧ n' = v2 + 1 - 8 → P n' str) → P (v2 + 1) str) →
      ∀ n str, P n str := by
  rintro P ⟨h0, hs⟩ n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s
    cases n with
    | zero => exact h0 s
    | succ n =>
      apply hs
      intro m hm
      exact ih m (by omega) s

/- HOL4: ∀n s. n ≤ LENGTH s ⇒ fromchars_unsafe_side n (strlit s) -/
theorem fromchars_unsafe_side_thm : ∀ n (s : string), n ≤ s.length → fromchars_unsafe_side n (strlit s) := by
  exact fun _ _ h => h

/- HOL4: fromChar char =
    let vc = ORD char in
    if 48 ≤ vc ∧ vc ≤ 57 then
      SOME (vc - 48) else NONE -/
theorem fromChar_thm (c : char) :
    mlint.fromChar c =
      (let vc := ORD c
       if 48 ≤ vc ∧ vc ≤ 57 then some (vc - 48) else none) := by
  unfold mlint.fromChar mlint.fromChar_unsafe isDigit
  have h : ORD (chr '0') = 48 := by decide
  rw [h]
  split <;> simp_all

/- HOL4: ∀P. (∀str. P 0 str) ∧ (∀v2 str. (∀n'. ¬(SUC v2 ≤ 8) ∧ n' = SUC v2 − 8 ⇒ P n' str) ⇒ P (SUC v2) str) ⇒ ∀v v1. P v v1 -/
theorem fromChars_ind :
    ∀ P : Nat → mlstring → Prop,
      (∀ str, P 0 str) ∧
      (∀ v2 str, (∀ n', ¬ (v2 + 1 ≤ 8) ∧ n' = v2 + 1 - 8 → P n' str) → P (v2 + 1) str) →
      ∀ n str, P n str := by
  exact fromChars_unsafe_ind

/- HOL4: ∀n s. n ≤ LENGTH s ⇒ fromchars_side n (strlit s) -/
theorem fromchars_side_thm : ∀ n (s : string), n ≤ s.length → fromchars_side n (strlit s) := by
  exact fun _ _ h => h

end IntProg

namespace Aux.M6PartB
open IntProg HOL mlstring ast «namespace» semanticPrimitives ml_prog mlbasicsProg
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α : Type}

theorem closureEval {env : sem_env v} {x : mlstring} {body : exp} {P Q : v → Prop}
    (h : ∀ w, P w → ml_translator.Eval (write x w env) body Q) :
    AppReturns P (Closure env x body) Q := by
  intro w hw rs po
  obtain ⟨u,more,po',he,hu⟩ := h w hw rs po
  exact ⟨_,_,more,po',u,rfl,he,hu⟩

theorem ifEval {env : sem_env v} {e a b : exp} {p : Prop} {Q : v → Prop}
    (h : ml_translator.Eval env e (BOOL p))
    (ha : p → ml_translator.Eval env a Q) (hb : ¬p → ml_translator.Eval env b Q) :
    ml_translator.Eval env (ast.If e a b) Q := by
  exact Eval_If env e a b True p (¬p) p (fun _ : Unit => Q) () ()
    ⟨fun _ => h,ha,hb⟩ ⟨trivial,fun x => x,fun x => x⟩

def nameChars : mlstring → HOL.string
  | .implode s => s

def nameFind (key : mlstring) : List (mlstring × α) → Option α
  | [] => none
  | (x,v)::xs => if nameChars x = nameChars key then some v else nameFind key xs

theorem shortLookup (e : «namespace» mlstring mlstring α) (k : mlstring) :
    nsLookup e (Short k) = nameFind k (match e with | .Bind l _ => l) := by
  cases e with
  | Bind l m =>
    rw [nsLookup]
    induction l with
    | nil => rfl
    | cons p t ih =>
      obtain ⟨x,v⟩ := p
      cases k; cases x
      simp [ALOOKUP,nameFind,nameChars,ih]

theorem absNat {env : sem_env v} {e : exp} {m : Nat}
    (h : ml_translator.Eval env e (NUM m)) :
    ml_translator.Eval env (ast.Let (some (mlit "k")) e
      (ast.If (App (Test (Compare Lt) IntT) [Var (Short (mlit "k")),Lit (IntLit 0)])
       (App (Arith ast.Sub IntT) [Lit (IntLit 0),Var (Short (mlit "k"))])
       (Var (Short (mlit "k"))))) (NUM m) := by
  apply Eval_Let NUM NUM (fun n => n) _ _ _ _ m
  refine ⟨h,?_⟩
  intro x hx
  have v := Eval_Var_Short _ x hx (mlit "k") (write (mlit "k") x env) (by
    cases env with | mk vs c => cases vs; simp [write,nsBind,nsLookup,ALOOKUP])
  exact ifEval (Eval_NUM_LESS _ _ _ _ _ v (Eval_Val_NUM _ 0)) (by omega) (fun _ => v)

theorem returnFun {env : sem_env v} {name : mlstring} {body : exp} {rs : store v}
    {po : Nat → Nat → Prop} {Q : v → Prop} {x : v} {fn arg : mlstring}
    (q : Q (Closure (write arg x (write fn (Recclosure env [(fn,arg,Fun name body)] fn) env)) name body)) :
    ∃ e a more po' u, do_opapp [Recclosure env [(fn,arg,Fun name body)] fn,x] = some (e,a) ∧
      eval_rel (build_state rs po) e a (build_state (rs ++ more) po') u ∧ Q u := by
  refine ⟨write arg x (write fn (Recclosure env [(fn,arg,Fun name body)] fn) env),
    Fun name body,[],po,_,?_,?_,q⟩
  · simp [do_opapp,MAP,ALL_DISTINCT,find_recfun,build_rec_env,FOLDR,write]
  rw [List.append_nil]
  exact ⟨rfl,0,0,by rw [evaluate.evaluate]⟩

theorem numGcdArrow : Arrow NUM (Arrow NUM NUM) HOL.gcd num_gcd_v := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x hx rs po
    unfold num_gcd_v
    apply returnFun
    · intro n
      apply closureEval
      intro y hy
      refine ifEval (Eval_NUM_EQ _ _ _ m 0
        (Eval_Var_Short _ x hx _ _ ?_) (Eval_Val_NUM _ 0)) ?_ ?_
      · rw [shortLookup]; rfl
      · intro h
        rw [HOL.gcd,h,Nat.gcd_zero_left]
        apply Eval_Var_Short _ y hy
        rw [shortLookup]; rfl
      · intro h
        rw [HOL.gcd,Nat.gcd_rec]
        apply Eval_Arrow NUM NUM (Nat.gcd (n%m)) _ _ _ m
        · apply Eval_Arrow (fun _ : Unit => NUM (n%m)) (Arrow NUM NUM)
            (fun _ => Nat.gcd (n%m)) _ _ _ ()
          · apply Eval_Var_Short _ num_gcd_v
            · exact fun _ => ih _ (Nat.mod_lt _ (by omega))
            · rw [shortLookup]; rfl
          · exact Eval_NUM_MOD _ _ _ n m
              (Eval_Var_Short _ y hy _ _ (by rw [shortLookup]; rfl))
              (Eval_Var_Short _ x hx _ _ (by rw [shortLookup]; rfl)) h
        · exact Eval_Var_Short _ x hx _ _ (by rw [shortLookup]; rfl)

end Aux.M6PartB

namespace IntProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog mlbasicsProg
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- HOL4: (NUM --> NUM --> NUM) gcd$gcd int_gcd_v -/
theorem gcd_v_thm : Arrow NUM (Arrow NUM NUM) HOL.gcd int_gcd_v := by
  intro m
  unfold int_gcd_v
  apply Aux.M6PartB.closureEval
  intro x hx
  apply Eval_Fun
  intro y n hy
  apply Eval_Arrow NUM NUM (HOL.gcd m) _ _ _ n
  · apply Eval_Arrow NUM (Arrow NUM NUM) HOL.gcd _ _ _ m
    · exact Eval_Var_Short _ num_gcd_v Aux.M6PartB.numGcdArrow _ _ (by rw [Aux.M6PartB.shortLookup]; rfl)
    · exact Aux.M6PartB.absNat (Eval_Var_Short _ x hx _ _ (by rw [Aux.M6PartB.shortLookup]; rfl))
  · exact Aux.M6PartB.absNat (Eval_Var_Short _ y hy _ _ (by rw [Aux.M6PartB.shortLookup]; rfl))

/- HOL4: (NUM --> NUM --> ORDERING_TYPE) (num_cmp : num -> num -> ordering) int_cmp_v -/
theorem num_cmp_v_thm : Arrow NUM (Arrow NUM std_prelude.ORDERING_TYPE) HOL.num_cmp int_cmp_v := by
  intro m
  unfold int_cmp_v
  apply Aux.M6PartB.closureEval
  intro x hx
  apply Eval_Fun
  intro y n hy
  refine Aux.M6PartB.ifEval (Eval_NUM_LESS _ _ _ m n
    (Eval_Var_Short _ x hx _ _ ?_) (Eval_Var_Short _ y hy _ _ ?_)) ?_ ?_
  · rw [Aux.M6PartB.shortLookup]; rfl
  · rw [Aux.M6PartB.shortLookup]; rfl
  · intro h
    rw [HOL.num_cmp,num_compare,if_neg (by omega),if_pos h]
    apply Eval_Con _ _ _ [] (TypeStamp (mlit "Less") 3 0)
    refine ⟨?_,by simp [EVERY],?_⟩
    · rw [lookup_cons,Aux.M6PartB.shortLookup]; rfl
    · intro vs hv
      cases vs <;> simp [LIST_REL] at hv
      rfl
  · intro h
    refine Aux.M6PartB.ifEval (Eval_NUM_LESS _ _ _ n m
      (Eval_Var_Short _ y hy _ _ ?_) (Eval_Var_Short _ x hx _ _ ?_)) ?_ ?_
    · rw [Aux.M6PartB.shortLookup]; rfl
    · rw [Aux.M6PartB.shortLookup]; rfl
    · intro g
      rw [HOL.num_cmp,num_compare,if_neg (by omega),if_neg h]
      apply Eval_Con _ _ _ [] (TypeStamp (mlit "Greater") 3 2)
      refine ⟨?_,by simp [EVERY],?_⟩
      · rw [lookup_cons,Aux.M6PartB.shortLookup]; rfl
      · intro vs hv
        cases vs <;> simp [LIST_REL] at hv
        rfl
    · intro g
      rw [HOL.num_cmp,num_compare,if_pos (by omega)]
      apply Eval_Con _ _ _ [] (TypeStamp (mlit "Equal") 3 1)
      refine ⟨?_,by simp [EVERY],?_⟩
      · rw [lookup_cons,Aux.M6PartB.shortLookup]; rfl
      · intro vs hv
        cases vs <;> simp [LIST_REL] at hv
        rfl

end IntProg
