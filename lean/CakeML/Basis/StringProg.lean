import CakeML.Translator.MlTranslator
import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.VectorProg

noncomputable section
open Classical
namespace StringProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open VectorProg 
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: String_substring = substring -/
def String_substring := mlstring.substring
/- HOL4: String_sub = strsub -/
def String_sub := mlstring.strsub
/- HOL4: String_strcat = strcat -/
def String_strcat := mlstring.strcat
/- HOL4: String_size = strlen -/
def String_size := mlstring.strlen
/- HOL4: String_scanNeq = scan_neq -/
def String_scanNeq := mlstring.scan_neq
/- HOL4: String_scanEq = scan_eq -/
def String_scanEq := mlstring.scan_eq
/- HOL4: String_lt = mlstring_lt -/
def String_lt := mlstring.mlstring_lt
/- HOL4: String_le = mlstring_le -/
def String_le := mlstring.mlstring_le
/- HOL4: String_implode = implode -/
def String_implode := mlstring.implode
/- HOL4: String_gt = mlstring_gt -/
def String_gt := mlstring.mlstring_gt
/- HOL4: String_ge = mlstring_ge -/
def String_ge := mlstring.mlstring_ge
/- HOL4: String_explode = explode -/
def String_explode := mlstring.explode
/- HOL4: String_eq = $= -/
def String_eq := @Eq mlstring
/- HOL4: String_concat = concat -/
def String_concat := mlstring.concat
/- HOL4: String_Fast_lt = fast_lt -/
def String_Fast_lt := mlstring.fast_lt
/- HOL4: String_Fast_le = fast_le -/
def String_Fast_le := mlstring.fast_le
/- HOL4: String_Fast_gt = fast_gt -/
def String_Fast_gt := mlstring.fast_gt
/- HOL4: String_Fast_ge = fast_ge -/
def String_Fast_ge := mlstring.fast_ge
/- HOL4: ∀v1 v2 v3. string_substring_side v1 v2 v3 ⇔ v2 + v3 ≤ strlen v1 -/
def string_substring_side (s : mlstring) (i n : Nat) := i+n ≤ strlen s
/- HOL4: ∀v1 v2. string_sub_side v1 v2 ⇔ v2 < strlen v1 -/
def string_sub_side (s : mlstring) (i : Nat) := i < strlen s
/- HOL4: ∀v1 v2 v3 v4. string_scaneq_side v1 v2 v3 v4 ⇔ v1 ≤ strlen v4 ∧ v2 ≤ strlen v4 -/
def string_scaneq_side (i j : Nat) (_ : char) (s : mlstring) := i ≤ strlen s ∧ j ≤ strlen s
/- HOL4: ∀v1 v2 v3 v4. string_scanneq_side v1 v2 v3 v4 ⇔ v1 ≤ strlen v4 ∧ v2 ≤ strlen v4 -/
def string_scanneq_side := string_scaneq_side
/- HOL4: ∀a0 a1 a2 a3.
    translate_aux_side a0 a1 a2 a3 ⇔
    ∀x1_n_. a3 = SUC x1_n_ ⇒ ((T ∧ a2 < strlen a1) ∧ translate_aux_side a0 a1 (a2 + 1) (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_ -/
def translate_aux_side (_ : char → α) (s : mlstring) (i n : Nat) := n = 0 ∨ i+n ≤ strlen s
/- HOL4: ∀v1 v2. translate_side v1 v2 ⇔ translate_aux_side v1 v2 0 (strlen v2) -/
def translate_side (f : char → char) (s : mlstring) := translate_aux_side f s 0 (strlen s)
/- HOL4: ∀v4 v2 v3. extract_side v4 v2 v3 ⇔ ¬(strlen v4 ≤ v2) ⇒ ∀v1. v3 = SOME v1 ⇒ v2 + MIN (strlen v4 − v2) v1 ≤ strlen v4 -/
def extract_side (s : mlstring) (i : Nat) (n : Option Nat) :=
  ¬strlen s ≤ i → ∀ k, n = some k → i + min (strlen s - i) k ≤ strlen s
/- HOL4: ∀a0 a1 a2 a3 a4 a5.
    collate_aux_side a0 a1 a2 a3 a4 a5 ⇔
    ∀x1_n_.
      a5 = SUC x1_n_ ⇒
      (a4 < strlen a2 ∧ a4 < strlen a1) ∧
      (a0 (strsub a1 a4) (strsub a2 a4) = Equal ⇒
       (T ∧ collate_aux_side a0 a1 a2 a3 (a4 + 1) (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_) ∧
      (a0 (strsub a1 a4) (strsub a2 a4) ≠ Equal ⇒ a4 < strlen a2 ∧ a4 < strlen a1) -/
def collate_aux_side (f : char → char → ordering) (x y : mlstring) (o : ordering) (i : Nat) : Nat → Prop
  | 0 => True
  | k+1 => i < strlen y ∧ i < strlen x ∧ (f (strsub x i) (strsub y i) = EQUAL → collate_aux_side f x y o (i+1) k)
/- HOL4: ∀v1 v2 v3.
    collate_1_side v1 v2 v3 ⇔
    (strlen v2 < strlen v3 ⇒ collate_aux_side v1 v2 v3 Less 0 (strlen v2)) ∧
    (¬(strlen v2 < strlen v3) ⇒
     (strlen v3 < strlen v2 ⇒ collate_aux_side v1 v2 v3 Greater 0 (strlen v3)) ∧
     (¬(strlen v3 < strlen v2) ⇒ collate_aux_side v1 v2 v3 Equal 0 (strlen v3))) -/
def collate_1_side (f : char → char → ordering) (x y : mlstring) :=
  if strlen x < strlen y then collate_aux_side f x y LESS 0 (strlen x)
  else if strlen y < strlen x then collate_aux_side f x y GREATER 0 (strlen y)
  else collate_aux_side f x y EQUAL 0 (strlen y)
/- HOL4: ∀a0 a1 a2 a3 a4.
    isstringthere_aux_side a0 a1 a2 a3 a4 ⇔
    ∀x1_n_.
      a4 = SUC x1_n_ ⇒
      (a3 < strlen a1 ∧ a2 < strlen a0) ∧
      (strsub a0 a2 = strsub a1 a3 ⇒
       (T ∧ isstringthere_aux_side a0 a1 (a2 + 1) (a3 + 1) (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_) -/
def isstringthere_aux_side (x y : mlstring) (i j : Nat) : Nat → Prop
  | 0 => True
  | k+1 => j < strlen y ∧ i < strlen x ∧ (strsub x i = strsub y j → isstringthere_aux_side x y (i+1) (j+1) k)
/- HOL4: ∀a0 a1 a2 a3 a4.
    issubstring_aux_side a0 a1 a2 a3 a4 ⇔
    ∀x1_n_.
      a4 = SUC x1_n_ ⇒
      isstringthere_aux_side a0 a1 0 a3 a2 ∧
      (¬isStringThere_aux a0 a1 0 a3 a2 ⇒ (T ∧ issubstring_aux_side a0 a1 a2 (a3 + 1) (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_) -/
def issubstring_aux_side (x y : mlstring) (n i : Nat) : Nat → Prop
  | 0 => True
  | k+1 => isstringthere_aux_side x y 0 i n ∧ (¬isStringThere_aux x y 0 i n → issubstring_aux_side x y n (i+1) k)
/- HOL4: ∀v1 v2.
    issuffix_side v1 v2 ⇔ strlen v1 ≤ strlen v2 ⇒ isstringthere_aux_side v1 v2 0 (strlen v2 − strlen v1) (strlen v1) -/
def issuffix_side (x y : mlstring) :=
  strlen x ≤ strlen y → isstringthere_aux_side x y 0 (strlen y - strlen x) (strlen x)
/- HOL4: ∀v1 v2. isprefix_side v1 v2 ⇔ strlen v1 ≤ strlen v2 ⇒ isstringthere_aux_side v1 v2 0 0 (strlen v1) -/
def isprefix_side (x y : mlstring) :=
  strlen x ≤ strlen y → isstringthere_aux_side x y 0 0 (strlen x)
/- HOL4: ∀v1 v2.
    issubstring_side v1 v2 ⇔
    strlen v1 ≤ strlen v2 ⇒ issubstring_aux_side v1 v2 (strlen v1) 0 (strlen v2 + 1 − strlen v1) -/
def issubstring_side (x y : mlstring) :=
  strlen x ≤ strlen y → issubstring_aux_side x y (strlen x) 0 (strlen y + 1 - strlen x)
/- HOL4: ∀a0 a1 a2 a3 a4.
    tokens_alt_aux_side a0 a1 a2 a3 a4 ⇔
    (a3 < a4 ⇒
     a3 < strlen a1 ∧
     (a0 (strsub a1 a3) ⇒
      (a2 = a3 ⇒ T ∧ tokens_alt_aux_side a0 a1 (a2 + 1) (a3 + 1) a4) ∧
      (a2 ≠ a3 ⇒ ((T ∧ a2 + (a3 − a2) ≤ strlen a1) ∧ tokens_alt_aux_side a0 a1 (a3 + 1) (a3 + 1) a4) ∧ a2 ≤ a3)) ∧
     (¬a0 (strsub a1 a3) ⇒ T ∧ tokens_alt_aux_side a0 a1 a2 (a3 + 1) a4)) ∧
    (¬(a3 < a4) ⇒ a2 ≠ a3 ⇒ a2 + (a3 − a2) ≤ strlen a1 ∧ a2 ≤ a3) -/
def tokens_alt_aux_side (p : char → Prop) (s : mlstring) (i j k : Nat) : Prop :=
  if j < k then j < strlen s ∧
    (if p (strsub s j) then i ≤ j ∧ tokens_alt_aux_side p s (j+1) (j+1) k
     else tokens_alt_aux_side p s i (j+1) k)
  else i = j ∨ i ≤ j ∧ j ≤ strlen s
termination_by k-j
decreasing_by all_goals omega
/- HOL4: ∀v1 v2. tokens_side v1 v2 ⇔ tokens_alt_aux_side v1 v2 0 0 (strlen v2) -/
def tokens_side (p : char → Prop) (s : mlstring) := tokens_alt_aux_side p s 0 0 (strlen s)
/- HOL4: ∀a0 a1 a2 a3 a4.
    fields_alt_aux_side a0 a1 a2 a3 a4 ⇔
    (a3 < a4 ⇒
     a3 < strlen a1 ∧
     (a0 (strsub a1 a3) ⇒ ((T ∧ a2 + (a3 − a2) ≤ strlen a1) ∧ fields_alt_aux_side a0 a1 (a3 + 1) (a3 + 1) a4) ∧ a2 ≤ a3) ∧
     (¬a0 (strsub a1 a3) ⇒ T ∧ fields_alt_aux_side a0 a1 a2 (a3 + 1) a4)) ∧
    (¬(a3 < a4) ⇒ a2 + (a3 − a2) ≤ strlen a1 ∧ a2 ≤ a3) -/
def fields_alt_aux_side (p : char → Prop) (s : mlstring) (i j k : Nat) : Prop :=
  if j < k then j < strlen s ∧
    (if p (strsub s j) then i ≤ j ∧ fields_alt_aux_side p s (j+1) (j+1) k
     else fields_alt_aux_side p s i (j+1) k)
  else i ≤ j ∧ j ≤ strlen s
termination_by k-j
decreasing_by all_goals omega
/- HOL4: ∀v1 v2. fields_side v1 v2 ⇔ fields_alt_aux_side v1 v2 0 0 (strlen v2) -/
def fields_side (p : char → Prop) (s : mlstring) := fields_alt_aux_side p s 0 0 (strlen s)
/- HOL4: string_lt_v =
  Closure (merge_env empty_env (merge_env VectorProg_env_38 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Lt) StrT) [Var (Short «v1»); Var (Short «v2»)])) -/
def string_lt_v : v :=
  Closure (merge_env empty_env (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Lt) StrT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: StringProg_env = write «<» string_lt_v empty_env -/
def StringProg_env : sem_env v :=
  write (mlit "<") string_lt_v empty_env
/- HOL4: string_le_v =
  Closure (merge_env StringProg_env (merge_env VectorProg_env_38 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Leq) StrT) [Var (Short «v1»); Var (Short «v2»)])) -/
def string_le_v : v :=
  Closure (merge_env StringProg_env (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Leq) StrT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: StringProg_env_0 = write «<=» string_le_v StringProg_env -/
def StringProg_env_0 : sem_env v :=
  write (mlit "<=") string_le_v StringProg_env
/- HOL4: string_gt_v =
  Closure (merge_env StringProg_env_0 (merge_env VectorProg_env_38 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Gt) StrT) [Var (Short «v1»); Var (Short «v2»)])) -/
def string_gt_v : v :=
  Closure (merge_env StringProg_env_0 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Gt) StrT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: StringProg_env_1 = write «>» string_gt_v StringProg_env_0 -/
def StringProg_env_1 : sem_env v :=
  write (mlit ">") string_gt_v StringProg_env_0
/- HOL4: string_ge_v =
  Closure (merge_env StringProg_env_1 (merge_env VectorProg_env_38 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Geq) StrT) [Var (Short «v1»); Var (Short «v2»)])) -/
def string_ge_v : v :=
  Closure (merge_env StringProg_env_1 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Geq) StrT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: StringProg_env_2 = write «>=» string_ge_v StringProg_env_1 -/
def StringProg_env_2 : sem_env v :=
  write (mlit ">=") string_ge_v StringProg_env_1
/- HOL4: string_fast_lt_v =
  Closure (merge_env empty_env (merge_env StringProg_env_2 (merge_env VectorProg_env_38 init_env))) «v1»
    (Fun «v2» (App (Test (AltCompare Lt) StrT) [Var (Short «v1»); Var (Short «v2»)])) -/
def string_fast_lt_v : v :=
  Closure (merge_env empty_env (merge_env StringProg_env_2 (merge_env VectorProg_env_38 init_env))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (AltCompare ast.Lt) StrT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: StringProg_env_3 = write «<» string_fast_lt_v empty_env -/
def StringProg_env_3 : sem_env v :=
  write (mlit "<") string_fast_lt_v empty_env
/- HOL4: string_fast_le_v =
  Closure (merge_env StringProg_env_3 (merge_env StringProg_env_2 (merge_env VectorProg_env_38 init_env))) «v1»
    (Fun «v2» (App (Test (AltCompare Leq) StrT) [Var (Short «v1»); Var (Short «v2»)])) -/
def string_fast_le_v : v :=
  Closure (merge_env StringProg_env_3 (merge_env StringProg_env_2 (merge_env VectorProg_env_38 init_env))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (AltCompare ast.Leq) StrT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: StringProg_env_4 = write «<=» string_fast_le_v StringProg_env_3 -/
def StringProg_env_4 : sem_env v :=
  write (mlit "<=") string_fast_le_v StringProg_env_3
/- HOL4: string_fast_gt_v =
  Closure (merge_env StringProg_env_4 (merge_env StringProg_env_2 (merge_env VectorProg_env_38 init_env))) «v1»
    (Fun «v2» (App (Test (AltCompare Gt) StrT) [Var (Short «v1»); Var (Short «v2»)])) -/
def string_fast_gt_v : v :=
  Closure (merge_env StringProg_env_4 (merge_env StringProg_env_2 (merge_env VectorProg_env_38 init_env))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (AltCompare ast.Gt) StrT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: StringProg_env_5 = write «>» string_fast_gt_v StringProg_env_4 -/
def StringProg_env_5 : sem_env v :=
  write (mlit ">") string_fast_gt_v StringProg_env_4
/- HOL4: string_fast_ge_v =
  Closure (merge_env StringProg_env_5 (merge_env StringProg_env_2 (merge_env VectorProg_env_38 init_env))) «v1»
    (Fun «v2» (App (Test (AltCompare Geq) StrT) [Var (Short «v1»); Var (Short «v2»)])) -/
def string_fast_ge_v : v :=
  Closure (merge_env StringProg_env_5 (merge_env StringProg_env_2 (merge_env VectorProg_env_38 init_env))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (AltCompare ast.Geq) StrT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: StringProg_env_6 = write «>=» string_fast_ge_v StringProg_env_5 -/
def StringProg_env_6 : sem_env v :=
  write (mlit ">=") string_fast_ge_v StringProg_env_5
/- HOL4: fast_compare_v =
  Closure (merge_env StringProg_env_6 (merge_env StringProg_env_2 (merge_env VectorProg_env_38 init_env))) «v1»
    (Fun «v2»
       (If (App (Test (AltCompare Lt) StrT) [Var (Short «v1»); Var (Short «v2»)]) (Con (SOME (Short «Less»)) [])
          (If (App (Test (AltCompare Leq) StrT) [Var (Short «v1»); Var (Short «v2»)]) (Con (SOME (Short «Equal»)) [])
             (Con (SOME (Short «Greater»)) [])))) -/
def fast_compare_v : v :=
  Closure (merge_env StringProg_env_6 (merge_env StringProg_env_2 (merge_env VectorProg_env_38 init_env))) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test (AltCompare ast.Lt) StrT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Less"))) []) (ast.If (ast.App (ast.Test (AltCompare ast.Leq) StrT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Equal"))) []) (ast.Con (some (Short (mlit "Greater"))) []))))
/- HOL4: StringProg_env_7 = write «compare» fast_compare_v StringProg_env_6 -/
def StringProg_env_7 : sem_env v :=
  write (mlit "compare") fast_compare_v StringProg_env_6
/- HOL4: StringProg_env_8 = write_mod «Fast» StringProg_env_7 StringProg_env_2 -/
def StringProg_env_8 : sem_env v :=
  write_mod (mlit "Fast") StringProg_env_7 StringProg_env_2
/- HOL4: string_sub_v =
  Closure (merge_env StringProg_env_8 (merge_env VectorProg_env_38 init_env)) «v1»
    (Fun «v2» (App Strsub [Var (Short «v1»); Var (Short «v2»)])) -/
def string_sub_v : v :=
  Closure (merge_env StringProg_env_8 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Strsub [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: StringProg_env_9 = write «sub» string_sub_v StringProg_env_8 -/
def StringProg_env_9 : sem_env v :=
  write (mlit "sub") string_sub_v StringProg_env_8
/- HOL4: string_scaneq_v =
  Closure (merge_env StringProg_env_9 (merge_env VectorProg_env_38 init_env)) «v1»
    (Fun «v2»
       (Fun «v3» (Fun «v4» (App StrScanEq [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»); Var (Short «v4»)])))) -/
def string_scaneq_v : v :=
  Closure (merge_env StringProg_env_9 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.App StrScanEq [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v4"))]))))
/- HOL4: StringProg_env_10 = write «scanEq» string_scaneq_v StringProg_env_9 -/
def StringProg_env_10 : sem_env v :=
  write (mlit "scanEq") string_scaneq_v StringProg_env_9
/- HOL4: string_scanneq_v =
  Closure (merge_env StringProg_env_10 (merge_env VectorProg_env_38 init_env)) «v1»
    (Fun «v2»
       (Fun «v3» (Fun «v4» (App StrScanNeq [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»); Var (Short «v4»)])))) -/
def string_scanneq_v : v :=
  Closure (merge_env StringProg_env_10 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.App StrScanNeq [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v4"))]))))
/- HOL4: StringProg_env_11 = write «scanNeq» string_scanneq_v StringProg_env_10 -/
def StringProg_env_11 : sem_env v :=
  write (mlit "scanNeq") string_scanneq_v StringProg_env_10
/- HOL4: string_implode_v =
  Closure (merge_env StringProg_env_11 (merge_env VectorProg_env_38 init_env)) «v1» (App Implode [Var (Short «v1»)]) -/
def string_implode_v : v :=
  Closure (merge_env StringProg_env_11 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.App Implode [ast.Var (Short (mlit "v1"))])
/- HOL4: StringProg_env_12 = write «implode» string_implode_v StringProg_env_11 -/
def StringProg_env_12 : sem_env v :=
  write (mlit "implode") string_implode_v StringProg_env_11
/- HOL4: string_explode_v =
  Closure (merge_env StringProg_env_12 (merge_env VectorProg_env_38 init_env)) «v1» (App Explode [Var (Short «v1»)]) -/
def string_explode_v : v :=
  Closure (merge_env StringProg_env_12 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.App Explode [ast.Var (Short (mlit "v1"))])
/- HOL4: StringProg_env_13 = write «explode» string_explode_v StringProg_env_12 -/
def StringProg_env_13 : sem_env v :=
  write (mlit "explode") string_explode_v StringProg_env_12
/- HOL4: string_size_v =
  Closure (merge_env StringProg_env_13 (merge_env VectorProg_env_38 init_env)) «v1» (App Strlen [Var (Short «v1»)]) -/
def string_size_v : v :=
  Closure (merge_env StringProg_env_13 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.App Strlen [ast.Var (Short (mlit "v1"))])
/- HOL4: StringProg_env_14 = write «size» string_size_v StringProg_env_13 -/
def StringProg_env_14 : sem_env v :=
  write (mlit "size") string_size_v StringProg_env_13
/- HOL4: string_concat_v =
  Closure (merge_env StringProg_env_14 (merge_env VectorProg_env_38 init_env)) «v1» (App Strcat [Var (Short «v1»)]) -/
def string_concat_v : v :=
  Closure (merge_env StringProg_env_14 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.App Strcat [ast.Var (Short (mlit "v1"))])
/- HOL4: StringProg_env_15 = write «concat» string_concat_v StringProg_env_14 -/
def StringProg_env_15 : sem_env v :=
  write (mlit "concat") string_concat_v StringProg_env_14
/- HOL4: string_substring_v =
  Closure (merge_env StringProg_env_15 (merge_env VectorProg_env_38 init_env)) «v1»
    (Fun «v2» (Fun «v3» (App CopyStrStr [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)]))) -/
def string_substring_v : v :=
  Closure (merge_env StringProg_env_15 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App CopyStrStr [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))])))
/- HOL4: StringProg_env_16 = write «substring» string_substring_v StringProg_env_15 -/
def StringProg_env_16 : sem_env v :=
  write (mlit "substring") string_substring_v StringProg_env_15
/- HOL4: strcat_v =
  Closure (merge_env StringProg_env_16 (merge_env VectorProg_env_38 init_env)) «v1»
    (Fun «v2»
       (App Strcat
          [Con (SOME (Short «::»))
             [Var (Short «v1»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]])) -/
def strcat_v : v :=
  Closure (merge_env StringProg_env_16 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Strcat [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "[]"))) []]]]))
/- HOL4: StringProg_env_17 = write «strcat» strcat_v StringProg_env_16 -/
def StringProg_env_17 : sem_env v :=
  write (mlit "strcat") strcat_v StringProg_env_16
/- HOL4: string_strcat_v =
  Closure (merge_env StringProg_env_17 (merge_env VectorProg_env_38 init_env)) «v1»
    (Fun «v2» (App Opapp [App Opapp [Var (Short «strcat»); Var (Short «v1»)]; Var (Short «v2»)])) -/
def string_strcat_v : v :=
  Closure (merge_env StringProg_env_17 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "strcat")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]))
/- HOL4: StringProg_env_18 = write «^» string_strcat_v StringProg_env_17 -/
def StringProg_env_18 : sem_env v :=
  write (mlit "^") string_strcat_v StringProg_env_17
/- HOL4: string_eq_v =
  Closure (merge_env StringProg_env_18 (merge_env VectorProg_env_38 init_env)) «v1»
    (Fun «v2» (App (Test Equal StrT) [Var (Short «v1»); Var (Short «v2»)])) -/
def string_eq_v : v :=
  Closure (merge_env StringProg_env_18 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test ast.Equal StrT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: StringProg_env_19 = write «=» string_eq_v StringProg_env_18 -/
def StringProg_env_19 : sem_env v :=
  write (mlit "=") string_eq_v StringProg_env_18
/- HOL4: extract_v =
  Closure (merge_env StringProg_env_19 (merge_env VectorProg_env_38 init_env)) «v4»
    (Fun «v2»
       (Fun «v3»
          (If (App (Test (Compare Leq) IntT) [App Strlen [Var (Short «v4»)]; Var (Short «v2»)]) (Lit (StrLit «»))
             (Mat (Var (Short «v3»))
                [(Pcon (SOME (Short «None»)) [],
                  App CopyStrStr
                    [Var (Short «v4»); Var (Short «v2»);
                     App (Arith Sub IntT) [App Strlen [Var (Short «v4»)]; Var (Short «v2»)]]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                  App CopyStrStr
                    [Var (Short «v4»); Var (Short «v2»);
                     App Opapp
                       [App Opapp
                          [Var (Short «min»); App (Arith Sub IntT) [App Strlen [Var (Short «v4»)]; Var (Short «v2»)]];
                        Var (Short «v1»)]])])))) -/
def extract_v : v :=
  Closure (merge_env StringProg_env_19 (merge_env VectorProg_env_38 init_env)) (mlit "v4") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App Strlen [ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))]) (ast.Lit (ast.StrLit (mlit ""))) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App CopyStrStr [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2")), ast.App (ast.Arith ast.Sub IntT) [ast.App Strlen [ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))]]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.App CopyStrStr [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "min")), ast.App (ast.Arith ast.Sub IntT) [ast.App Strlen [ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]])]))))
/- HOL4: StringProg_env_20 = write «extract» extract_v StringProg_env_19 -/
def StringProg_env_20 : sem_env v :=
  write (mlit "extract") extract_v StringProg_env_19
/- HOL4: concatwith_v =
  Closure (merge_env StringProg_env_20 (merge_env VectorProg_env_38 init_env)) «v2»
    (Fun «v1»
       (App Strcat [App Opapp [App Opapp [Var (Long «List» (Short «intersperse»)); Var (Short «v2»)]; Var (Short «v1»)]])) -/
def concatwith_v : v :=
  Closure (merge_env StringProg_env_20 (merge_env VectorProg_env_38 init_env)) (mlit "v2") (ast.Fun (mlit "v1") (ast.App Strcat [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "intersperse"))), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]]))
/- HOL4: StringProg_env_21 = write «concatWith» concatwith_v StringProg_env_20 -/
def StringProg_env_21 : sem_env v :=
  write (mlit "concatWith") concatwith_v StringProg_env_20
/- HOL4: chr_to_str_v =
  Closure (merge_env StringProg_env_21 (merge_env VectorProg_env_38 init_env)) «v1»
    (App Implode [Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]) -/
def chr_to_str_v : v :=
  Closure (merge_env StringProg_env_21 (merge_env VectorProg_env_38 init_env)) (mlit "v1") (ast.App Implode [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "[]"))) []]])
/- HOL4: StringProg_env_22 = write «str» chr_to_str_v StringProg_env_21 -/
def StringProg_env_22 : sem_env v :=
  write (mlit "str") chr_to_str_v StringProg_env_21
/- HOL4: translate_aux_v =
  Recclosure (merge_env empty_env (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))
    [(«translate_aux»,«v1»,
      Fun «v4»
        (Fun «v2»
           (Fun «v3»
              (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
                 (Con (SOME (Short «::»))
                    [App Opapp [Var (Short «v1»); App Strsub [Var (Short «v4»); Var (Short «v2»)]];
                     App Opapp
                       [App Opapp
                          [App Opapp [App Opapp [Var (Short «translate_aux»); Var (Short «v1»)]; Var (Short «v4»)];
                           App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                        App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]]])))))] «translate_aux» -/
def translate_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))) [((mlit "translate_aux"),(mlit "v1"), ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "[]"))) []) (ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Strsub [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "translate_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]]])))))] (mlit "translate_aux")
/- HOL4: StringProg_env_23 = write «translate_aux» translate_aux_v empty_env -/
def StringProg_env_23 : sem_env v :=
  write (mlit "translate_aux") translate_aux_v empty_env
/- HOL4: translate_v =
  Closure
    (merge_env empty_env
       (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))) «v1»
    (Fun «v2»
       (App Implode
          [App Opapp
             [App Opapp
                [App Opapp [App Opapp [Var (Short «translate_aux»); Var (Short «v1»)]; Var (Short «v2»)];
                 Lit (IntLit 0)]; App Strlen [Var (Short «v2»)]]])) -/
def translate_v : v :=
  Closure (merge_env empty_env (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Implode [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "translate_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 0)], ast.App Strlen [ast.Var (Short (mlit "v2"))]]]))
/- HOL4: StringProg_env_24 = write «translate» translate_v empty_env -/
def StringProg_env_24 : sem_env v :=
  write (mlit "translate") translate_v empty_env
/- HOL4: splitl_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env StringProg_env_24
          (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))
    [(«splitl_aux»,«v1»,
      Fun «v3»
        (Fun «v2»
           (If
              (Log Andalso (App (Test (Compare Lt) IntT) [Var (Short «v2»); App Strlen [Var (Short «v3»)]])
                 (App Opapp [Var (Short «v1»); App Strsub [Var (Short «v3»); Var (Short «v2»)]]))
              (App Opapp
                 [App Opapp [App Opapp [Var (Short «splitl_aux»); Var (Short «v1»)]; Var (Short «v3»)];
                  App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]])
              (Con NONE
                 [App Opapp
                    [App Opapp [App Opapp [Var (Short «extract»); Var (Short «v3»)]; Lit (IntLit 0)];
                     Con (SOME (Short «Some»)) [Var (Short «v2»)]];
                  App Opapp
                    [App Opapp [App Opapp [Var (Short «extract»); Var (Short «v3»)]; Var (Short «v2»)];
                     Con (SOME (Short «None»)) []]]))))] «splitl_aux» -/
def splitl_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))))) [((mlit "splitl_aux"),(mlit "v1"), ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.If (ast.Log Andalso (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v2")), ast.App Strlen [ast.Var (Short (mlit "v3"))]]) (ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Strsub [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]])) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "splitl_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]]) (ast.Con none [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "extract")), ast.Var (Short (mlit "v3"))], ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v2"))]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "extract")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "None"))) []]]))))] (mlit "splitl_aux")
/- HOL4: StringProg_env_25 = write «splitl_aux» splitl_aux_v empty_env -/
def StringProg_env_25 : sem_env v :=
  write (mlit "splitl_aux") splitl_aux_v empty_env
/- HOL4: splitl_v =
  Closure
    (merge_env empty_env
       (merge_env StringProg_env_25
          (merge_env StringProg_env_24
             (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))) «v1»
    (Fun «v2»
       (App Opapp [App Opapp [App Opapp [Var (Short «splitl_aux»); Var (Short «v1»)]; Var (Short «v2»)]; Lit (IntLit 0)])) -/
def splitl_v : v :=
  Closure (merge_env empty_env (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "splitl_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 0)]))
/- HOL4: StringProg_env_26 = write «split» splitl_v empty_env -/
def StringProg_env_26 : sem_env v :=
  write (mlit "split") splitl_v empty_env
/- HOL4: tokens_alt_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env StringProg_env_26
          (merge_env StringProg_env_25
             (merge_env StringProg_env_24
                (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))
    [(«tokens_alt_aux»,«v1»,
      Fun «v5»
        (Fun «v2»
           (Fun «v3»
              (Fun «v4»
                 (If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Var (Short «v4»)])
                    (If (App Opapp [Var (Short «v1»); App Strsub [Var (Short «v5»); Var (Short «v3»)]])
                       (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «v3»)])
                          (App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «tokens_alt_aux»); Var (Short «v1»)]; Var (Short «v5»)];
                                    App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                                 App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]; Var (Short «v4»)])
                          (Con (SOME (Short «::»))
                             [App CopyStrStr
                                [Var (Short «v5»); Var (Short «v2»);
                                 App (Arith Sub IntT) [Var (Short «v3»); Var (Short «v2»)]];
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «tokens_alt_aux»); Var (Short «v1»)]; Var (Short «v5»)];
                                       App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                                    App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]; Var (Short «v4»)]]))
                       (App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «tokens_alt_aux»); Var (Short «v1»)]; Var (Short «v5»)];
                                 Var (Short «v2»)]; App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                           Var (Short «v4»)]))
                    (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «v3»)]) (Con (SOME (Short «[]»)) [])
                       (Con (SOME (Short «::»))
                          [App CopyStrStr
                             [Var (Short «v5»); Var (Short «v2»);
                              App (Arith Sub IntT) [Var (Short «v3»); Var (Short «v2»)]]; Con (SOME (Short «[]»)) []])))))))]
    «tokens_alt_aux» -/
def tokens_alt_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))))))) [((mlit "tokens_alt_aux"),(mlit "v1"), ast.Fun (mlit "v5") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v4"))]) (ast.If (ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Strsub [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v3"))]]) (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "tokens_alt_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v5"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v4"))]) (ast.Con (some (Short (mlit "::"))) [ast.App CopyStrStr [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "tokens_alt_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v5"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v4"))]])) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "tokens_alt_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v4"))])) (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]) (ast.Con (some (Short (mlit "[]"))) []) (ast.Con (some (Short (mlit "::"))) [ast.App CopyStrStr [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]], ast.Con (some (Short (mlit "[]"))) []])))))))] (mlit "tokens_alt_aux")
/- HOL4: StringProg_env_27 = write «tokens_alt_aux» tokens_alt_aux_v empty_env -/
def StringProg_env_27 : sem_env v :=
  write (mlit "tokens_alt_aux") tokens_alt_aux_v empty_env
/- HOL4: tokens_v =
  Closure
    (merge_env empty_env
       (merge_env StringProg_env_27
          (merge_env StringProg_env_26
             (merge_env StringProg_env_25
                (merge_env StringProg_env_24
                   (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))))))))
    «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp
                [App Opapp [App Opapp [Var (Short «tokens_alt_aux»); Var (Short «v1»)]; Var (Short «v2»)];
                 Lit (IntLit 0)]; Lit (IntLit 0)]; App Strlen [Var (Short «v2»)]])) -/
def tokens_v : v :=
  Closure (merge_env empty_env (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "tokens_alt_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 0)], ast.Lit (ast.IntLit 0)], ast.App Strlen [ast.Var (Short (mlit "v2"))]]))
/- HOL4: StringProg_env_28 = write «tokens» tokens_v empty_env -/
def StringProg_env_28 : sem_env v :=
  write (mlit "tokens") tokens_v empty_env
/- HOL4: fields_alt_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env StringProg_env_28
          (merge_env StringProg_env_27
             (merge_env StringProg_env_26
                (merge_env StringProg_env_25
                   (merge_env StringProg_env_24
                      (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))
    [(«fields_alt_aux»,«v1»,
      Fun «v5»
        (Fun «v2»
           (Fun «v3»
              (Fun «v4»
                 (If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Var (Short «v4»)])
                    (If (App Opapp [Var (Short «v1»); App Strsub [Var (Short «v5»); Var (Short «v3»)]])
                       (Con (SOME (Short «::»))
                          [App CopyStrStr
                             [Var (Short «v5»); Var (Short «v2»);
                              App (Arith Sub IntT) [Var (Short «v3»); Var (Short «v2»)]];
                           App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «fields_alt_aux»); Var (Short «v1»)]; Var (Short «v5»)];
                                    App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                                 App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]; Var (Short «v4»)]])
                       (App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «fields_alt_aux»); Var (Short «v1»)]; Var (Short «v5»)];
                                 Var (Short «v2»)]; App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                           Var (Short «v4»)]))
                    (Con (SOME (Short «::»))
                       [App CopyStrStr
                          [Var (Short «v5»); Var (Short «v2»);
                           App (Arith Sub IntT) [Var (Short «v3»); Var (Short «v2»)]]; Con (SOME (Short «[]»)) []]))))))]
    «fields_alt_aux» -/
def fields_alt_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))))))))) [((mlit "fields_alt_aux"),(mlit "v1"), ast.Fun (mlit "v5") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v4"))]) (ast.If (ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Strsub [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v3"))]]) (ast.Con (some (Short (mlit "::"))) [ast.App CopyStrStr [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fields_alt_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v5"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v4"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fields_alt_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v4"))])) (ast.Con (some (Short (mlit "::"))) [ast.App CopyStrStr [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]], ast.Con (some (Short (mlit "[]"))) []]))))))] (mlit "fields_alt_aux")
/- HOL4: StringProg_env_29 = write «fields_alt_aux» fields_alt_aux_v empty_env -/
def StringProg_env_29 : sem_env v :=
  write (mlit "fields_alt_aux") fields_alt_aux_v empty_env
/- HOL4: fields_v =
  Closure
    (merge_env empty_env
       (merge_env StringProg_env_29
          (merge_env StringProg_env_28
             (merge_env StringProg_env_27
                (merge_env StringProg_env_26
                   (merge_env StringProg_env_25
                      (merge_env StringProg_env_24
                         (merge_env StringProg_env_23
                            (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp
                [App Opapp [App Opapp [Var (Short «fields_alt_aux»); Var (Short «v1»)]; Var (Short «v2»)];
                 Lit (IntLit 0)]; Lit (IntLit 0)]; App Strlen [Var (Short «v2»)]])) -/
def fields_v : v :=
  Closure (merge_env empty_env (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "fields_alt_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 0)], ast.Lit (ast.IntLit 0)], ast.App Strlen [ast.Var (Short (mlit "v2"))]]))
/- HOL4: StringProg_env_30 = write «fields» fields_v empty_env -/
def StringProg_env_30 : sem_env v :=
  write (mlit "fields") fields_v empty_env
/- HOL4: str_findi_v =
  Recclosure
    (merge_env StringProg_env_30
       (merge_env StringProg_env_29
          (merge_env StringProg_env_28
             (merge_env StringProg_env_27
                (merge_env StringProg_env_26
                   (merge_env StringProg_env_25
                      (merge_env StringProg_env_24
                         (merge_env StringProg_env_23
                            (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))))))))))
    [(«findi»,«v1»,
      Fun «v2»
        (Fun «v3»
           (If (App (Test (Compare Lt) IntT) [Var (Short «v2»); App Strlen [Var (Short «v3»)]])
              (If (App Opapp [Var (Short «v1»); App Strsub [Var (Short «v3»); Var (Short «v2»)]])
                 (Con (SOME (Short «Some»)) [Var (Short «v2»)])
                 (App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «findi»); Var (Short «v1»)];
                        App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]]; Var (Short «v3»)]))
              (Con (SOME (Short «None»)) []))))] «findi» -/
def str_findi_v : v :=
  Recclosure (merge_env StringProg_env_30 (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))) [((mlit "findi"),(mlit "v1"), ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v2")), ast.App Strlen [ast.Var (Short (mlit "v3"))]]) (ast.If (ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Strsub [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v2"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "findi")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v3"))])) (ast.Con (some (Short (mlit "None"))) []))))] (mlit "findi")
/- HOL4: StringProg_env_31 = write «findi» str_findi_v StringProg_env_30 -/
def StringProg_env_31 : sem_env v :=
  write (mlit "findi") str_findi_v StringProg_env_30
/- HOL4: isstringthere_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env StringProg_env_31
          (merge_env StringProg_env_29
             (merge_env StringProg_env_28
                (merge_env StringProg_env_27
                   (merge_env StringProg_env_26
                      (merge_env StringProg_env_25
                         (merge_env StringProg_env_24
                            (merge_env StringProg_env_23
                               (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))
    [(«isstringthere_aux»,«v2»,
      Fun «v4»
        (Fun «v3»
           (Fun «v5»
              (Fun «v1»
                 (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                    (If
                       (App (Test Equal CharT)
                          [App Strsub [Var (Short «v2»); Var (Short «v3»)];
                           App Strsub [Var (Short «v4»); Var (Short «v5»)]])
                       (App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «isstringthere_aux»); Var (Short «v2»)]; Var (Short «v4»)];
                                 App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                              App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)]];
                           App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]])
                       (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))))))] «isstringthere_aux» -/
def isstringthere_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env StringProg_env_31 (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))))))))))) [((mlit "isstringthere_aux"),(mlit "v2"), ast.Fun (mlit "v4") (ast.Fun (mlit "v3") (ast.Fun (mlit "v5") (ast.Fun (mlit "v1") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.If (ast.App (ast.Test ast.Equal CharT) [ast.App Strsub [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))], ast.App Strsub [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v5"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "isstringthere_aux")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])))))))] (mlit "isstringthere_aux")
/- HOL4: StringProg_env_32 = write «isstringthere_aux» isstringthere_aux_v empty_env -/
def StringProg_env_32 : sem_env v :=
  write (mlit "isstringthere_aux") isstringthere_aux_v empty_env
/- HOL4: issubstring_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env StringProg_env_32
          (merge_env StringProg_env_31
             (merge_env StringProg_env_29
                (merge_env StringProg_env_28
                   (merge_env StringProg_env_27
                      (merge_env StringProg_env_26
                         (merge_env StringProg_env_25
                            (merge_env StringProg_env_24
                               (merge_env StringProg_env_23
                                  (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))))))))))))
    [(«isSubstring»,«v4»,
      Fun «v5»
        (Fun «v1»
           (Fun «v2»
              (Fun «v3»
                 (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
                    (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                    (If
                       (App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «isstringthere_aux»); Var (Short «v4»)]; Var (Short «v5»)];
                                 Lit (IntLit 0)]; Var (Short «v2»)]; Var (Short «v1»)])
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                       (App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp [App Opapp [Var (Short «isSubstring»); Var (Short «v4»)]; Var (Short «v5»)];
                                 Var (Short «v1»)]; App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                           App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]])))))))] «isSubstring» -/
def issubstring_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env StringProg_env_32 (merge_env StringProg_env_31 (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))) [((mlit "isSubstring"),(mlit "v4"), ast.Fun (mlit "v5") (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.If (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "isstringthere_aux")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "isSubstring")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]])))))))] (mlit "isSubstring")
/- HOL4: StringProg_env_33 = write «isSubstring» issubstring_aux_v empty_env -/
def StringProg_env_33 : sem_env v :=
  write (mlit "isSubstring") issubstring_aux_v empty_env
/- HOL4: issubstring_v =
  Closure
    (merge_env StringProg_env_33
       (merge_env StringProg_env_32
          (merge_env StringProg_env_31
             (merge_env StringProg_env_29
                (merge_env StringProg_env_28
                   (merge_env StringProg_env_27
                      (merge_env StringProg_env_26
                         (merge_env StringProg_env_25
                            (merge_env StringProg_env_24
                               (merge_env StringProg_env_23
                                  (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))) «v1»
    (Fun «v2»
       (If (App (Test (Compare Leq) IntT) [App Strlen [Var (Short «v1»)]; App Strlen [Var (Short «v2»)]])
          (App Opapp
             [App Opapp
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «isSubstring»); Var (Short «v1»)]; Var (Short «v2»)];
                    App Strlen [Var (Short «v1»)]]; Lit (IntLit 0)];
              App (Arith Add IntT)
                [App (Arith Sub IntT) [App Strlen [Var (Short «v2»)]; App Strlen [Var (Short «v1»)]]; Lit (IntLit 1)]])
          (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))) -/
def issubstring_v : v :=
  Closure (merge_env StringProg_env_33 (merge_env StringProg_env_32 (merge_env StringProg_env_31 (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App Strlen [ast.Var (Short (mlit "v1"))], ast.App Strlen [ast.Var (Short (mlit "v2"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "isSubstring")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.App Strlen [ast.Var (Short (mlit "v1"))]], ast.Lit (ast.IntLit 0)], ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Sub IntT) [ast.App Strlen [ast.Var (Short (mlit "v2"))], ast.App Strlen [ast.Var (Short (mlit "v1"))]], ast.Lit (ast.IntLit 1)]]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])))
/- HOL4: StringProg_env_34 = write «isSubstring» issubstring_v StringProg_env_33 -/
def StringProg_env_34 : sem_env v :=
  write (mlit "isSubstring") issubstring_v StringProg_env_33
/- HOL4: issuffix_v =
  Closure
    (merge_env StringProg_env_34
       (merge_env StringProg_env_32
          (merge_env StringProg_env_31
             (merge_env StringProg_env_29
                (merge_env StringProg_env_28
                   (merge_env StringProg_env_27
                      (merge_env StringProg_env_26
                         (merge_env StringProg_env_25
                            (merge_env StringProg_env_24
                               (merge_env StringProg_env_23
                                  (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))) «v1»
    (Fun «v2»
       (If (App (Test (Compare Leq) IntT) [App Strlen [Var (Short «v1»)]; App Strlen [Var (Short «v2»)]])
          (App Opapp
             [App Opapp
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «isstringthere_aux»); Var (Short «v1»)]; Var (Short «v2»)];
                    Lit (IntLit 0)];
                 App (Arith Sub IntT) [App Strlen [Var (Short «v2»)]; App Strlen [Var (Short «v1»)]]];
              App Strlen [Var (Short «v1»)]]) (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))) -/
def issuffix_v : v :=
  Closure (merge_env StringProg_env_34 (merge_env StringProg_env_32 (merge_env StringProg_env_31 (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App Strlen [ast.Var (Short (mlit "v1"))], ast.App Strlen [ast.Var (Short (mlit "v2"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "isstringthere_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 0)], ast.App (ast.Arith ast.Sub IntT) [ast.App Strlen [ast.Var (Short (mlit "v2"))], ast.App Strlen [ast.Var (Short (mlit "v1"))]]], ast.App Strlen [ast.Var (Short (mlit "v1"))]]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])))
/- HOL4: StringProg_env_35 = write «isSuffix» issuffix_v StringProg_env_34 -/
def StringProg_env_35 : sem_env v :=
  write (mlit "isSuffix") issuffix_v StringProg_env_34
/- HOL4: isprefix_v =
  Closure
    (merge_env StringProg_env_35
       (merge_env StringProg_env_32
          (merge_env StringProg_env_31
             (merge_env StringProg_env_29
                (merge_env StringProg_env_28
                   (merge_env StringProg_env_27
                      (merge_env StringProg_env_26
                         (merge_env StringProg_env_25
                            (merge_env StringProg_env_24
                               (merge_env StringProg_env_23
                                  (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))) «v1»
    (Fun «v2»
       (If (App (Test (Compare Leq) IntT) [App Strlen [Var (Short «v1»)]; App Strlen [Var (Short «v2»)]])
          (App Opapp
             [App Opapp
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «isstringthere_aux»); Var (Short «v1»)]; Var (Short «v2»)];
                    Lit (IntLit 0)]; Lit (IntLit 0)]; App Strlen [Var (Short «v1»)]])
          (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))) -/
def isprefix_v : v :=
  Closure (merge_env StringProg_env_35 (merge_env StringProg_env_32 (merge_env StringProg_env_31 (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App Strlen [ast.Var (Short (mlit "v1"))], ast.App Strlen [ast.Var (Short (mlit "v2"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "isstringthere_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 0)], ast.Lit (ast.IntLit 0)], ast.App Strlen [ast.Var (Short (mlit "v1"))]]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])))
/- HOL4: StringProg_env_36 = write «isPrefix» isprefix_v StringProg_env_35 -/
def StringProg_env_36 : sem_env v :=
  write (mlit "isPrefix") isprefix_v StringProg_env_35
/- HOL4: compare_1_v =
  Closure
    (merge_env StringProg_env_36
       (merge_env StringProg_env_32
          (merge_env StringProg_env_31
             (merge_env StringProg_env_29
                (merge_env StringProg_env_28
                   (merge_env StringProg_env_27
                      (merge_env StringProg_env_26
                         (merge_env StringProg_env_25
                            (merge_env StringProg_env_24
                               (merge_env StringProg_env_23
                                  (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))) «v1»
    (Fun «v2»
       (If (App (Test (Compare Lt) StrT) [Var (Short «v1»); Var (Short «v2»)]) (Con (SOME (Short «Less»)) [])
          (If (App (Test (Compare Leq) StrT) [Var (Short «v1»); Var (Short «v2»)]) (Con (SOME (Short «Equal»)) [])
             (Con (SOME (Short «Greater»)) [])))) -/
def compare_1_v : v :=
  Closure (merge_env StringProg_env_36 (merge_env StringProg_env_32 (merge_env StringProg_env_31 (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) StrT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Less"))) []) (ast.If (ast.App (ast.Test (ast.Compare ast.Leq) StrT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Equal"))) []) (ast.Con (some (Short (mlit "Greater"))) []))))
/- HOL4: StringProg_env_37 = write «compare» compare_1_v StringProg_env_36 -/
def StringProg_env_37 : sem_env v :=
  write (mlit "compare") compare_1_v StringProg_env_36
/- HOL4: collate_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env StringProg_env_37
          (merge_env StringProg_env_32
             (merge_env StringProg_env_31
                (merge_env StringProg_env_29
                   (merge_env StringProg_env_28
                      (merge_env StringProg_env_27
                         (merge_env StringProg_env_26
                            (merge_env StringProg_env_25
                               (merge_env StringProg_env_24
                                  (merge_env StringProg_env_23
                                     (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))))
    [(«collate_aux»,«v1»,
      Fun «v5»
        (Fun «v6»
           (Fun «v3»
              (Fun «v2»
                 (Fun «v4»
                    (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Var (Short «v3»))
                       (If
                          (App Equality
                             [App Opapp
                                [App Opapp [Var (Short «v1»); App Strsub [Var (Short «v5»); Var (Short «v2»)]];
                                 App Strsub [Var (Short «v6»); Var (Short «v2»)]]; Con (SOME (Short «Equal»)) []])
                          (App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «collate_aux»); Var (Short «v1»)]; Var (Short «v5»)];
                                       Var (Short «v6»)]; Var (Short «v3»)];
                                 App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                              App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]])
                          (App Opapp
                             [App Opapp [Var (Short «v1»); App Strsub [Var (Short «v5»); Var (Short «v2»)]];
                              App Strsub [Var (Short «v6»); Var (Short «v2»)]]))))))))] «collate_aux» -/
def collate_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env StringProg_env_37 (merge_env StringProg_env_32 (merge_env StringProg_env_31 (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))))))))))))) [((mlit "collate_aux"),(mlit "v1"), ast.Fun (mlit "v5") (ast.Fun (mlit "v6") (ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v3"))) (ast.If (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Strsub [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))]], ast.App Strsub [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v2"))]], ast.Con (some (Short (mlit "Equal"))) []]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "collate_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v3"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Strsub [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))]], ast.App Strsub [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v2"))]]))))))))] (mlit "collate_aux")
/- HOL4: StringProg_env_38 = write «collate_aux» collate_aux_v empty_env -/
def StringProg_env_38 : sem_env v :=
  write (mlit "collate_aux") collate_aux_v empty_env
/- HOL4: collate_1_v =
  Closure
    (merge_env empty_env
       (merge_env StringProg_env_38
          (merge_env StringProg_env_37
             (merge_env StringProg_env_32
                (merge_env StringProg_env_31
                   (merge_env StringProg_env_29
                      (merge_env StringProg_env_28
                         (merge_env StringProg_env_27
                            (merge_env StringProg_env_26
                               (merge_env StringProg_env_25
                                  (merge_env StringProg_env_24
                                     (merge_env StringProg_env_23
                                        (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))))))))))))))
    «v1»
    (Fun «v2»
       (Fun «v3»
          (If (App (Test (Compare Lt) IntT) [App Strlen [Var (Short «v2»)]; App Strlen [Var (Short «v3»)]])
             (App Opapp
                [App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [App Opapp [Var (Short «collate_aux»); Var (Short «v1»)]; Var (Short «v2»)];
                          Var (Short «v3»)]; Con (SOME (Short «Less»)) []]; Lit (IntLit 0)];
                 App Strlen [Var (Short «v2»)]])
             (If (App (Test (Compare Lt) IntT) [App Strlen [Var (Short «v3»)]; App Strlen [Var (Short «v2»)]])
                (App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp
                            [App Opapp [App Opapp [Var (Short «collate_aux»); Var (Short «v1»)]; Var (Short «v2»)];
                             Var (Short «v3»)]; Con (SOME (Short «Greater»)) []]; Lit (IntLit 0)];
                    App Strlen [Var (Short «v3»)]])
                (App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp
                            [App Opapp [App Opapp [Var (Short «collate_aux»); Var (Short «v1»)]; Var (Short «v2»)];
                             Var (Short «v3»)]; Con (SOME (Short «Equal»)) []]; Lit (IntLit 0)];
                    App Strlen [Var (Short «v3»)]]))))) -/
def collate_1_v : v :=
  Closure (merge_env empty_env (merge_env StringProg_env_38 (merge_env StringProg_env_37 (merge_env StringProg_env_32 (merge_env StringProg_env_31 (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App Strlen [ast.Var (Short (mlit "v2"))], ast.App Strlen [ast.Var (Short (mlit "v3"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "collate_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "Less"))) []], ast.Lit (ast.IntLit 0)], ast.App Strlen [ast.Var (Short (mlit "v2"))]]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App Strlen [ast.Var (Short (mlit "v3"))], ast.App Strlen [ast.Var (Short (mlit "v2"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "collate_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "Greater"))) []], ast.Lit (ast.IntLit 0)], ast.App Strlen [ast.Var (Short (mlit "v3"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "collate_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "Equal"))) []], ast.Lit (ast.IntLit 0)], ast.App Strlen [ast.Var (Short (mlit "v3"))]])))))
/- HOL4: StringProg_env_39 = write «collate» collate_1_v empty_env -/
def StringProg_env_39 : sem_env v :=
  write (mlit "collate") collate_1_v empty_env
/- HOL4: char_escape_seq_v =
  Closure
    (merge_env StringProg_env_39
       (merge_env StringProg_env_38
          (merge_env StringProg_env_37
             (merge_env StringProg_env_32
                (merge_env StringProg_env_31
                   (merge_env StringProg_env_29
                      (merge_env StringProg_env_28
                         (merge_env StringProg_env_27
                            (merge_env StringProg_env_26
                               (merge_env StringProg_env_25
                                  (merge_env StringProg_env_24
                                     (merge_env StringProg_env_23
                                        (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))))))))))))))
    «v1»
    (If (App (Test Equal CharT) [Var (Short «v1»); Lit (Char #"\t")]) (Con (SOME (Short «Some»)) [Lit (StrLit «\\t»)])
       (If (App (Test Equal CharT) [Var (Short «v1»); Lit (Char #"\n")])
          (Con (SOME (Short «Some»)) [Lit (StrLit «\\n»)])
          (If (App (Test Equal CharT) [Var (Short «v1»); Lit (Char #"\\")])
             (Con (SOME (Short «Some»)) [Lit (StrLit «\\\\»)])
             (If (App (Test Equal CharT) [Var (Short «v1»); Lit (Char #"\"")])
                (Con (SOME (Short «Some»)) [Lit (StrLit «\\\"»)]) (Con (SOME (Short «None»)) []))))) -/
def char_escape_seq_v : v :=
  Closure (merge_env StringProg_env_39 (merge_env StringProg_env_38 (merge_env StringProg_env_37 (merge_env StringProg_env_32 (merge_env StringProg_env_31 (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))))) (mlit "v1") (ast.If (ast.App (ast.Test ast.Equal CharT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Char (HOL.CHR 9))]) (ast.Con (some (Short (mlit "Some"))) [ast.Lit (ast.StrLit (mlit "\\t"))]) (ast.If (ast.App (ast.Test ast.Equal CharT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Char (HOL.CHR 10))]) (ast.Con (some (Short (mlit "Some"))) [ast.Lit (ast.StrLit (mlit "\\n"))]) (ast.If (ast.App (ast.Test ast.Equal CharT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Char (HOL.CHR 92))]) (ast.Con (some (Short (mlit "Some"))) [ast.Lit (ast.StrLit (mlit "\\\\"))]) (ast.If (ast.App (ast.Test ast.Equal CharT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Char (HOL.CHR 34))]) (ast.Con (some (Short (mlit "Some"))) [ast.Lit (ast.StrLit (mlit "\\\""))]) (ast.Con (some (Short (mlit "None"))) [])))))
/- HOL4: StringProg_env_40 = write «char_escape_seq» char_escape_seq_v StringProg_env_39 -/
def StringProg_env_40 : sem_env v :=
  write (mlit "char_escape_seq") char_escape_seq_v StringProg_env_39
/- HOL4: char_escaped_v =
  Closure
    (merge_env empty_env
       (merge_env StringProg_env_40
          (merge_env StringProg_env_38
             (merge_env StringProg_env_37
                (merge_env StringProg_env_32
                   (merge_env StringProg_env_31
                      (merge_env StringProg_env_29
                         (merge_env StringProg_env_28
                            (merge_env StringProg_env_27
                               (merge_env StringProg_env_26
                                  (merge_env StringProg_env_25
                                     (merge_env StringProg_env_24
                                        (merge_env StringProg_env_23
                                           (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))))))
    «v2»
    (Mat (App Opapp [Var (Short «char_escape_seq»); Var (Short «v2»)])
       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «Some»)) [Pvar «v1»],App Explode [Var (Short «v1»)])]) -/
def char_escaped_v : v :=
  Closure (merge_env empty_env (merge_env StringProg_env_40 (merge_env StringProg_env_38 (merge_env StringProg_env_37 (merge_env StringProg_env_32 (merge_env StringProg_env_31 (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))))))))))))))) (mlit "v2") (ast.Mat (ast.App Opapp [ast.Var (Short (mlit "char_escape_seq")), ast.Var (Short (mlit "v2"))]) [(ast.Pcon (some (Short (mlit "None"))) [],ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")],ast.App Explode [ast.Var (Short (mlit "v1"))])])
/- HOL4: StringProg_env_41 = write «char_escaped» char_escaped_v empty_env -/
def StringProg_env_41 : sem_env v :=
  write (mlit "char_escaped") char_escaped_v empty_env
/- HOL4: escape_str_v =
  Closure
    (merge_env empty_env
       (merge_env StringProg_env_41
          (merge_env StringProg_env_40
             (merge_env StringProg_env_38
                (merge_env StringProg_env_37
                   (merge_env StringProg_env_32
                      (merge_env StringProg_env_31
                         (merge_env StringProg_env_29
                            (merge_env StringProg_env_28
                               (merge_env StringProg_env_27
                                  (merge_env StringProg_env_26
                                     (merge_env StringProg_env_25
                                        (merge_env StringProg_env_24
                                           (merge_env StringProg_env_23
                                              (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))))))))))))))))
    «v1»
    (App Implode
       [App ListAppend
          [App ListAppend
             [Con (SOME (Short «::»)) [Lit (Char #"\""); Con (SOME (Short «[]»)) []];
              App Opapp
                [Var (Long «List» (Short «concat»));
                 App Opapp
                   [App Opapp [Var (Long «List» (Short «map»)); Var (Short «char_escaped»)];
                    App Explode [Var (Short «v1»)]]]];
           Con (SOME (Short «::»)) [Lit (Char #"\""); Con (SOME (Short «[]»)) []]]]) -/
def escape_str_v : v :=
  Closure (merge_env empty_env (merge_env StringProg_env_41 (merge_env StringProg_env_40 (merge_env StringProg_env_38 (merge_env StringProg_env_37 (merge_env StringProg_env_32 (merge_env StringProg_env_31 (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))))))) (mlit "v1") (ast.App Implode [ast.App ListAppend [ast.App ListAppend [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 34)), ast.Con (some (Short (mlit "[]"))) []], ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "concat"))), ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.Var (Short (mlit "char_escaped"))], ast.App Explode [ast.Var (Short (mlit "v1"))]]]], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 34)), ast.Con (some (Short (mlit "[]"))) []]]])
/- HOL4: StringProg_env_42 = write «escape_str» escape_str_v empty_env -/
def StringProg_env_42 : sem_env v :=
  write (mlit "escape_str") escape_str_v empty_env
/- HOL4: escape_char_v =
  Closure
    (merge_env StringProg_env_42
       (merge_env StringProg_env_41
          (merge_env StringProg_env_40
             (merge_env StringProg_env_38
                (merge_env StringProg_env_37
                   (merge_env StringProg_env_32
                      (merge_env StringProg_env_31
                         (merge_env StringProg_env_29
                            (merge_env StringProg_env_28
                               (merge_env StringProg_env_27
                                  (merge_env StringProg_env_26
                                     (merge_env StringProg_env_25
                                        (merge_env StringProg_env_24
                                           (merge_env StringProg_env_23
                                              (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env))))))))))))))))
    «v1»
    (App Implode
       [App ListAppend
          [App ListAppend
             [Con (SOME (Short «::»))
                [Lit (Char #"#"); Con (SOME (Short «::»)) [Lit (Char #"\""); Con (SOME (Short «[]»)) []]];
              App Opapp [Var (Short «char_escaped»); Var (Short «v1»)]];
           Con (SOME (Short «::»)) [Lit (Char #"\""); Con (SOME (Short «[]»)) []]]]) -/
def escape_char_v : v :=
  Closure (merge_env StringProg_env_42 (merge_env StringProg_env_41 (merge_env StringProg_env_40 (merge_env StringProg_env_38 (merge_env StringProg_env_37 (merge_env StringProg_env_32 (merge_env StringProg_env_31 (merge_env StringProg_env_29 (merge_env StringProg_env_28 (merge_env StringProg_env_27 (merge_env StringProg_env_26 (merge_env StringProg_env_25 (merge_env StringProg_env_24 (merge_env StringProg_env_23 (merge_env StringProg_env_22 (merge_env VectorProg_env_38 init_env)))))))))))))))) (mlit "v1") (ast.App Implode [ast.App ListAppend [ast.App ListAppend [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 35)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 34)), ast.Con (some (Short (mlit "[]"))) []]], ast.App Opapp [ast.Var (Short (mlit "char_escaped")), ast.Var (Short (mlit "v1"))]], ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 34)), ast.Con (some (Short (mlit "[]"))) []]]])
/- HOL4: StringProg_env_43 = write «escape_char» escape_char_v StringProg_env_42 -/
def StringProg_env_43 : sem_env v :=
  write (mlit "escape_char") escape_char_v StringProg_env_42
/- HOL4: StringProg_env_44 = merge_env StringProg_env_43 StringProg_env_40 -/
def StringProg_env_44 : sem_env v :=
  merge_env StringProg_env_43 StringProg_env_40
/- HOL4: StringProg_env_45 = merge_env StringProg_env_44 StringProg_env_37 -/
def StringProg_env_45 : sem_env v :=
  merge_env StringProg_env_44 StringProg_env_37
/- HOL4: StringProg_env_46 = merge_env StringProg_env_45 StringProg_env_31 -/
def StringProg_env_46 : sem_env v :=
  merge_env StringProg_env_45 StringProg_env_31
/- HOL4: StringProg_env_47 = merge_env StringProg_env_46 StringProg_env_28 -/
def StringProg_env_47 : sem_env v :=
  merge_env StringProg_env_46 StringProg_env_28
/- HOL4: StringProg_env_48 = merge_env StringProg_env_47 StringProg_env_26 -/
def StringProg_env_48 : sem_env v :=
  merge_env StringProg_env_47 StringProg_env_26
/- HOL4: StringProg_env_49 = merge_env StringProg_env_48 StringProg_env_24 -/
def StringProg_env_49 : sem_env v :=
  merge_env StringProg_env_48 StringProg_env_24
/- HOL4: StringProg_env_50 = merge_env StringProg_env_49 StringProg_env_22 -/
def StringProg_env_50 : sem_env v :=
  merge_env StringProg_env_49 StringProg_env_22
/- HOL4: StringProg_env_51 = write_mod «String» StringProg_env_50 VectorProg_env_38 -/
def StringProg_env_51 : sem_env v :=
  write_mod (mlit "String") StringProg_env_50 VectorProg_env_38

private structure TemporaryCode where
  temp_translate_code : ast.exp
  temp_tokens_code : ast.exp
  temp_string_substring_code : ast.exp
  temp_string_sub_code : ast.exp
  temp_string_strcat_code : ast.exp
  temp_string_size_code : ast.exp
  temp_string_scanneq_code : ast.exp
  temp_string_scaneq_code : ast.exp
  temp_string_lt_code : ast.exp
  temp_string_le_code : ast.exp
  temp_string_implode_code : ast.exp
  temp_string_gt_code : ast.exp
  temp_string_ge_code : ast.exp
  temp_string_fast_lt_code : ast.exp
  temp_string_fast_le_code : ast.exp
  temp_string_fast_gt_code : ast.exp
  temp_string_fast_ge_code : ast.exp
  temp_string_explode_code : ast.exp
  temp_string_eq_code : ast.exp
  temp_string_concat_code : ast.exp
  temp_strcat_code : ast.exp
  temp_splitl_code : ast.exp
  temp_issuffix_code : ast.exp
  temp_issubstring_code : ast.exp
  temp_isprefix_code : ast.exp
  temp_fields_code : ast.exp
  temp_fast_compare_code : ast.exp
  temp_extract_code : ast.exp
  temp_escape_str_code : ast.exp
  temp_escape_char_code : ast.exp
  temp_concatwith_code : ast.exp
  temp_compare_1_code : ast.exp
  temp_collate_1_code : ast.exp
  temp_chr_to_str_code : ast.exp
  temp_char_escaped_code : ast.exp
  temp_char_escape_seq_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: StringProg$@temp____translate_code____ : exp -/
def temp_translate_code : ast.exp := temporaryCode.temp_translate_code
/- HOL4: StringProg$@temp____tokens_code____ : exp -/
def temp_tokens_code : ast.exp := temporaryCode.temp_tokens_code
/- HOL4: StringProg$@temp____string_substring_code____ : exp -/
def temp_string_substring_code : ast.exp := temporaryCode.temp_string_substring_code
/- HOL4: StringProg$@temp____string_sub_code____ : exp -/
def temp_string_sub_code : ast.exp := temporaryCode.temp_string_sub_code
/- HOL4: StringProg$@temp____string_strcat_code____ : exp -/
def temp_string_strcat_code : ast.exp := temporaryCode.temp_string_strcat_code
/- HOL4: StringProg$@temp____string_size_code____ : exp -/
def temp_string_size_code : ast.exp := temporaryCode.temp_string_size_code
/- HOL4: StringProg$@temp____string_scanneq_code____ : exp -/
def temp_string_scanneq_code : ast.exp := temporaryCode.temp_string_scanneq_code
/- HOL4: StringProg$@temp____string_scaneq_code____ : exp -/
def temp_string_scaneq_code : ast.exp := temporaryCode.temp_string_scaneq_code
/- HOL4: StringProg$@temp____string_lt_code____ : exp -/
def temp_string_lt_code : ast.exp := temporaryCode.temp_string_lt_code
/- HOL4: StringProg$@temp____string_le_code____ : exp -/
def temp_string_le_code : ast.exp := temporaryCode.temp_string_le_code
/- HOL4: StringProg$@temp____string_implode_code____ : exp -/
def temp_string_implode_code : ast.exp := temporaryCode.temp_string_implode_code
/- HOL4: StringProg$@temp____string_gt_code____ : exp -/
def temp_string_gt_code : ast.exp := temporaryCode.temp_string_gt_code
/- HOL4: StringProg$@temp____string_ge_code____ : exp -/
def temp_string_ge_code : ast.exp := temporaryCode.temp_string_ge_code
/- HOL4: StringProg$@temp____string_fast_lt_code____ : exp -/
def temp_string_fast_lt_code : ast.exp := temporaryCode.temp_string_fast_lt_code
/- HOL4: StringProg$@temp____string_fast_le_code____ : exp -/
def temp_string_fast_le_code : ast.exp := temporaryCode.temp_string_fast_le_code
/- HOL4: StringProg$@temp____string_fast_gt_code____ : exp -/
def temp_string_fast_gt_code : ast.exp := temporaryCode.temp_string_fast_gt_code
/- HOL4: StringProg$@temp____string_fast_ge_code____ : exp -/
def temp_string_fast_ge_code : ast.exp := temporaryCode.temp_string_fast_ge_code
/- HOL4: StringProg$@temp____string_explode_code____ : exp -/
def temp_string_explode_code : ast.exp := temporaryCode.temp_string_explode_code
/- HOL4: StringProg$@temp____string_eq_code____ : exp -/
def temp_string_eq_code : ast.exp := temporaryCode.temp_string_eq_code
/- HOL4: StringProg$@temp____string_concat_code____ : exp -/
def temp_string_concat_code : ast.exp := temporaryCode.temp_string_concat_code
/- HOL4: StringProg$@temp____strcat_code____ : exp -/
def temp_strcat_code : ast.exp := temporaryCode.temp_strcat_code
/- HOL4: StringProg$@temp____splitl_code____ : exp -/
def temp_splitl_code : ast.exp := temporaryCode.temp_splitl_code
/- HOL4: StringProg$@temp____issuffix_code____ : exp -/
def temp_issuffix_code : ast.exp := temporaryCode.temp_issuffix_code
/- HOL4: StringProg$@temp____issubstring_code____ : exp -/
def temp_issubstring_code : ast.exp := temporaryCode.temp_issubstring_code
/- HOL4: StringProg$@temp____isprefix_code____ : exp -/
def temp_isprefix_code : ast.exp := temporaryCode.temp_isprefix_code
/- HOL4: StringProg$@temp____fields_code____ : exp -/
def temp_fields_code : ast.exp := temporaryCode.temp_fields_code
/- HOL4: StringProg$@temp____fast_compare_code____ : exp -/
def temp_fast_compare_code : ast.exp := temporaryCode.temp_fast_compare_code
/- HOL4: StringProg$@temp____extract_code____ : exp -/
def temp_extract_code : ast.exp := temporaryCode.temp_extract_code
/- HOL4: StringProg$@temp____escape_str_code____ : exp -/
def temp_escape_str_code : ast.exp := temporaryCode.temp_escape_str_code
/- HOL4: StringProg$@temp____escape_char_code____ : exp -/
def temp_escape_char_code : ast.exp := temporaryCode.temp_escape_char_code
/- HOL4: StringProg$@temp____concatwith_code____ : exp -/
def temp_concatwith_code : ast.exp := temporaryCode.temp_concatwith_code
/- HOL4: StringProg$@temp____compare_1_code____ : exp -/
def temp_compare_1_code : ast.exp := temporaryCode.temp_compare_1_code
/- HOL4: StringProg$@temp____collate_1_code____ : exp -/
def temp_collate_1_code : ast.exp := temporaryCode.temp_collate_1_code
/- HOL4: StringProg$@temp____chr_to_str_code____ : exp -/
def temp_chr_to_str_code : ast.exp := temporaryCode.temp_chr_to_str_code
/- HOL4: StringProg$@temp____char_escaped_code____ : exp -/
def temp_char_escaped_code : ast.exp := temporaryCode.temp_char_escaped_code
/- HOL4: StringProg$@temp____char_escape_seq_code____ : exp -/
def temp_char_escape_seq_code : ast.exp := temporaryCode.temp_char_escape_seq_code


/- HOL4: !f s n len. n + len = strlen s ==> translate_aux_side f s n len -/
theorem translate_aux_side_thm : ∀ (f : char → α) s n len,
    n + len = strlen s → translate_aux_side f s n len := by
  intro f s n len h
  exact Or.inr (by omega)

/- HOL4: !f s i j k. i ≤ j ∧ j ≤ k ∧ k ≤ strlen s ⇒ tokens_alt_aux_side f s i j k -/
theorem tokens_alt_aux_side_thm : ∀ f s i j k,
    i ≤ j ∧ j ≤ k ∧ k ≤ strlen s → tokens_alt_aux_side f s i j k := by
  intro f s i j k h
  induction d : k - j using Nat.strongRecOn generalizing i j with
  | ind d ih =>
    rw [tokens_alt_aux_side]
    split
    · refine ⟨by omega, ?_⟩
      split
      · exact ⟨by omega, ih (k - (j+1)) (by omega) _ _ (by omega) rfl⟩
      · exact ih (k - (j+1)) (by omega) _ _ (by omega) rfl
    · omega

/- HOL4: !f s i j k. i ≤ j ∧ j ≤ k ∧ k ≤ strlen s ⇒ fields_alt_aux_side f s i j k -/
theorem fields_alt_aux_side_thm : ∀ f s i j k,
    i ≤ j ∧ j ≤ k ∧ k ≤ strlen s → fields_alt_aux_side f s i j k := by
  intro f s i j k h
  induction d : k - j using Nat.strongRecOn generalizing i j with
  | ind d ih =>
    rw [fields_alt_aux_side]
    split
    · refine ⟨by omega, ?_⟩
      split
      · exact ⟨by omega, ih (k - (j+1)) (by omega) _ _ (by omega) rfl⟩
      · exact ih (k - (j+1)) (by omega) _ _ (by omega) rfl
    · omega

/- HOL4: !s1 s2 s1i s2i len.
     s1i + len ≤ strlen s1 ∧ s2i + len <= strlen s2 ==>
     isstringthere_aux_side s1 s2 s1i s2i len -/
theorem isStringThere_aux_side_thm : ∀ s1 s2 s1i s2i len,
    s1i + len ≤ strlen s1 ∧ s2i + len ≤ strlen s2 →
    isstringthere_aux_side s1 s2 s1i s2i len := by
  intro s t i j len h
  induction len generalizing i j with
  | zero => trivial
  | succ k ih => exact ⟨by omega, by omega, fun _ => ih _ _ (by omega)⟩

/- HOL4: !s1 s2 lens1 n len.
    (lens1 = strlen s1) ∧ n + len + lens1 ≤ strlen s2 + 1 ==>
    issubstring_aux_side s1 s2 lens1 n len -/
theorem isSubstring_aux_side_thm : ∀ s1 s2 lens1 n len,
    lens1 = strlen s1 ∧ n + len + lens1 ≤ strlen s2 + 1 →
    issubstring_aux_side s1 s2 lens1 n len := by
  intro s t m i len h
  induction len generalizing i with
  | zero => trivial
  | succ k ih =>
    exact ⟨isStringThere_aux_side_thm _ _ _ _ _ (by omega), fun _ => ih _ (by omega)⟩

/- HOL4: !f s1 s2 ord n len. (n + len =
    if strlen s1 < strlen s2
      then strlen s1
    else strlen s2) ==> collate_aux_side f s1 s2 ord n len -/
theorem collate_aux_side_thm : ∀ f s1 s2 ord n len,
    n + len = (if strlen s1 < strlen s2 then strlen s1 else strlen s2) →
    collate_aux_side f s1 s2 ord n len := by
  intro f s t o i len h
  split at h <;> induction len generalizing i with
  | zero => trivial
  | succ k ih => exact ⟨by omega, by omega, fun _ => ih _ (by omega)⟩

end StringProg
