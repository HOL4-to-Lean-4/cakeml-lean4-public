import CakeML.Basis.RatProg
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
namespace CharProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open RatProg std_prelude
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: some_chars_vector = Vector (GENLIST (λn. SOME (CHR n)) 256) -/
def some_chars_vector := regexp_compiler.Vector (GENLIST (fun i => some (CHR i)) 256)
/- HOL4: ∀c. some_char c = sub some_chars_vector (ORD c) -/
def some_char (c : char) := regexp_compiler.sub some_chars_vector (ORD c)
/- HOL4: ∀v1. some_char_side v1 ⇔ ORD v1 < length some_chars_vector -/
def some_char_side (c : char) := ORD c < regexp_compiler.length some_chars_vector
/- HOL4: ∀v1. char_chr_side v1 ⇔ v1 < 256 -/
def char_chr_side (n : Nat) := n < 256
/- HOL4: Char_eq = $= -/
def Char_eq := @Eq char
/- HOL4: Char_chr = CHR -/
def Char_chr := CHR
/- HOL4: Char_ord = ORD -/
def Char_ord := ORD
/- HOL4: Char_fromByte = word8_to_char -/
def Char_fromByte := word8_to_char
/- HOL4: Char_ge = char_ge -/
def Char_ge := char_ge
/- HOL4: Char_gt = char_gt -/
def Char_gt := char_gt
/- HOL4: Char_le = char_le -/
def Char_le := char_le
/- HOL4: Char_lt = char_lt -/
def Char_lt := char_lt
/- HOL4: VECTOR_TYPE (OPTION_TYPE CHAR) some_chars_vector some_chars_vector_v -/
def some_chars_vector_v := VECTOR_v (OPTION_v CHAR_v) some_chars_vector
/- HOL4: ∀po. some_chars_vector_refs po = [] -/
def some_chars_vector_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure some_chars_vectorOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: some_chars_vector_po -/
def some_chars_vector_po := (Classical.choice (inferInstance : Nonempty some_chars_vectorOracle)).fn
/- HOL4: char_ord_v =
  Closure (merge_env empty_env (merge_env RatProg_env_23 init_env)) «v1» (App (FromTo CharT IntT) [Var (Short «v1»)]) -/
def char_ord_v : v :=
  Closure (merge_env empty_env (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.App (ast.FromTo CharT IntT) [ast.Var (Short (mlit "v1"))])
/- HOL4: CharProg_env = write «ord» char_ord_v empty_env -/
def CharProg_env : sem_env v :=
  write (mlit "ord") char_ord_v empty_env
/- HOL4: char_chr_v =
  Closure (merge_env CharProg_env (merge_env RatProg_env_23 init_env)) «v1» (App (FromTo IntT CharT) [Var (Short «v1»)]) -/
def char_chr_v : v :=
  Closure (merge_env CharProg_env (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.App (ast.FromTo IntT CharT) [ast.Var (Short (mlit "v1"))])
/- HOL4: CharProg_env_0 = write «chr» char_chr_v CharProg_env -/
def CharProg_env_0 : sem_env v :=
  write (mlit "chr") char_chr_v CharProg_env
/- HOL4: char_eq_v =
  Closure (merge_env CharProg_env_0 (merge_env RatProg_env_23 init_env)) «v1»
    (Fun «v2» (App (Test Equal CharT) [Var (Short «v1»); Var (Short «v2»)])) -/
def char_eq_v : v :=
  Closure (merge_env CharProg_env_0 (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test ast.Equal CharT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: CharProg_env_1 = write «=» char_eq_v CharProg_env_0 -/
def CharProg_env_1 : sem_env v :=
  write (mlit "=") char_eq_v CharProg_env_0
/- HOL4: char_lt_v =
  Closure (merge_env CharProg_env_1 (merge_env RatProg_env_23 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Lt) CharT) [Var (Short «v1»); Var (Short «v2»)])) -/
def char_lt_v : v :=
  Closure (merge_env CharProg_env_1 (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Lt) CharT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: CharProg_env_2 = write «<» char_lt_v CharProg_env_1 -/
def CharProg_env_2 : sem_env v :=
  write (mlit "<") char_lt_v CharProg_env_1
/- HOL4: char_gt_v =
  Closure (merge_env CharProg_env_2 (merge_env RatProg_env_23 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Lt) CharT) [Var (Short «v2»); Var (Short «v1»)])) -/
def char_gt_v : v :=
  Closure (merge_env CharProg_env_2 (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Lt) CharT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))
/- HOL4: CharProg_env_3 = write «>» char_gt_v CharProg_env_2 -/
def CharProg_env_3 : sem_env v :=
  write (mlit ">") char_gt_v CharProg_env_2
/- HOL4: char_le_v =
  Closure (merge_env CharProg_env_3 (merge_env RatProg_env_23 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Leq) CharT) [Var (Short «v1»); Var (Short «v2»)])) -/
def char_le_v : v :=
  Closure (merge_env CharProg_env_3 (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Leq) CharT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: CharProg_env_4 = write «<=» char_le_v CharProg_env_3 -/
def CharProg_env_4 : sem_env v :=
  write (mlit "<=") char_le_v CharProg_env_3
/- HOL4: char_ge_v =
  Closure (merge_env CharProg_env_4 (merge_env RatProg_env_23 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Leq) CharT) [Var (Short «v2»); Var (Short «v1»)])) -/
def char_ge_v : v :=
  Closure (merge_env CharProg_env_4 (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Leq) CharT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))
/- HOL4: CharProg_env_5 = write «>=» char_ge_v CharProg_env_4 -/
def CharProg_env_5 : sem_env v :=
  write (mlit ">=") char_ge_v CharProg_env_4
/- HOL4: isspace_v =
  Closure (merge_env CharProg_env_5 (merge_env RatProg_env_23 init_env)) «v1»
    (Log Orelse (App (Test Equal IntT) [App (FromTo CharT IntT) [Var (Short «v1»)]; Lit (IntLit 32)])
       (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit 9); App (FromTo CharT IntT) [Var (Short «v1»)]])
          (App (Test (Compare Leq) IntT) [App (FromTo CharT IntT) [Var (Short «v1»)]; Lit (IntLit 13)]))) -/
def isspace_v : v :=
  Closure (merge_env CharProg_env_5 (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.Log Orelse (ast.App (ast.Test ast.Equal IntT) [ast.App (ast.FromTo CharT IntT) [ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 32)]) (ast.Log Andalso (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 9), ast.App (ast.FromTo CharT IntT) [ast.Var (Short (mlit "v1"))]]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App (ast.FromTo CharT IntT) [ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 13)])))
/- HOL4: CharProg_env_6 = write «isSpace» isspace_v CharProg_env_5 -/
def CharProg_env_6 : sem_env v :=
  write (mlit "isSpace") isspace_v CharProg_env_5
/- HOL4: islower_v =
  Closure (merge_env CharProg_env_6 (merge_env RatProg_env_23 init_env)) «v1»
    (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit 97); App (FromTo CharT IntT) [Var (Short «v1»)]])
       (App (Test (Compare Leq) IntT) [App (FromTo CharT IntT) [Var (Short «v1»)]; Lit (IntLit 122)])) -/
def islower_v : v :=
  Closure (merge_env CharProg_env_6 (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.Log Andalso (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 97), ast.App (ast.FromTo CharT IntT) [ast.Var (Short (mlit "v1"))]]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App (ast.FromTo CharT IntT) [ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 122)]))
/- HOL4: CharProg_env_7 = write «isLower» islower_v CharProg_env_6 -/
def CharProg_env_7 : sem_env v :=
  write (mlit "isLower") islower_v CharProg_env_6
/- HOL4: isupper_v =
  Closure (merge_env CharProg_env_7 (merge_env RatProg_env_23 init_env)) «v1»
    (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit 65); App (FromTo CharT IntT) [Var (Short «v1»)]])
       (App (Test (Compare Leq) IntT) [App (FromTo CharT IntT) [Var (Short «v1»)]; Lit (IntLit 90)])) -/
def isupper_v : v :=
  Closure (merge_env CharProg_env_7 (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.Log Andalso (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 65), ast.App (ast.FromTo CharT IntT) [ast.Var (Short (mlit "v1"))]]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App (ast.FromTo CharT IntT) [ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 90)]))
/- HOL4: CharProg_env_8 = write «isUpper» isupper_v CharProg_env_7 -/
def CharProg_env_8 : sem_env v :=
  write (mlit "isUpper") isupper_v CharProg_env_7
/- HOL4: isdigit_v =
  Closure (merge_env CharProg_env_8 (merge_env RatProg_env_23 init_env)) «v1»
    (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit 48); App (FromTo CharT IntT) [Var (Short «v1»)]])
       (App (Test (Compare Leq) IntT) [App (FromTo CharT IntT) [Var (Short «v1»)]; Lit (IntLit 57)])) -/
def isdigit_v : v :=
  Closure (merge_env CharProg_env_8 (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.Log Andalso (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 48), ast.App (ast.FromTo CharT IntT) [ast.Var (Short (mlit "v1"))]]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App (ast.FromTo CharT IntT) [ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 57)]))
/- HOL4: CharProg_env_9 = write «isDigit» isdigit_v CharProg_env_8 -/
def CharProg_env_9 : sem_env v :=
  write (mlit "isDigit") isdigit_v CharProg_env_8
/- HOL4: isalpha_v =
  Closure (merge_env CharProg_env_9 (merge_env RatProg_env_23 init_env)) «v1»
    (Log Orelse (App Opapp [Var (Short «isLower»); Var (Short «v1»)])
       (App Opapp [Var (Short «isUpper»); Var (Short «v1»)])) -/
def isalpha_v : v :=
  Closure (merge_env CharProg_env_9 (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.Log Orelse (ast.App Opapp [ast.Var (Short (mlit "isLower")), ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.Var (Short (mlit "isUpper")), ast.Var (Short (mlit "v1"))]))
/- HOL4: CharProg_env_10 = write «isAlpha» isalpha_v CharProg_env_9 -/
def CharProg_env_10 : sem_env v :=
  write (mlit "isAlpha") isalpha_v CharProg_env_9
/- HOL4: isalphanum_v =
  Closure (merge_env CharProg_env_10 (merge_env RatProg_env_23 init_env)) «v1»
    (Log Orelse (App Opapp [Var (Short «isAlpha»); Var (Short «v1»)])
       (App Opapp [Var (Short «isDigit»); Var (Short «v1»)])) -/
def isalphanum_v : v :=
  Closure (merge_env CharProg_env_10 (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.Log Orelse (ast.App Opapp [ast.Var (Short (mlit "isAlpha")), ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.Var (Short (mlit "isDigit")), ast.Var (Short (mlit "v1"))]))
/- HOL4: CharProg_env_11 = write «isAlphaNum» isalphanum_v CharProg_env_10 -/
def CharProg_env_11 : sem_env v :=
  write (mlit "isAlphaNum") isalphanum_v CharProg_env_10
/- HOL4: char_frombyte_v =
  Closure (merge_env CharProg_env_11 (merge_env RatProg_env_23 init_env)) «v1»
    (App (FromTo (WordT W8) CharT) [Var (Short «v1»)]) -/
def char_frombyte_v : v :=
  Closure (merge_env CharProg_env_11 (merge_env RatProg_env_23 init_env)) (mlit "v1") (ast.App (ast.FromTo (WordT W8) CharT) [ast.Var (Short (mlit "v1"))])
/- HOL4: CharProg_env_12 = write «fromByte» char_frombyte_v CharProg_env_11 -/
def CharProg_env_12 : sem_env v :=
  write (mlit "fromByte") char_frombyte_v CharProg_env_11
/- HOL4: CharProg_env_13 = write «some_chars_vector» some_chars_vector_v empty_env -/
def CharProg_env_13 : sem_env v :=
  write (mlit "some_chars_vector") some_chars_vector_v empty_env
/- HOL4: some_char_v =
  Closure
    (merge_env empty_env (merge_env CharProg_env_13 (merge_env CharProg_env_12 (merge_env RatProg_env_23 init_env))))
    «v1» (App Vsub [Var (Short «some_chars_vector»); App (FromTo CharT IntT) [Var (Short «v1»)]]) -/
def some_char_v : v :=
  Closure (merge_env empty_env (merge_env CharProg_env_13 (merge_env CharProg_env_12 (merge_env RatProg_env_23 init_env)))) (mlit "v1") (ast.App Vsub [ast.Var (Short (mlit "some_chars_vector")), ast.App (ast.FromTo CharT IntT) [ast.Var (Short (mlit "v1"))]])
/- HOL4: CharProg_env_14 = write «some» some_char_v empty_env -/
def CharProg_env_14 : sem_env v :=
  write (mlit "some") some_char_v empty_env
/- HOL4: CharProg_env_15 = merge_env CharProg_env_14 CharProg_env_12 -/
def CharProg_env_15 : sem_env v :=
  merge_env CharProg_env_14 CharProg_env_12
/- HOL4: contains_v =
  Closure (merge_env CharProg_env_15 (merge_env RatProg_env_23 init_env)) «v2»
    (Fun «v1»
       (App (Test (Compare Lt) IntT)
          [App StrScanEq [Lit (IntLit 0); App Strlen [Var (Short «v2»)]; Var (Short «v1»); Var (Short «v2»)];
           App Strlen [Var (Short «v2»)]])) -/
def contains_v : v :=
  Closure (merge_env CharProg_env_15 (merge_env RatProg_env_23 init_env)) (mlit "v2") (ast.Fun (mlit "v1") (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App StrScanEq [ast.Lit (ast.IntLit 0), ast.App Strlen [ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))], ast.App Strlen [ast.Var (Short (mlit "v2"))]]))
/- HOL4: CharProg_env_16 = write «contains» contains_v CharProg_env_15 -/
def CharProg_env_16 : sem_env v :=
  write (mlit "contains") contains_v CharProg_env_15
/- HOL4: CharProg_env_17 = write_mod «Char» CharProg_env_16 RatProg_env_23 -/
def CharProg_env_17 : sem_env v :=
  write_mod (mlit "Char") CharProg_env_16 RatProg_env_23
/- HOL4: ∀ffi po.
    CharProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 9; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := some_chars_vector_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def CharProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 9, next_exn_stamp := 5, ptr_eq_oracle := some_chars_vector_po x.2}

private structure TemporaryCode where
  temp_some_chars_vector_code : ast.exp
  temp_some_char_code : ast.exp
  temp_isupper_code : ast.exp
  temp_isspace_code : ast.exp
  temp_islower_code : ast.exp
  temp_isdigit_code : ast.exp
  temp_isalphanum_code : ast.exp
  temp_isalpha_code : ast.exp
  temp_contains_code : ast.exp
  temp_char_ord_code : ast.exp
  temp_char_lt_code : ast.exp
  temp_char_le_code : ast.exp
  temp_char_gt_code : ast.exp
  temp_char_ge_code : ast.exp
  temp_char_frombyte_code : ast.exp
  temp_char_eq_code : ast.exp
  temp_char_chr_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: CharProg$@temp____some_chars_vector_code____ : exp -/
def temp_some_chars_vector_code : ast.exp := temporaryCode.temp_some_chars_vector_code
/- HOL4: CharProg$@temp____some_char_code____ : exp -/
def temp_some_char_code : ast.exp := temporaryCode.temp_some_char_code
/- HOL4: CharProg$@temp____isupper_code____ : exp -/
def temp_isupper_code : ast.exp := temporaryCode.temp_isupper_code
/- HOL4: CharProg$@temp____isspace_code____ : exp -/
def temp_isspace_code : ast.exp := temporaryCode.temp_isspace_code
/- HOL4: CharProg$@temp____islower_code____ : exp -/
def temp_islower_code : ast.exp := temporaryCode.temp_islower_code
/- HOL4: CharProg$@temp____isdigit_code____ : exp -/
def temp_isdigit_code : ast.exp := temporaryCode.temp_isdigit_code
/- HOL4: CharProg$@temp____isalphanum_code____ : exp -/
def temp_isalphanum_code : ast.exp := temporaryCode.temp_isalphanum_code
/- HOL4: CharProg$@temp____isalpha_code____ : exp -/
def temp_isalpha_code : ast.exp := temporaryCode.temp_isalpha_code
/- HOL4: CharProg$@temp____contains_code____ : exp -/
def temp_contains_code : ast.exp := temporaryCode.temp_contains_code
/- HOL4: CharProg$@temp____char_ord_code____ : exp -/
def temp_char_ord_code : ast.exp := temporaryCode.temp_char_ord_code
/- HOL4: CharProg$@temp____char_lt_code____ : exp -/
def temp_char_lt_code : ast.exp := temporaryCode.temp_char_lt_code
/- HOL4: CharProg$@temp____char_le_code____ : exp -/
def temp_char_le_code : ast.exp := temporaryCode.temp_char_le_code
/- HOL4: CharProg$@temp____char_gt_code____ : exp -/
def temp_char_gt_code : ast.exp := temporaryCode.temp_char_gt_code
/- HOL4: CharProg$@temp____char_ge_code____ : exp -/
def temp_char_ge_code : ast.exp := temporaryCode.temp_char_ge_code
/- HOL4: CharProg$@temp____char_frombyte_code____ : exp -/
def temp_char_frombyte_code : ast.exp := temporaryCode.temp_char_frombyte_code
/- HOL4: CharProg$@temp____char_eq_code____ : exp -/
def temp_char_eq_code : ast.exp := temporaryCode.temp_char_eq_code
/- HOL4: CharProg$@temp____char_chr_code____ : exp -/
def temp_char_chr_code : ast.exp := temporaryCode.temp_char_chr_code


/- HOL4: some_char c = SOME c -/
theorem some_char_thm (c : char) : some_char c = some c := by
  have get (l : List (Option char)) (i : Nat) (h : i < l.length) : EL i l = l[i] := by
    induction i generalizing l with
    | zero => cases l with
      | nil => simp at h
      | cons => rfl
    | succ i ih =>
      cases l with
      | nil => simp at h
      | cons a l => exact ih l (by simpa using h)
  have hc : ORD c < 256 := c.val.isLt
  unfold some_char some_chars_vector
  rw [regexp_compiler.sub, Aux.PartB_GENLIST_eq, get _ _ (by simpa using hc)]
  simp only [List.getElem_map, List.getElem_range, CHR, dif_pos hc]
  rfl

/- HOL4: some_char_side v = T -/
theorem some_char_side_thm (v : char) : some_char_side v ↔ True := by
  unfold some_char_side some_chars_vector
  rw [regexp_compiler.length, Aux.PartB_GENLIST_eq, List.length_map, List.length_range]
  exact iff_true_intro v.val.isLt

/- HOL4: contains s c = (scan_eq 0 (strlen s) c s < strlen s) -/
theorem contains_scanEq (s : mlstring) (c : char) :
    contains s c ↔ scan_eq 0 (strlen s) c s < strlen s := by
  rw [contains_thm, scan_eq, ← LENGTH_explode]
  generalize explode s = l
  simp only [LENGTH, TAKE, DROP, List.take_length, List.drop_zero, Nat.zero_add]
  suffices ∀ xs : List char, c ∈ xs ↔ (SPLITP (fun x => x = c) xs).1.length < xs.length by
    cases l with
    | nil => simp [MEM]
    | cons a l => rw [if_neg (by simp)]; exact this _
  intro xs
  induction xs with
  | nil => simp [SPLITP]
  | cons x xs ih =>
    by_cases e : x = c
    · subst x
      simp [SPLITP]
    · simp [SPLITP, e, Ne.symm e, ih]

end CharProg
