import CakeML.Basis.Word64Prog
import CakeML.Translator.MlTranslator

noncomputable section
open Classical
namespace Word8Prog
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Word64Prog 
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: Overload WORD8 = ``WORD:word8 -> v -> bool`` -/
abbrev WORD8 : word8 → v → Prop := ml_translator.WORD

/- HOL4: Word8_andb = $&& -/
def Word8_andb : word8 → word8 → word8 := word_and
/- HOL4: Word8_orb = $|| -/
def Word8_orb : word8 → word8 → word8 := word_or
/- HOL4: Word8_xorb = $?? -/
def Word8_xorb : word8 → word8 → word8 := word_xor
/- HOL4: Word8_asr = $>>~ -/
def Word8_asr : word8 → word8 → word8 := word_asr_bv
/- HOL4: Word8_lsl = $<<~ -/
def Word8_lsl : word8 → word8 → word8 := word_lsl_bv
/- HOL4: Word8_lsr = $>>>~ -/
def Word8_lsr : word8 → word8 → word8 := word_lsr_bv
/- HOL4: Word8_ror = $#>>~ -/
def Word8_ror : word8 → word8 → word8 := word_ror_bv
/- HOL4: Word8_eq = $= -/
def Word8_eq : word8 → word8 → Prop := Eq
/- HOL4: Word8_lt = $<+ -/
def Word8_lt : word8 → word8 → Prop := word_lo
/- HOL4: Word8_gt = $>+ -/
def Word8_gt : word8 → word8 → Prop := word_hi
/- HOL4: Word8_le = $<=+ -/
def Word8_le : word8 → word8 → Prop := word_ls
/- HOL4: Word8_ge = $>=+ -/
def Word8_ge : word8 → word8 → Prop := word_hs
/- HOL4: Word8_plus = $+ -/
def Word8_plus : word8 → word8 → word8 := fun a b => a + b
/- HOL4: Word8_minus = $- -/
def Word8_minus : word8 → word8 → word8 := fun a b => a - b
/- HOL4: Word8_fromInt = n2w -/
def Word8_fromInt : Nat → word8 := n2w
/- HOL4: Word8_toInt = w2n -/
def Word8_toInt : word8 → Nat := w2n
/- HOL4: Word8_toIntSigned = w2i -/
def Word8_toIntSigned : word8 → Int := w2i
/- HOL4: Word8_fromChar = char_to_word8 -/
def Word8_fromChar := char_to_word8
/- HOL4: word8_fromint_v =
  Closure (merge_env empty_env (merge_env Word64Prog_env_18 init_env)) «v1»
    (App (FromTo IntT (WordT W8)) [Var (Short «v1»)]) -/
def word8_fromint_v : v :=
  Closure (merge_env empty_env (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.App (ast.FromTo IntT (WordT W8)) [ast.Var (Short (mlit "v1"))])
/- HOL4: Word8Prog_env = write «fromInt» word8_fromint_v empty_env -/
def Word8Prog_env : sem_env v :=
  write (mlit "fromInt") word8_fromint_v empty_env
/- HOL4: word8_fromchar_v =
  Closure (merge_env Word8Prog_env (merge_env Word64Prog_env_18 init_env)) «v1»
    (App (FromTo CharT (WordT W8)) [Var (Short «v1»)]) -/
def word8_fromchar_v : v :=
  Closure (merge_env Word8Prog_env (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.App (ast.FromTo CharT (WordT W8)) [ast.Var (Short (mlit "v1"))])
/- HOL4: Word8Prog_env_0 = write «fromChar» word8_fromchar_v Word8Prog_env -/
def Word8Prog_env_0 : sem_env v :=
  write (mlit "fromChar") word8_fromchar_v Word8Prog_env
/- HOL4: word8_toint_v =
  Closure (merge_env Word8Prog_env_0 (merge_env Word64Prog_env_18 init_env)) «v1»
    (App (FromTo (WordT W8) IntT) [Var (Short «v1»)]) -/
def word8_toint_v : v :=
  Closure (merge_env Word8Prog_env_0 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.App (ast.FromTo (WordT W8) IntT) [ast.Var (Short (mlit "v1"))])
/- HOL4: Word8Prog_env_1 = write «toInt» word8_toint_v Word8Prog_env_0 -/
def Word8Prog_env_1 : sem_env v :=
  write (mlit "toInt") word8_toint_v Word8Prog_env_0
/- HOL4: word8_tointsigned_v =
  Closure (merge_env Word8Prog_env_1 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Let (SOME «x») (App (FromTo (WordT W8) IntT) [Var (Short «v1»)])
       (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit 128)]) (Var (Short «x»))
          (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit 256)]))) -/
def word8_tointsigned_v : v :=
  Closure (merge_env Word8Prog_env_1 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Let (some (mlit "x")) (ast.App (ast.FromTo (WordT W8) IntT) [ast.Var (Short (mlit "v1"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "x")), ast.Lit (ast.IntLit 128)]) (ast.Var (Short (mlit "x"))) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "x")), ast.Lit (ast.IntLit 256)])))
/- HOL4: Word8Prog_env_2 = write «toIntSigned» word8_tointsigned_v Word8Prog_env_1 -/
def Word8Prog_env_2 : sem_env v :=
  write (mlit "toIntSigned") word8_tointsigned_v Word8Prog_env_1
/- HOL4: word8_andb_v =
  Closure (merge_env Word8Prog_env_2 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Arith And (WordT W8)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word8_andb_v : v :=
  Closure (merge_env Word8Prog_env_2 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.And (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word8Prog_env_3 = write «andb» word8_andb_v Word8Prog_env_2 -/
def Word8Prog_env_3 : sem_env v :=
  write (mlit "andb") word8_andb_v Word8Prog_env_2
/- HOL4: word8_orb_v =
  Closure (merge_env Word8Prog_env_3 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Arith Or (WordT W8)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word8_orb_v : v :=
  Closure (merge_env Word8Prog_env_3 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Or (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word8Prog_env_4 = write «orb» word8_orb_v Word8Prog_env_3 -/
def Word8Prog_env_4 : sem_env v :=
  write (mlit "orb") word8_orb_v Word8Prog_env_3
/- HOL4: word8_xorb_v =
  Closure (merge_env Word8Prog_env_4 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Arith Xor (WordT W8)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word8_xorb_v : v :=
  Closure (merge_env Word8Prog_env_4 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Xor (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word8Prog_env_5 = write «xorb» word8_xorb_v Word8Prog_env_4 -/
def Word8Prog_env_5 : sem_env v :=
  write (mlit "xorb") word8_xorb_v Word8Prog_env_4
/- HOL4: word_1comp_v =
  Closure (merge_env Word8Prog_env_5 (merge_env Word64Prog_env_18 init_env)) «v1»
    (App (Arith Xor (WordT W8)) [Var (Short «v1»); Lit (Word8 255w)]) -/
def word_1comp_v : v :=
  Closure (merge_env Word8Prog_env_5 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.App (ast.Arith ast.Xor (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word8 (n2w 255))])
/- HOL4: Word8Prog_env_6 = write «notb» word_1comp_v Word8Prog_env_5 -/
def Word8Prog_env_6 : sem_env v :=
  write (mlit "notb") word_1comp_v Word8Prog_env_5
/- HOL4: word8_plus_v =
  Closure (merge_env Word8Prog_env_6 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Arith Add (WordT W8)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word8_plus_v : v :=
  Closure (merge_env Word8Prog_env_6 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Add (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word8Prog_env_7 = write «+» word8_plus_v Word8Prog_env_6 -/
def Word8Prog_env_7 : sem_env v :=
  write (mlit "+") word8_plus_v Word8Prog_env_6
/- HOL4: word8_minus_v =
  Closure (merge_env Word8Prog_env_7 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Arith Sub (WordT W8)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word8_minus_v : v :=
  Closure (merge_env Word8Prog_env_7 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Sub (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word8Prog_env_8 = write «-» word8_minus_v Word8Prog_env_7 -/
def Word8Prog_env_8 : sem_env v :=
  write (mlit "-") word8_minus_v Word8Prog_env_7
/- HOL4: word8_eq_v =
  Closure (merge_env Word8Prog_env_8 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Test Equal (WordT W8)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word8_eq_v : v :=
  Closure (merge_env Word8Prog_env_8 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test ast.Equal (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word8Prog_env_9 = write «=» word8_eq_v Word8Prog_env_8 -/
def Word8Prog_env_9 : sem_env v :=
  write (mlit "=") word8_eq_v Word8Prog_env_8
/- HOL4: word8_lt_v =
  Closure (merge_env Word8Prog_env_9 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Lt) (WordT W8)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word8_lt_v : v :=
  Closure (merge_env Word8Prog_env_9 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Lt) (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word8Prog_env_10 = write «<» word8_lt_v Word8Prog_env_9 -/
def Word8Prog_env_10 : sem_env v :=
  write (mlit "<") word8_lt_v Word8Prog_env_9
/- HOL4: word8_gt_v =
  Closure (merge_env Word8Prog_env_10 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Lt) (WordT W8)) [Var (Short «v2»); Var (Short «v1»)])) -/
def word8_gt_v : v :=
  Closure (merge_env Word8Prog_env_10 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Lt) (WordT W8)) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))
/- HOL4: Word8Prog_env_11 = write «>» word8_gt_v Word8Prog_env_10 -/
def Word8Prog_env_11 : sem_env v :=
  write (mlit ">") word8_gt_v Word8Prog_env_10
/- HOL4: word8_le_v =
  Closure (merge_env Word8Prog_env_11 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Leq) (WordT W8)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word8_le_v : v :=
  Closure (merge_env Word8Prog_env_11 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Leq) (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word8Prog_env_12 = write «<=» word8_le_v Word8Prog_env_11 -/
def Word8Prog_env_12 : sem_env v :=
  write (mlit "<=") word8_le_v Word8Prog_env_11
/- HOL4: word8_ge_v =
  Closure (merge_env Word8Prog_env_12 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Test (Compare Leq) (WordT W8)) [Var (Short «v2»); Var (Short «v1»)])) -/
def word8_ge_v : v :=
  Closure (merge_env Word8Prog_env_12 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Leq) (WordT W8)) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))
/- HOL4: Word8Prog_env_13 = write «>=» word8_ge_v Word8Prog_env_12 -/
def Word8Prog_env_13 : sem_env v :=
  write (mlit ">=") word8_ge_v Word8Prog_env_12
/- HOL4: word8_lsl_v =
  Closure (merge_env Word8Prog_env_13 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Arith (Shift Lsl) (WordT W8)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word8_lsl_v : v :=
  Closure (merge_env Word8Prog_env_13 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Shift Lsl) (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word8Prog_env_14 = write «<<» word8_lsl_v Word8Prog_env_13 -/
def Word8Prog_env_14 : sem_env v :=
  write (mlit "<<") word8_lsl_v Word8Prog_env_13
/- HOL4: word8_lsr_v =
  Closure (merge_env Word8Prog_env_14 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word8_lsr_v : v :=
  Closure (merge_env Word8Prog_env_14 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Shift Lsr) (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word8Prog_env_15 = write «>>» word8_lsr_v Word8Prog_env_14 -/
def Word8Prog_env_15 : sem_env v :=
  write (mlit ">>") word8_lsr_v Word8Prog_env_14
/- HOL4: word8_asr_v =
  Closure (merge_env Word8Prog_env_15 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Arith (Shift Asr) (WordT W8)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word8_asr_v : v :=
  Closure (merge_env Word8Prog_env_15 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Shift Asr) (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word8Prog_env_16 = write «~>>» word8_asr_v Word8Prog_env_15 -/
def Word8Prog_env_16 : sem_env v :=
  write (mlit "~>>") word8_asr_v Word8Prog_env_15
/- HOL4: word8_ror_v =
  Closure (merge_env Word8Prog_env_16 (merge_env Word64Prog_env_18 init_env)) «v1»
    (Fun «v2» (App (Arith (Shift Ror) (WordT W8)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word8_ror_v : v :=
  Closure (merge_env Word8Prog_env_16 (merge_env Word64Prog_env_18 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Shift Ror) (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word8Prog_env_17 = write «ror» word8_ror_v Word8Prog_env_16 -/
def Word8Prog_env_17 : sem_env v :=
  write (mlit "ror") word8_ror_v Word8Prog_env_16
/- HOL4: Word8Prog_env_18 = write_mod «Word8» Word8Prog_env_17 Word64Prog_env_18 -/
def Word8Prog_env_18 : sem_env v :=
  write_mod (mlit "Word8") Word8Prog_env_17 Word64Prog_env_18

private structure TemporaryCode where
  temp_word_1comp_code : ast.exp
  temp_word8_xorb_code : ast.exp
  temp_word8_tointsigned_code : ast.exp
  temp_word8_toint_code : ast.exp
  temp_word8_ror_code : ast.exp
  temp_word8_plus_code : ast.exp
  temp_word8_orb_code : ast.exp
  temp_word8_minus_code : ast.exp
  temp_word8_lt_code : ast.exp
  temp_word8_lsr_code : ast.exp
  temp_word8_lsl_code : ast.exp
  temp_word8_le_code : ast.exp
  temp_word8_gt_code : ast.exp
  temp_word8_ge_code : ast.exp
  temp_word8_fromint_code : ast.exp
  temp_word8_fromchar_code : ast.exp
  temp_word8_eq_code : ast.exp
  temp_word8_asr_code : ast.exp
  temp_word8_andb_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: Word8Prog$@temp____word_1comp_code____ : exp -/
def temp_word_1comp_code : ast.exp := temporaryCode.temp_word_1comp_code
/- HOL4: Word8Prog$@temp____word8_xorb_code____ : exp -/
def temp_word8_xorb_code : ast.exp := temporaryCode.temp_word8_xorb_code
/- HOL4: Word8Prog$@temp____word8_tointsigned_code____ : exp -/
def temp_word8_tointsigned_code : ast.exp := temporaryCode.temp_word8_tointsigned_code
/- HOL4: Word8Prog$@temp____word8_toint_code____ : exp -/
def temp_word8_toint_code : ast.exp := temporaryCode.temp_word8_toint_code
/- HOL4: Word8Prog$@temp____word8_ror_code____ : exp -/
def temp_word8_ror_code : ast.exp := temporaryCode.temp_word8_ror_code
/- HOL4: Word8Prog$@temp____word8_plus_code____ : exp -/
def temp_word8_plus_code : ast.exp := temporaryCode.temp_word8_plus_code
/- HOL4: Word8Prog$@temp____word8_orb_code____ : exp -/
def temp_word8_orb_code : ast.exp := temporaryCode.temp_word8_orb_code
/- HOL4: Word8Prog$@temp____word8_minus_code____ : exp -/
def temp_word8_minus_code : ast.exp := temporaryCode.temp_word8_minus_code
/- HOL4: Word8Prog$@temp____word8_lt_code____ : exp -/
def temp_word8_lt_code : ast.exp := temporaryCode.temp_word8_lt_code
/- HOL4: Word8Prog$@temp____word8_lsr_code____ : exp -/
def temp_word8_lsr_code : ast.exp := temporaryCode.temp_word8_lsr_code
/- HOL4: Word8Prog$@temp____word8_lsl_code____ : exp -/
def temp_word8_lsl_code : ast.exp := temporaryCode.temp_word8_lsl_code
/- HOL4: Word8Prog$@temp____word8_le_code____ : exp -/
def temp_word8_le_code : ast.exp := temporaryCode.temp_word8_le_code
/- HOL4: Word8Prog$@temp____word8_gt_code____ : exp -/
def temp_word8_gt_code : ast.exp := temporaryCode.temp_word8_gt_code
/- HOL4: Word8Prog$@temp____word8_ge_code____ : exp -/
def temp_word8_ge_code : ast.exp := temporaryCode.temp_word8_ge_code
/- HOL4: Word8Prog$@temp____word8_fromint_code____ : exp -/
def temp_word8_fromint_code : ast.exp := temporaryCode.temp_word8_fromint_code
/- HOL4: Word8Prog$@temp____word8_fromchar_code____ : exp -/
def temp_word8_fromchar_code : ast.exp := temporaryCode.temp_word8_fromchar_code
/- HOL4: Word8Prog$@temp____word8_eq_code____ : exp -/
def temp_word8_eq_code : ast.exp := temporaryCode.temp_word8_eq_code
/- HOL4: Word8Prog$@temp____word8_asr_code____ : exp -/
def temp_word8_asr_code : ast.exp := temporaryCode.temp_word8_asr_code
/- HOL4: Word8Prog$@temp____word8_andb_code____ : exp -/
def temp_word8_andb_code : ast.exp := temporaryCode.temp_word8_andb_code


/- HOL4: word_1comp w = word_xor w 0xFFw:word8 -/
theorem word_1comp_eq (w : word8) : word_1comp w = word_xor w (0xFF : word8) := by
  unfold word_1comp word_xor
  suffices ∀ a : BitVec (dimindex (Fin 8)), ~~~a = a ^^^ (0xFF : BitVec (dimindex (Fin 8))) from this w
  rw [Aux.dimindex_8]
  intro a
  exact (BitVec.xor_allOnes (x := a)).symm

/- HOL4: !f fv fv'. WORD (f :word8) fv ==> (WORD f fv' <=> fv' = fv) -/
theorem WORD_UNICITY_R : ∀ (f : word8) fv fv', WORD f fv → (WORD f fv' ↔ fv' = fv) := by
  intro f fv fv' h
  rw [Aux.M5PartA.word8Eq] at h ⊢
  rw [h]

/- HOL4: !f f' fv. WORD (f :word8) fv ==> (WORD f' fv <=> f = f') -/
theorem WORD_UNICITY_L : ∀ (f f' : word8) fv, WORD f fv → (WORD f' fv ↔ f = f') := by
  intro f f' fv h
  rw [Aux.M5PartA.word8Eq] at h ⊢
  simp [h]

/- HOL4: !n1 n2.n1 <= 255 ==> ((n2w n1 :word8 = n2w n2 /\ n2 <= 255) <=> n1 = n2) -/
theorem n2w_UNICITY :
    ∀ n1 n2 : Nat, n1 ≤ 255 → ((n2w n1 : word8) = n2w n2 ∧ n2 ≤ 255 ↔ n1 = n2) := by
  intro a b ha
  constructor
  · rintro ⟨he,hb⟩
    have := congrArg BitVec.toNat he
    simp only [n2w, BitVec.toNat_ofNat, Aux.dimindex_8] at this
    omega
  · intro he
    subst b
    exact ⟨rfl,ha⟩

/- HOL4: !n1 n2 f. n1 <= 255 /\ WORD (n2w n1 :word8) f ==>
   (WORD (n2w n2 :word8) f /\ n2 <= 255 <=> n1 = n2) -/
theorem WORD_n2w_UNICITY_L :
    ∀ n1 n2 f, n1 ≤ 255 ∧ WORD (n2w n1 : word8) f →
      (WORD (n2w n2 : word8) f ∧ n2 ≤ 255 ↔ n1 = n2) := by
  rintro a b f ⟨ha,hf⟩
  rw [WORD_UNICITY_L _ _ _ hf, n2w_UNICITY a b ha]

end Word8Prog
