import CakeML.Basis.CharProg
import CakeML.Prelude.ConcatWords

noncomputable section
open Classical
namespace Word64Prog
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open CharProg 
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: Word64_andb = $&& -/
def Word64_andb : word64 → word64 → word64 := word_and
/- HOL4: Word64_orb = $|| -/
def Word64_orb : word64 → word64 → word64 := word_or
/- HOL4: Word64_xorb = $?? -/
def Word64_xorb : word64 → word64 → word64 := word_xor
/- HOL4: Word64_asr = $>>~ -/
def Word64_asr : word64 → word64 → word64 := word_asr_bv
/- HOL4: Word64_lsl = $<<~ -/
def Word64_lsl : word64 → word64 → word64 := word_lsl_bv
/- HOL4: Word64_lsr = $>>>~ -/
def Word64_lsr : word64 → word64 → word64 := word_lsr_bv
/- HOL4: Word64_ror = $#>>~ -/
def Word64_ror : word64 → word64 → word64 := word_ror_bv
/- HOL4: Word64_eq = $= -/
def Word64_eq : word64 → word64 → Prop := Eq
/- HOL4: Word64_lt = $<+ -/
def Word64_lt : word64 → word64 → Prop := word_lo
/- HOL4: Word64_gt = $>+ -/
def Word64_gt : word64 → word64 → Prop := word_hi
/- HOL4: Word64_le = $<=+ -/
def Word64_le : word64 → word64 → Prop := word_ls
/- HOL4: Word64_ge = $>=+ -/
def Word64_ge : word64 → word64 → Prop := word_hs
/- HOL4: Word64_plus = $+ -/
def Word64_plus : word64 → word64 → word64 := fun a b => a + b
/- HOL4: Word64_minus = $- -/
def Word64_minus : word64 → word64 → word64 := fun a b => a - b
/- HOL4: Word64_fromInt = n2w -/
def Word64_fromInt : Nat → word64 := n2w
/- HOL4: Word64_toInt = w2n -/
def Word64_toInt : word64 → Nat := w2n
/- HOL4: Word64_toIntSigned = w2i -/
def Word64_toIntSigned : word64 → Int := w2i
/- HOL4: ∀a b c d e f g h. concat_all a b c d e f g h = concat_word_list [a; b; c; d; e; f; g; h] -/
def concat_all (a b c d e f g h : word8) : word64 := concat_word_list [a,b,c,d,e,f,g,h]
/- HOL4: word64_fromint_v =
  Closure (merge_env empty_env (merge_env CharProg_env_17 init_env)) «v1»
    (App (FromTo IntT (WordT W64)) [Var (Short «v1»)]) -/
def word64_fromint_v : v :=
  Closure (merge_env empty_env (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.App (ast.FromTo IntT (WordT W64)) [ast.Var (Short (mlit "v1"))])
/- HOL4: Word64Prog_env = write «fromInt» word64_fromint_v empty_env -/
def Word64Prog_env : sem_env v :=
  write (mlit "fromInt") word64_fromint_v empty_env
/- HOL4: word64_toint_v =
  Closure (merge_env Word64Prog_env (merge_env CharProg_env_17 init_env)) «v1»
    (App (FromTo (WordT W64) IntT) [Var (Short «v1»)]) -/
def word64_toint_v : v :=
  Closure (merge_env Word64Prog_env (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.App (ast.FromTo (WordT W64) IntT) [ast.Var (Short (mlit "v1"))])
/- HOL4: Word64Prog_env_0 = write «toInt» word64_toint_v Word64Prog_env -/
def Word64Prog_env_0 : sem_env v :=
  write (mlit "toInt") word64_toint_v Word64Prog_env
/- HOL4: word64_tointsigned_v =
  Closure (merge_env Word64Prog_env_0 (merge_env CharProg_env_17 init_env)) «v1»
    (Let (SOME «x») (App (FromTo (WordT W64) IntT) [Var (Short «v1»)])
       (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit 9223372036854775808)]) (Var (Short «x»))
          (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit 18446744073709551616)]))) -/
def word64_tointsigned_v : v :=
  Closure (merge_env Word64Prog_env_0 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Let (some (mlit "x")) (ast.App (ast.FromTo (WordT W64) IntT) [ast.Var (Short (mlit "v1"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "x")), ast.Lit (ast.IntLit 9223372036854775808)]) (ast.Var (Short (mlit "x"))) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "x")), ast.Lit (ast.IntLit 18446744073709551616)])))
/- HOL4: Word64Prog_env_1 = write «toIntSigned» word64_tointsigned_v Word64Prog_env_0 -/
def Word64Prog_env_1 : sem_env v :=
  write (mlit "toIntSigned") word64_tointsigned_v Word64Prog_env_0
/- HOL4: word64_andb_v =
  Closure (merge_env Word64Prog_env_1 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2» (App (Arith And (WordT W64)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word64_andb_v : v :=
  Closure (merge_env Word64Prog_env_1 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.And (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word64Prog_env_2 = write «andb» word64_andb_v Word64Prog_env_1 -/
def Word64Prog_env_2 : sem_env v :=
  write (mlit "andb") word64_andb_v Word64Prog_env_1
/- HOL4: word64_orb_v =
  Closure (merge_env Word64Prog_env_2 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2» (App (Arith Or (WordT W64)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word64_orb_v : v :=
  Closure (merge_env Word64Prog_env_2 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Or (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word64Prog_env_3 = write «orb» word64_orb_v Word64Prog_env_2 -/
def Word64Prog_env_3 : sem_env v :=
  write (mlit "orb") word64_orb_v Word64Prog_env_2
/- HOL4: word64_xorb_v =
  Closure (merge_env Word64Prog_env_3 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2» (App (Arith Xor (WordT W64)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word64_xorb_v : v :=
  Closure (merge_env Word64Prog_env_3 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Xor (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word64Prog_env_4 = write «xorb» word64_xorb_v Word64Prog_env_3 -/
def Word64Prog_env_4 : sem_env v :=
  write (mlit "xorb") word64_xorb_v Word64Prog_env_3
/- HOL4: word_1comp_v =
  Closure (merge_env Word64Prog_env_4 (merge_env CharProg_env_17 init_env)) «v1»
    (App (Arith Xor (WordT W64)) [Var (Short «v1»); Lit (Word64 0xFFFFFFFFFFFFFFFFw)]) -/
def word_1comp_v : v :=
  Closure (merge_env Word64Prog_env_4 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.App (ast.Arith ast.Xor (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 0xFFFFFFFFFFFFFFFF))])
/- HOL4: Word64Prog_env_5 = write «notb» word_1comp_v Word64Prog_env_4 -/
def Word64Prog_env_5 : sem_env v :=
  write (mlit "notb") word_1comp_v Word64Prog_env_4
/- HOL4: word64_plus_v =
  Closure (merge_env Word64Prog_env_5 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2» (App (Arith Add (WordT W64)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word64_plus_v : v :=
  Closure (merge_env Word64Prog_env_5 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Add (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word64Prog_env_6 = write «+» word64_plus_v Word64Prog_env_5 -/
def Word64Prog_env_6 : sem_env v :=
  write (mlit "+") word64_plus_v Word64Prog_env_5
/- HOL4: word64_minus_v =
  Closure (merge_env Word64Prog_env_6 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2» (App (Arith Sub (WordT W64)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word64_minus_v : v :=
  Closure (merge_env Word64Prog_env_6 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Sub (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word64Prog_env_7 = write «-» word64_minus_v Word64Prog_env_6 -/
def Word64Prog_env_7 : sem_env v :=
  write (mlit "-") word64_minus_v Word64Prog_env_6
/- HOL4: word64_eq_v =
  Closure (merge_env Word64Prog_env_7 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2» (App (Test Equal (WordT W64)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word64_eq_v : v :=
  Closure (merge_env Word64Prog_env_7 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test ast.Equal (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word64Prog_env_8 = write «=» word64_eq_v Word64Prog_env_7 -/
def Word64Prog_env_8 : sem_env v :=
  write (mlit "=") word64_eq_v Word64Prog_env_7
/- HOL4: word64_lt_v =
  Closure (merge_env Word64Prog_env_8 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2»
       (App (Test (Compare Lt) IntT)
          [App (FromTo (WordT W64) IntT) [Var (Short «v1»)]; App (FromTo (WordT W64) IntT) [Var (Short «v2»)]])) -/
def word64_lt_v : v :=
  Closure (merge_env Word64Prog_env_8 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App (ast.FromTo (WordT W64) IntT) [ast.Var (Short (mlit "v1"))], ast.App (ast.FromTo (WordT W64) IntT) [ast.Var (Short (mlit "v2"))]]))
/- HOL4: Word64Prog_env_9 = write «<» word64_lt_v Word64Prog_env_8 -/
def Word64Prog_env_9 : sem_env v :=
  write (mlit "<") word64_lt_v Word64Prog_env_8
/- HOL4: word64_gt_v =
  Closure (merge_env Word64Prog_env_9 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2»
       (App (Test (Compare Lt) IntT)
          [App (FromTo (WordT W64) IntT) [Var (Short «v2»)]; App (FromTo (WordT W64) IntT) [Var (Short «v1»)]])) -/
def word64_gt_v : v :=
  Closure (merge_env Word64Prog_env_9 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App (ast.FromTo (WordT W64) IntT) [ast.Var (Short (mlit "v2"))], ast.App (ast.FromTo (WordT W64) IntT) [ast.Var (Short (mlit "v1"))]]))
/- HOL4: Word64Prog_env_10 = write «>» word64_gt_v Word64Prog_env_9 -/
def Word64Prog_env_10 : sem_env v :=
  write (mlit ">") word64_gt_v Word64Prog_env_9
/- HOL4: word64_le_v =
  Closure (merge_env Word64Prog_env_10 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2»
       (App (Test (Compare Leq) IntT)
          [App (FromTo (WordT W64) IntT) [Var (Short «v1»)]; App (FromTo (WordT W64) IntT) [Var (Short «v2»)]])) -/
def word64_le_v : v :=
  Closure (merge_env Word64Prog_env_10 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App (ast.FromTo (WordT W64) IntT) [ast.Var (Short (mlit "v1"))], ast.App (ast.FromTo (WordT W64) IntT) [ast.Var (Short (mlit "v2"))]]))
/- HOL4: Word64Prog_env_11 = write «<=» word64_le_v Word64Prog_env_10 -/
def Word64Prog_env_11 : sem_env v :=
  write (mlit "<=") word64_le_v Word64Prog_env_10
/- HOL4: word64_ge_v =
  Closure (merge_env Word64Prog_env_11 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2»
       (App (Test (Compare Leq) IntT)
          [App (FromTo (WordT W64) IntT) [Var (Short «v2»)]; App (FromTo (WordT W64) IntT) [Var (Short «v1»)]])) -/
def word64_ge_v : v :=
  Closure (merge_env Word64Prog_env_11 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App (ast.FromTo (WordT W64) IntT) [ast.Var (Short (mlit "v2"))], ast.App (ast.FromTo (WordT W64) IntT) [ast.Var (Short (mlit "v1"))]]))
/- HOL4: Word64Prog_env_12 = write «>=» word64_ge_v Word64Prog_env_11 -/
def Word64Prog_env_12 : sem_env v :=
  write (mlit ">=") word64_ge_v Word64Prog_env_11
/- HOL4: word64_lsl_v =
  Closure (merge_env Word64Prog_env_12 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2» (App (Arith (Shift Lsl) (WordT W64)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word64_lsl_v : v :=
  Closure (merge_env Word64Prog_env_12 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word64Prog_env_13 = write «<<» word64_lsl_v Word64Prog_env_12 -/
def Word64Prog_env_13 : sem_env v :=
  write (mlit "<<") word64_lsl_v Word64Prog_env_12
/- HOL4: word64_lsr_v =
  Closure (merge_env Word64Prog_env_13 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2» (App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word64_lsr_v : v :=
  Closure (merge_env Word64Prog_env_13 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word64Prog_env_14 = write «>>» word64_lsr_v Word64Prog_env_13 -/
def Word64Prog_env_14 : sem_env v :=
  write (mlit ">>") word64_lsr_v Word64Prog_env_13
/- HOL4: word64_asr_v =
  Closure (merge_env Word64Prog_env_14 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2» (App (Arith (Shift Asr) (WordT W64)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word64_asr_v : v :=
  Closure (merge_env Word64Prog_env_14 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Shift Asr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word64Prog_env_15 = write «~>>» word64_asr_v Word64Prog_env_14 -/
def Word64Prog_env_15 : sem_env v :=
  write (mlit "~>>") word64_asr_v Word64Prog_env_14
/- HOL4: word64_ror_v =
  Closure (merge_env Word64Prog_env_15 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2» (App (Arith (Shift Ror) (WordT W64)) [Var (Short «v1»); Var (Short «v2»)])) -/
def word64_ror_v : v :=
  Closure (merge_env Word64Prog_env_15 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Shift Ror) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: Word64Prog_env_16 = write «ror» word64_ror_v Word64Prog_env_15 -/
def Word64Prog_env_16 : sem_env v :=
  write (mlit "ror") word64_ror_v Word64Prog_env_15
/- HOL4: concat_all_v =
  Closure (merge_env Word64Prog_env_16 (merge_env CharProg_env_17 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Fun «v5»
                (Fun «v6»
                   (Fun «v7»
                      (Fun «v8»
                         (App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [Var (Short «v1»)]];
                                   Lit (Word64 0w)]; Lit (Word64 0w)];
                             App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [Var (Short «v2»)]];
                                         Lit (Word64 0w)]; Lit (Word64 0w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT) [Var (Short «v3»)]]; Lit (Word64 0w)];
                                            Lit (Word64 0w)];
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith Or (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                       [App (FromTo (WordT W8) IntT) [Var (Short «v4»)]];
                                                     Lit (Word64 0w)]; Lit (Word64 0w)];
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith Or (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                             [App (FromTo (WordT W8) IntT) [Var (Short «v5»)]];
                                                           Lit (Word64 0w)]; Lit (Word64 0w)];
                                                     App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith Or (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                   [App (FromTo (WordT W8) IntT) [Var (Short «v6»)]];
                                                                 Lit (Word64 0w)]; Lit (Word64 0w)];
                                                           App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith Or (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                         [App (FromTo (WordT W8) IntT)
                                                                            [Var (Short «v7»)]]; Lit (Word64 0w)];
                                                                    Lit (Word64 0w)];
                                                                 App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [App (FromTo (WordT W8) IntT)
                                                                               [Var (Short «v8»)]]; Lit (Word64 0w)];
                                                                       Lit (Word64 0w)]; Lit (Word64 8w)]];
                                                              Lit (Word64 8w)]]; Lit (Word64 8w)]]; Lit (Word64 8w)]];
                                            Lit (Word64 8w)]]; Lit (Word64 8w)]]; Lit (Word64 8w)]])))))))) -/
def concat_all_v : v :=
  Closure (merge_env Word64Prog_env_16 (merge_env CharProg_env_17 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v5") (ast.Fun (mlit "v6") (ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.App (ast.Arith ast.Or (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.FromTo IntT (WordT W64)) [ast.App (ast.FromTo (WordT W8) IntT) [ast.Var (Short (mlit "v1"))]], ast.Lit (ast.Word64 (n2w 0))], ast.Lit (ast.Word64 (n2w 0))], ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith ast.Or (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.FromTo IntT (WordT W64)) [ast.App (ast.FromTo (WordT W8) IntT) [ast.Var (Short (mlit "v2"))]], ast.Lit (ast.Word64 (n2w 0))], ast.Lit (ast.Word64 (n2w 0))], ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith ast.Or (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.FromTo IntT (WordT W64)) [ast.App (ast.FromTo (WordT W8) IntT) [ast.Var (Short (mlit "v3"))]], ast.Lit (ast.Word64 (n2w 0))], ast.Lit (ast.Word64 (n2w 0))], ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith ast.Or (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.FromTo IntT (WordT W64)) [ast.App (ast.FromTo (WordT W8) IntT) [ast.Var (Short (mlit "v4"))]], ast.Lit (ast.Word64 (n2w 0))], ast.Lit (ast.Word64 (n2w 0))], ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith ast.Or (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.FromTo IntT (WordT W64)) [ast.App (ast.FromTo (WordT W8) IntT) [ast.Var (Short (mlit "v5"))]], ast.Lit (ast.Word64 (n2w 0))], ast.Lit (ast.Word64 (n2w 0))], ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith ast.Or (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.FromTo IntT (WordT W64)) [ast.App (ast.FromTo (WordT W8) IntT) [ast.Var (Short (mlit "v6"))]], ast.Lit (ast.Word64 (n2w 0))], ast.Lit (ast.Word64 (n2w 0))], ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith ast.Or (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.FromTo IntT (WordT W64)) [ast.App (ast.FromTo (WordT W8) IntT) [ast.Var (Short (mlit "v7"))]], ast.Lit (ast.Word64 (n2w 0))], ast.Lit (ast.Word64 (n2w 0))], ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.FromTo IntT (WordT W64)) [ast.App (ast.FromTo (WordT W8) IntT) [ast.Var (Short (mlit "v8"))]], ast.Lit (ast.Word64 (n2w 0))], ast.Lit (ast.Word64 (n2w 0))], ast.Lit (ast.Word64 (n2w 8))]], ast.Lit (ast.Word64 (n2w 8))]], ast.Lit (ast.Word64 (n2w 8))]], ast.Lit (ast.Word64 (n2w 8))]], ast.Lit (ast.Word64 (n2w 8))]], ast.Lit (ast.Word64 (n2w 8))]], ast.Lit (ast.Word64 (n2w 8))]]))))))))
/- HOL4: Word64Prog_env_17 = write «concatAll» concat_all_v Word64Prog_env_16 -/
def Word64Prog_env_17 : sem_env v :=
  write (mlit "concatAll") concat_all_v Word64Prog_env_16
/- HOL4: Word64Prog_env_18 = write_mod «Word64» Word64Prog_env_17 CharProg_env_17 -/
def Word64Prog_env_18 : sem_env v :=
  write_mod (mlit "Word64") Word64Prog_env_17 CharProg_env_17

private structure TemporaryCode where
  temp_word_1comp_code : ast.exp
  temp_word64_xorb_code : ast.exp
  temp_word64_tointsigned_code : ast.exp
  temp_word64_toint_code : ast.exp
  temp_word64_ror_code : ast.exp
  temp_word64_plus_code : ast.exp
  temp_word64_orb_code : ast.exp
  temp_word64_minus_code : ast.exp
  temp_word64_lt_code : ast.exp
  temp_word64_lsr_code : ast.exp
  temp_word64_lsl_code : ast.exp
  temp_word64_le_code : ast.exp
  temp_word64_gt_code : ast.exp
  temp_word64_ge_code : ast.exp
  temp_word64_fromint_code : ast.exp
  temp_word64_eq_code : ast.exp
  temp_word64_asr_code : ast.exp
  temp_word64_andb_code : ast.exp
  temp_concat_all_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: Word64Prog$@temp____word_1comp_code____ : exp -/
def temp_word_1comp_code : ast.exp := temporaryCode.temp_word_1comp_code
/- HOL4: Word64Prog$@temp____word64_xorb_code____ : exp -/
def temp_word64_xorb_code : ast.exp := temporaryCode.temp_word64_xorb_code
/- HOL4: Word64Prog$@temp____word64_tointsigned_code____ : exp -/
def temp_word64_tointsigned_code : ast.exp := temporaryCode.temp_word64_tointsigned_code
/- HOL4: Word64Prog$@temp____word64_toint_code____ : exp -/
def temp_word64_toint_code : ast.exp := temporaryCode.temp_word64_toint_code
/- HOL4: Word64Prog$@temp____word64_ror_code____ : exp -/
def temp_word64_ror_code : ast.exp := temporaryCode.temp_word64_ror_code
/- HOL4: Word64Prog$@temp____word64_plus_code____ : exp -/
def temp_word64_plus_code : ast.exp := temporaryCode.temp_word64_plus_code
/- HOL4: Word64Prog$@temp____word64_orb_code____ : exp -/
def temp_word64_orb_code : ast.exp := temporaryCode.temp_word64_orb_code
/- HOL4: Word64Prog$@temp____word64_minus_code____ : exp -/
def temp_word64_minus_code : ast.exp := temporaryCode.temp_word64_minus_code
/- HOL4: Word64Prog$@temp____word64_lt_code____ : exp -/
def temp_word64_lt_code : ast.exp := temporaryCode.temp_word64_lt_code
/- HOL4: Word64Prog$@temp____word64_lsr_code____ : exp -/
def temp_word64_lsr_code : ast.exp := temporaryCode.temp_word64_lsr_code
/- HOL4: Word64Prog$@temp____word64_lsl_code____ : exp -/
def temp_word64_lsl_code : ast.exp := temporaryCode.temp_word64_lsl_code
/- HOL4: Word64Prog$@temp____word64_le_code____ : exp -/
def temp_word64_le_code : ast.exp := temporaryCode.temp_word64_le_code
/- HOL4: Word64Prog$@temp____word64_gt_code____ : exp -/
def temp_word64_gt_code : ast.exp := temporaryCode.temp_word64_gt_code
/- HOL4: Word64Prog$@temp____word64_ge_code____ : exp -/
def temp_word64_ge_code : ast.exp := temporaryCode.temp_word64_ge_code
/- HOL4: Word64Prog$@temp____word64_fromint_code____ : exp -/
def temp_word64_fromint_code : ast.exp := temporaryCode.temp_word64_fromint_code
/- HOL4: Word64Prog$@temp____word64_eq_code____ : exp -/
def temp_word64_eq_code : ast.exp := temporaryCode.temp_word64_eq_code
/- HOL4: Word64Prog$@temp____word64_asr_code____ : exp -/
def temp_word64_asr_code : ast.exp := temporaryCode.temp_word64_asr_code
/- HOL4: Word64Prog$@temp____word64_andb_code____ : exp -/
def temp_word64_andb_code : ast.exp := temporaryCode.temp_word64_andb_code
/- HOL4: Word64Prog$@temp____concat_all_code____ : exp -/
def temp_concat_all_code : ast.exp := temporaryCode.temp_concat_all_code


/- HOL4: word_1comp w = word_xor w 0xFFFFFFFFFFFFFFFFw:word64 -/
theorem word_1comp_eq (w : word64) : word_1comp w = word_xor w (0xFFFFFFFFFFFFFFFF : word64) := by
  unfold word_1comp word_xor
  suffices ∀ a : BitVec (dimindex (Fin 64)), ~~~a = a ^^^ (0xFFFFFFFFFFFFFFFF : BitVec (dimindex (Fin 64))) from this w
  rw [Aux.dimindex_64]
  intro a
  exact (BitVec.xor_allOnes (x := a)).symm

end Word64Prog
