import CakeML.Basis.CommandLineProg
import CakeML.Aux.M6PartC.Cuts
import CakeML.Aux.M6PartC.Spacing
import CakeML.Aux.PartA.Concat

noncomputable section
open Classical
namespace DoubleProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open CommandLineProg MapProg SetProg CharProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: Double_uminus = float64_neg -/
def Double_uminus := float64_neg
/- HOL4: Double_times = float64_mul -/
def Double_times := float64_mul
/- HOL4: Double_sqrt = float64_sqrt -/
def Double_sqrt := float64_sqrt
/- HOL4: Double_plus = float64_add -/
def Double_plus := float64_add
/- HOL4: Double_minus = float64_sub -/
def Double_minus := float64_sub
/- HOL4: Double_lt = float64_less -/
def Double_lt := float64_less
/- HOL4: Double_le = float64_less_equal -/
def Double_le := float64_less_equal
/- HOL4: Double_gt = float64_greater -/
def Double_gt := float64_greater
/- HOL4: Double_ge = float64_greater_equal -/
def Double_ge := float64_greater_equal
/- HOL4: Double_eq = float64_equal -/
def Double_eq := float64_equal
/- HOL4: Double_div = float64_div -/
def Double_div := float64_div
/- HOL4: Double_abs = float64_abs -/
def Double_abs := float64_abs
/- HOL4: Type float64 = “:(52,11)float” -/
abbrev float64 := ml_translator.F64
/- HOL4: ∀d. byte_0 d = w2w d -/
def byte_0 (x : word64) : word8 := w2w (word_lsr x 0)
/- HOL4: ∀d. byte_1 d = w2w (d ⋙ 8) -/
def byte_1 (x : word64) : word8 := w2w (word_lsr x 8)
/- HOL4: ∀d. byte_2 d = w2w (d ⋙ 16) -/
def byte_2 (x : word64) : word8 := w2w (word_lsr x 16)
/- HOL4: ∀d. byte_3 d = w2w (d ⋙ 24) -/
def byte_3 (x : word64) : word8 := w2w (word_lsr x 24)
/- HOL4: ∀d. byte_4 d = w2w (d ⋙ 32) -/
def byte_4 (x : word64) : word8 := w2w (word_lsr x 32)
/- HOL4: ∀d. byte_5 d = w2w (d ⋙ 40) -/
def byte_5 (x : word64) : word8 := w2w (word_lsr x 40)
/- HOL4: ∀d. byte_6 d = w2w (d ⋙ 48) -/
def byte_6 (x : word64) : word8 := w2w (word_lsr x 48)
/- HOL4: ∀d. byte_7 d = w2w (d ⋙ 56) -/
def byte_7 (x : word64) : word8 := w2w (word_lsr x 56)
/- HOL4: bytes_loc = Loc T 0 -/
def bytes_loc := Loc True 0
/- HOL4: ∀c. is_0_byte c ⇔ c = 0w -/
def is_0_byte (c : word8) := c = n2w 0
/- HOL4: ∀s. prepareString s = translate (λc. if c = #"~" then #"-" else c) s -/
def prepareString := mlstring.translate (fun c => if c = CHR 126 then CHR 45 else c)
/- HOL4: ∀f. significand f = float_to_fp64 f && 0xFFFFFFFFFFFFFw -/
def significand (x : F64) := word_and (float_to_fp64 x) (n2w 0xFFFFFFFFFFFFF)
/- HOL4: ∀f. exponent f = float_to_fp64 f ⋙ 52 && 2047w -/
def exponent (x : F64) := word_and (word_lsr (float_to_fp64 x) 52) (n2w 2047)
/- HOL4: ∀f. sign f = float_to_fp64 f ⋙ 63 && 1w -/
def sign (x : F64) := word_and (word_lsr (float_to_fp64 x) 63) (n2w 1)
/- HOL4: ∀sgn exp sgf. construct sgn exp sgf = fp64_to_float ((sgn && 1w) ≪ 63 ‖ (exp && 2047w) ≪ 52 ‖ sgf && 0xFFFFFFFFFFFFFw) -/
def construct (s e f : word64) := fp64_to_float (word_or (word_or (word_lsl (word_and s (n2w 1)) 63) (word_lsl (word_and e (n2w 2047)) 52)) (word_and f (n2w 0xFFFFFFFFFFFFF)))
/- HOL4: ∀f. fnext_hi f = fp64_to_float (float_to_fp64 f + 1w) -/
def fnext_hi (x : F64) := fp64_to_float (float_to_fp64 x + n2w 1)
/- HOL4: ∀f. fnext_lo f = fp64_to_float (float_to_fp64 f − 1w) -/
def fnext_lo (x : F64) := fp64_to_float (float_to_fp64 x - n2w 1)
/- HOL4: Overload f2r[local] = “float_to_real” -/
abbrev f2r (f : float α β) := HOL.float_to_real f
/- HOL4: Overload nl[local] = “next_lo” -/
abbrev nl (f : float α β) := HOL.next_lo f
/- HOL4: flt_max = <|Sign := 0w; Exponent := 2046w; Significand := 0xFFFFFFFFFFFFFw|> -/
def flt_max : F64 := {Sign := n2w 0, Exponent := n2w 2046, Significand := n2w 0xFFFFFFFFFFFFF}
/- HOL4: FLOAT64 flt_max flt_max_v -/
def flt_max_v := Litv (Float64 (float_to_fp64 flt_max))
/- HOL4: ∀po. flt_max_refs po = [] -/
def flt_max_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure flt_maxOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: flt_max_po -/
def flt_max_po := (Classical.choice (inferInstance : Nonempty flt_maxOracle)).fn
/- HOL4: Overload precision[local] = “dimindex” -/
abbrev precision := HOL.dimindex
/- HOL4: maxulp = <|Sign := 0w; Significand := 0w; Exponent := 1994w|> -/
def maxulp : F64 := {Sign := n2w 0, Significand := n2w 0, Exponent := n2w 1994}
/- HOL4: FLOAT64 maxulp maxulp_v -/
def maxulp_v := Litv (Float64 (float_to_fp64 maxulp))
/- HOL4: ∀po. maxulp_refs po = [] -/
def maxulp_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure maxulpOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: maxulp_po -/
def maxulp_po := (Classical.choice (inferInstance : Nonempty maxulpOracle)).fn
/- HOL4: twicemaxulp = <|Sign := 0w; Significand := 0w; Exponent := 1995w|> -/
def twicemaxulp : F64 := {Sign := n2w 0, Significand := n2w 0, Exponent := n2w 1995}
/- HOL4: FLOAT64 twicemaxulp twicemaxulp_v -/
def twicemaxulp_v := Litv (Float64 (float_to_fp64 twicemaxulp))
/- HOL4: ∀po. twicemaxulp_refs po = [] -/
def twicemaxulp_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure twicemaxulpOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: twicemaxulp_po -/
def twicemaxulp_po := (Classical.choice (inferInstance : Nonempty twicemaxulpOracle)).fn
/- HOL4: posinf64 = <|Sign := 0w; Exponent := 2047w; Significand := 0w|> -/
def posinf64 : F64 := {Sign := n2w 0, Exponent := n2w 2047, Significand := n2w 0}
/- HOL4: FLOAT64 posinf64 posinf64_v -/
def posinf64_v := Litv (Float64 (float_to_fp64 posinf64))
/- HOL4: ∀po. posinf64_refs po = [] -/
def posinf64_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure posinf64Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: posinf64_po -/
def posinf64_po := (Classical.choice (inferInstance : Nonempty posinf64Oracle)).fn
/- HOL4: neginf64 = <|Sign := 1w; Exponent := 2047w; Significand := 0w|> -/
def neginf64 : F64 := {Sign := n2w 1, Exponent := n2w 2047, Significand := n2w 0}
/- HOL4: FLOAT64 neginf64 neginf64_v -/
def neginf64_v := Litv (Float64 (float_to_fp64 neginf64))
/- HOL4: ∀po. neginf64_refs po = [] -/
def neginf64_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure neginf64Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: neginf64_po -/
def neginf64_po := (Classical.choice (inferInstance : Nonempty neginf64Oracle)).fn
/- HOL4: posmin64 = <|Sign := 0w; Exponent := 0w; Significand := 1w|> -/
def posmin64 : F64 := {Sign := n2w 0, Exponent := n2w 0, Significand := n2w 1}
/- HOL4: FLOAT64 posmin64 posmin64_v -/
def posmin64_v := Litv (Float64 (float_to_fp64 posmin64))
/- HOL4: ∀po. posmin64_refs po = [] -/
def posmin64_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure posmin64Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: posmin64_po -/
def posmin64_po := (Classical.choice (inferInstance : Nonempty posmin64Oracle)).fn
/- HOL4: poszero64 = <|Sign := 0w; Exponent := 0w; Significand := 0w|> -/
def poszero64 : F64 := {Sign := n2w 0, Exponent := n2w 0, Significand := n2w 0}
/- HOL4: FLOAT64 poszero64 poszero64_v -/
def poszero64_v := Litv (Float64 (float_to_fp64 poszero64))
/- HOL4: ∀po. poszero64_refs po = [] -/
def poszero64_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
/- HOL4: poszero64_po, without a saved equation; the theorem about the theory's code that HOL4 saves allows only the identity -/
def poszero64_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po
/- HOL4: ∀f0.
    ffloat_ulp f0 =
    (let
       f = float64_abs f0
     in
       if float_is_finite f then if f = flt_max then maxulp else float64_sub (fnext_hi f) f else twicemaxulp) -/
def ffloat_ulp (x : F64) := let f := float64_abs x; if float_is_finite f then if f = flt_max then maxulp else float64_sub (fnext_hi f) f else twicemaxulp
/- HOL4: DoubleProg_env = write «bytes» bytes_loc empty_env -/
def DoubleProg_env : sem_env v :=
  write (mlit "bytes") bytes_loc empty_env
/- HOL4: byte_0_v =
  Closure (merge_env DoubleProg_env (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) «v1»
    (App (Arith (Shift Lsl) (WordT W8))
       [App (FromTo IntT (WordT W8))
          [App (FromTo (WordT W64) IntT) [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 0w)]]];
        Lit (Word8 0w)]) -/
def byte_0_v : v :=
  Closure (merge_env DoubleProg_env (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) (mlit "v1") (ast.App (ast.Arith (ast.Shift Lsl) (WordT W8)) [ast.App (ast.FromTo IntT (WordT W8)) [ast.App (ast.FromTo (WordT W64) IntT) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 0))]]], ast.Lit (ast.Word8 (n2w 0))])
/- HOL4: DoubleProg_env_0 = write «byte_0» byte_0_v DoubleProg_env -/
def DoubleProg_env_0 : sem_env v :=
  write (mlit "byte_0") byte_0_v DoubleProg_env
/- HOL4: byte_1_v =
  Closure (merge_env DoubleProg_env_0 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) «v1»
    (App (Arith (Shift Lsl) (WordT W8))
       [App (FromTo IntT (WordT W8))
          [App (FromTo (WordT W64) IntT)
             [App (Arith (Shift Lsr) (WordT W64))
                [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 8w)]; Lit (Word64 0w)]]];
        Lit (Word8 0w)]) -/
def byte_1_v : v :=
  Closure (merge_env DoubleProg_env_0 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) (mlit "v1") (ast.App (ast.Arith (ast.Shift Lsl) (WordT W8)) [ast.App (ast.FromTo IntT (WordT W8)) [ast.App (ast.FromTo (WordT W64) IntT) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 8))], ast.Lit (ast.Word64 (n2w 0))]]], ast.Lit (ast.Word8 (n2w 0))])
/- HOL4: DoubleProg_env_1 = write «byte_1» byte_1_v DoubleProg_env_0 -/
def DoubleProg_env_1 : sem_env v :=
  write (mlit "byte_1") byte_1_v DoubleProg_env_0
/- HOL4: byte_2_v =
  Closure (merge_env DoubleProg_env_1 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) «v1»
    (App (Arith (Shift Lsl) (WordT W8))
       [App (FromTo IntT (WordT W8))
          [App (FromTo (WordT W64) IntT)
             [App (Arith (Shift Lsr) (WordT W64))
                [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 16w)]; Lit (Word64 0w)]]];
        Lit (Word8 0w)]) -/
def byte_2_v : v :=
  Closure (merge_env DoubleProg_env_1 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) (mlit "v1") (ast.App (ast.Arith (ast.Shift Lsl) (WordT W8)) [ast.App (ast.FromTo IntT (WordT W8)) [ast.App (ast.FromTo (WordT W64) IntT) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 16))], ast.Lit (ast.Word64 (n2w 0))]]], ast.Lit (ast.Word8 (n2w 0))])
/- HOL4: DoubleProg_env_2 = write «byte_2» byte_2_v DoubleProg_env_1 -/
def DoubleProg_env_2 : sem_env v :=
  write (mlit "byte_2") byte_2_v DoubleProg_env_1
/- HOL4: byte_3_v =
  Closure (merge_env DoubleProg_env_2 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) «v1»
    (App (Arith (Shift Lsl) (WordT W8))
       [App (FromTo IntT (WordT W8))
          [App (FromTo (WordT W64) IntT)
             [App (Arith (Shift Lsr) (WordT W64))
                [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 24w)]; Lit (Word64 0w)]]];
        Lit (Word8 0w)]) -/
def byte_3_v : v :=
  Closure (merge_env DoubleProg_env_2 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) (mlit "v1") (ast.App (ast.Arith (ast.Shift Lsl) (WordT W8)) [ast.App (ast.FromTo IntT (WordT W8)) [ast.App (ast.FromTo (WordT W64) IntT) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 24))], ast.Lit (ast.Word64 (n2w 0))]]], ast.Lit (ast.Word8 (n2w 0))])
/- HOL4: DoubleProg_env_3 = write «byte_3» byte_3_v DoubleProg_env_2 -/
def DoubleProg_env_3 : sem_env v :=
  write (mlit "byte_3") byte_3_v DoubleProg_env_2
/- HOL4: byte_4_v =
  Closure (merge_env DoubleProg_env_3 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) «v1»
    (App (Arith (Shift Lsl) (WordT W8))
       [App (FromTo IntT (WordT W8))
          [App (FromTo (WordT W64) IntT)
             [App (Arith (Shift Lsr) (WordT W64))
                [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 32w)]; Lit (Word64 0w)]]];
        Lit (Word8 0w)]) -/
def byte_4_v : v :=
  Closure (merge_env DoubleProg_env_3 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) (mlit "v1") (ast.App (ast.Arith (ast.Shift Lsl) (WordT W8)) [ast.App (ast.FromTo IntT (WordT W8)) [ast.App (ast.FromTo (WordT W64) IntT) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 32))], ast.Lit (ast.Word64 (n2w 0))]]], ast.Lit (ast.Word8 (n2w 0))])
/- HOL4: DoubleProg_env_4 = write «byte_4» byte_4_v DoubleProg_env_3 -/
def DoubleProg_env_4 : sem_env v :=
  write (mlit "byte_4") byte_4_v DoubleProg_env_3
/- HOL4: byte_5_v =
  Closure (merge_env DoubleProg_env_4 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) «v1»
    (App (Arith (Shift Lsl) (WordT W8))
       [App (FromTo IntT (WordT W8))
          [App (FromTo (WordT W64) IntT)
             [App (Arith (Shift Lsr) (WordT W64))
                [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 40w)]; Lit (Word64 0w)]]];
        Lit (Word8 0w)]) -/
def byte_5_v : v :=
  Closure (merge_env DoubleProg_env_4 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) (mlit "v1") (ast.App (ast.Arith (ast.Shift Lsl) (WordT W8)) [ast.App (ast.FromTo IntT (WordT W8)) [ast.App (ast.FromTo (WordT W64) IntT) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 40))], ast.Lit (ast.Word64 (n2w 0))]]], ast.Lit (ast.Word8 (n2w 0))])
/- HOL4: DoubleProg_env_5 = write «byte_5» byte_5_v DoubleProg_env_4 -/
def DoubleProg_env_5 : sem_env v :=
  write (mlit "byte_5") byte_5_v DoubleProg_env_4
/- HOL4: byte_6_v =
  Closure (merge_env DoubleProg_env_5 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) «v1»
    (App (Arith (Shift Lsl) (WordT W8))
       [App (FromTo IntT (WordT W8))
          [App (FromTo (WordT W64) IntT)
             [App (Arith (Shift Lsr) (WordT W64))
                [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 48w)]; Lit (Word64 0w)]]];
        Lit (Word8 0w)]) -/
def byte_6_v : v :=
  Closure (merge_env DoubleProg_env_5 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) (mlit "v1") (ast.App (ast.Arith (ast.Shift Lsl) (WordT W8)) [ast.App (ast.FromTo IntT (WordT W8)) [ast.App (ast.FromTo (WordT W64) IntT) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 48))], ast.Lit (ast.Word64 (n2w 0))]]], ast.Lit (ast.Word8 (n2w 0))])
/- HOL4: DoubleProg_env_6 = write «byte_6» byte_6_v DoubleProg_env_5 -/
def DoubleProg_env_6 : sem_env v :=
  write (mlit "byte_6") byte_6_v DoubleProg_env_5
/- HOL4: byte_7_v =
  Closure (merge_env DoubleProg_env_6 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) «v1»
    (App (Arith (Shift Lsl) (WordT W8))
       [App (FromTo IntT (WordT W8))
          [App (FromTo (WordT W64) IntT)
             [App (Arith (Shift Lsr) (WordT W64))
                [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 56w)]; Lit (Word64 0w)]]];
        Lit (Word8 0w)]) -/
def byte_7_v : v :=
  Closure (merge_env DoubleProg_env_6 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) (mlit "v1") (ast.App (ast.Arith (ast.Shift Lsl) (WordT W8)) [ast.App (ast.FromTo IntT (WordT W8)) [ast.App (ast.FromTo (WordT W64) IntT) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 56))], ast.Lit (ast.Word64 (n2w 0))]]], ast.Lit (ast.Word8 (n2w 0))])
/- HOL4: DoubleProg_env_7 = write «byte_7» byte_7_v DoubleProg_env_6 -/
def DoubleProg_env_7 : sem_env v :=
  write (mlit "byte_7") byte_7_v DoubleProg_env_6
/- HOL4: is_0_byte_v =
  Closure (merge_env DoubleProg_env_7 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) «v1»
    (App (Test Equal (WordT W8)) [Var (Short «v1»); Lit (Word8 0w)]) -/
def is_0_byte_v : v :=
  Closure (merge_env DoubleProg_env_7 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) (mlit "v1") (ast.App (ast.Test ast.Equal (WordT W8)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word8 (n2w 0))])
/- HOL4: DoubleProg_env_8 = write «is_0_byte» is_0_byte_v DoubleProg_env_7 -/
def DoubleProg_env_8 : sem_env v :=
  write (mlit "is_0_byte") is_0_byte_v DoubleProg_env_7
/- HOL4: Double_read_bytes_v =
  Recclosure (merge_env DoubleProg_env_8 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))
    [(«read_bytes»,«offset»,
      Let (SOME «a»)
        (App Opapp [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «bytes»)]; Var (Short «offset»)])
        (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «+»); Var (Short «offset»)]; Lit (IntLit 1)])
           (Let (SOME «b»)
              (App Opapp [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «bytes»)]; Var (Short « v0»)])
              (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «+»); Var (Short «offset»)]; Lit (IntLit 2)])
                 (Let (SOME «c»)
                    (App Opapp
                       [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «bytes»)]; Var (Short « v1»)])
                    (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «+»); Var (Short «offset»)]; Lit (IntLit 3)])
                       (Let (SOME «d»)
                          (App Opapp
                             [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «bytes»)]; Var (Short « v2»)])
                          (Let (SOME « v3»)
                             (App Opapp [App Opapp [Var (Short «+»); Var (Short «offset»)]; Lit (IntLit 4)])
                             (Let (SOME «e»)
                                (App Opapp
                                   [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «bytes»)];
                                    Var (Short « v3»)])
                                (Let (SOME « v4»)
                                   (App Opapp [App Opapp [Var (Short «+»); Var (Short «offset»)]; Lit (IntLit 5)])
                                   (Let (SOME «f»)
                                      (App Opapp
                                         [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «bytes»)];
                                          Var (Short « v4»)])
                                      (Let (SOME « v5»)
                                         (App Opapp [App Opapp [Var (Short «+»); Var (Short «offset»)]; Lit (IntLit 6)])
                                         (Let (SOME «g»)
                                            (App Opapp
                                               [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «bytes»)];
                                                Var (Short « v5»)])
                                            (Let (SOME « v6»)
                                               (App Opapp
                                                  [App Opapp [Var (Short «+»); Var (Short «offset»)]; Lit (IntLit 7)])
                                               (Let (SOME «h»)
                                                  (App Opapp
                                                     [App Opapp
                                                        [Var (Long «Word8Array» (Short «sub»)); Var (Short «bytes»)];
                                                      Var (Short « v6»)])
                                                  (App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [App Opapp
                                                                          [Var (Long «Word64» (Short «concatAll»));
                                                                           Var (Short «a»)]; Var (Short «b»)];
                                                                     Var (Short «c»)]; Var (Short «d»)];
                                                               Var (Short «e»)]; Var (Short «f»)]; Var (Short «g»)];
                                                      Var (Short «h»)]))))))))))))))))] «read_bytes» -/
def Double_read_bytes_v : v :=
  Recclosure (merge_env DoubleProg_env_8 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) [((mlit "read_bytes"),(mlit "offset"), ast.Let (some (mlit "a")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit "offset"))]) (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit "b")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 2)]) (ast.Let (some (mlit "c")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 3)]) (ast.Let (some (mlit "d")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit "e")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v3"))]) (ast.Let (some (mlit " v4")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 5)]) (ast.Let (some (mlit "f")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v4"))]) (ast.Let (some (mlit " v5")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 6)]) (ast.Let (some (mlit "g")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v5"))]) (ast.Let (some (mlit " v6")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 7)]) (ast.Let (some (mlit "h")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v6"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word64") (Short (mlit "concatAll"))), ast.Var (Short (mlit "a"))], ast.Var (Short (mlit "b"))], ast.Var (Short (mlit "c"))], ast.Var (Short (mlit "d"))], ast.Var (Short (mlit "e"))], ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "g"))], ast.Var (Short (mlit "h"))]))))))))))))))))] (mlit "read_bytes")
/- HOL4: DoubleProg_env_9 = write «read_bytes» Double_read_bytes_v DoubleProg_env_8 -/
def DoubleProg_env_9 : sem_env v :=
  write (mlit "read_bytes") Double_read_bytes_v DoubleProg_env_8
/- HOL4: Double_write_bytes_v =
  Recclosure (merge_env DoubleProg_env_9 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))
    [(«write_bytes»,«offset»,
      Fun «d»
        (Let (SOME « v0») (App Opapp [Var (Short «byte_0»); Var (Short «d»)])
           (Let NONE
              (App Opapp
                 [App Opapp
                    [App Opapp [Var (Long «Word8Array» (Short «update»)); Var (Short «bytes»)]; Var (Short «offset»)];
                  Var (Short « v0»)])
              (Let (SOME « v2») (App Opapp [Var (Short «byte_1»); Var (Short «d»)])
                 (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «+»); Var (Short «offset»)]; Lit (IntLit 1)])
                    (Let NONE
                       (App Opapp
                          [App Opapp
                             [App Opapp [Var (Long «Word8Array» (Short «update»)); Var (Short «bytes»)];
                              Var (Short « v1»)]; Var (Short « v2»)])
                       (Let (SOME « v4») (App Opapp [Var (Short «byte_2»); Var (Short «d»)])
                          (Let (SOME « v3»)
                             (App Opapp [App Opapp [Var (Short «+»); Var (Short «offset»)]; Lit (IntLit 2)])
                             (Let NONE
                                (App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Long «Word8Array» (Short «update»)); Var (Short «bytes»)];
                                       Var (Short « v3»)]; Var (Short « v4»)])
                                (Let (SOME « v6») (App Opapp [Var (Short «byte_3»); Var (Short «d»)])
                                   (Let (SOME « v5»)
                                      (App Opapp [App Opapp [Var (Short «+»); Var (Short «offset»)]; Lit (IntLit 3)])
                                      (Let NONE
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [Var (Long «Word8Array» (Short «update»)); Var (Short «bytes»)];
                                                Var (Short « v5»)]; Var (Short « v6»)])
                                         (Let (SOME « v8») (App Opapp [Var (Short «byte_4»); Var (Short «d»)])
                                            (Let (SOME « v7»)
                                               (App Opapp
                                                  [App Opapp [Var (Short «+»); Var (Short «offset»)]; Lit (IntLit 4)])
                                               (Let NONE
                                                  (App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var (Long «Word8Array» (Short «update»));
                                                            Var (Short «bytes»)]; Var (Short « v7»)]; Var (Short « v8»)])
                                                  (Let (SOME « v10») (App Opapp [Var (Short «byte_5»); Var (Short «d»)])
                                                     (Let (SOME « v9»)
                                                        (App Opapp
                                                           [App Opapp [Var (Short «+»); Var (Short «offset»)];
                                                            Lit (IntLit 5)])
                                                        (Let NONE
                                                           (App Opapp
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [Var (Long «Word8Array» (Short «update»));
                                                                     Var (Short «bytes»)]; Var (Short « v9»)];
                                                               Var (Short « v10»)])
                                                           (Let (SOME « v12»)
                                                              (App Opapp [Var (Short «byte_6»); Var (Short «d»)])
                                                              (Let (SOME « v11»)
                                                                 (App Opapp
                                                                    [App Opapp [Var (Short «+»); Var (Short «offset»)];
                                                                     Lit (IntLit 6)])
                                                                 (Let NONE
                                                                    (App Opapp
                                                                       [App Opapp
                                                                          [App Opapp
                                                                             [Var (Long «Word8Array» (Short «update»));
                                                                              Var (Short «bytes»)]; Var (Short « v11»)];
                                                                        Var (Short « v12»)])
                                                                    (Let (SOME « v14»)
                                                                       (App Opapp
                                                                          [Var (Short «byte_7»); Var (Short «d»)])
                                                                       (Let (SOME « v13»)
                                                                          (App Opapp
                                                                             [App Opapp
                                                                                [Var (Short «+»); Var (Short «offset»)];
                                                                              Lit (IntLit 7)])
                                                                          (Let NONE
                                                                             (App Opapp
                                                                                [App Opapp
                                                                                   [App Opapp
                                                                                      [Var
                                                                                         (Long «Word8Array»
                                                                                            (Short «update»));
                                                                                       Var (Short «bytes»)];
                                                                                    Var (Short « v13»)];
                                                                                 Var (Short « v14»)]) (Con NONE [])))))))))))))))))))))))))]
    «write_bytes» -/
def Double_write_bytes_v : v :=
  Recclosure (merge_env DoubleProg_env_9 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) [((mlit "write_bytes"),(mlit "offset"), ast.Fun (mlit "d") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "byte_0")), ast.Var (Short (mlit "d"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit "offset"))], ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.Var (Short (mlit "byte_1")), ast.Var (Short (mlit "d"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 1)]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v4")) (ast.App Opapp [ast.Var (Short (mlit "byte_2")), ast.Var (Short (mlit "d"))]) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 2)]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit " v4"))]) (ast.Let (some (mlit " v6")) (ast.App Opapp [ast.Var (Short (mlit "byte_3")), ast.Var (Short (mlit "d"))]) (ast.Let (some (mlit " v5")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 3)]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v5"))], ast.Var (Short (mlit " v6"))]) (ast.Let (some (mlit " v8")) (ast.App Opapp [ast.Var (Short (mlit "byte_4")), ast.Var (Short (mlit "d"))]) (ast.Let (some (mlit " v7")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 4)]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v7"))], ast.Var (Short (mlit " v8"))]) (ast.Let (some (mlit " v10")) (ast.App Opapp [ast.Var (Short (mlit "byte_5")), ast.Var (Short (mlit "d"))]) (ast.Let (some (mlit " v9")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 5)]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v9"))], ast.Var (Short (mlit " v10"))]) (ast.Let (some (mlit " v12")) (ast.App Opapp [ast.Var (Short (mlit "byte_6")), ast.Var (Short (mlit "d"))]) (ast.Let (some (mlit " v11")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 6)]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v11"))], ast.Var (Short (mlit " v12"))]) (ast.Let (some (mlit " v14")) (ast.App Opapp [ast.Var (Short (mlit "byte_7")), ast.Var (Short (mlit "d"))]) (ast.Let (some (mlit " v13")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "offset"))], ast.Lit (ast.IntLit 7)]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v13"))], ast.Var (Short (mlit " v14"))]) (ast.Con none [])))))))))))))))))))))))))] (mlit "write_bytes")
/- HOL4: DoubleProg_env_10 = write «write_bytes» Double_write_bytes_v DoubleProg_env_9 -/
def DoubleProg_env_10 : sem_env v :=
  write (mlit "write_bytes") Double_write_bytes_v DoubleProg_env_9
/- HOL4: preparestring_v =
  Closure (merge_env DoubleProg_env_10 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) «v2»
    (App Opapp
       [App Opapp
          [Var (Long «String» (Short «translate»));
           Fun «v1»
             (If (App (Test Equal CharT) [Var (Short «v1»); Lit (Char #"~")]) (Lit (Char #"-")) (Var (Short «v1»)))];
        Var (Short «v2»)]) -/
def preparestring_v : v :=
  Closure (merge_env DoubleProg_env_10 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))) (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "String") (Short (mlit "translate"))), ast.Fun (mlit "v1") (ast.If (ast.App (ast.Test ast.Equal CharT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Char (HOL.CHR 126))]) (ast.Lit (ast.Char (HOL.CHR 45))) (ast.Var (Short (mlit "v1"))))], ast.Var (Short (mlit "v2"))])
/- HOL4: DoubleProg_env_11 = write «preparestring» preparestring_v DoubleProg_env_10 -/
def DoubleProg_env_11 : sem_env v :=
  write (mlit "preparestring") preparestring_v DoubleProg_env_10
/- HOL4: Double_fromWord_v =
  Closure
    (merge_env empty_env (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))))
    «x» (App (FromTo (WordT W64) Float64T) [Var (Short «x»)]) -/
def Double_fromWord_v : v :=
  Closure (merge_env empty_env (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "x") (ast.App (ast.FromTo (WordT W64) Float64T) [ast.Var (Short (mlit "x"))])
/- HOL4: DoubleProg_env_12 = write «fromWord» Double_fromWord_v empty_env -/
def DoubleProg_env_12 : sem_env v :=
  write (mlit "fromWord") Double_fromWord_v empty_env
/- HOL4: Double_toWord_v =
  Closure
    (merge_env DoubleProg_env_12
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «x»
    (App (FromTo Float64T (WordT W64)) [Var (Short «x»)]) -/
def Double_toWord_v : v :=
  Closure (merge_env DoubleProg_env_12 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "x") (ast.App (ast.FromTo Float64T (WordT W64)) [ast.Var (Short (mlit "x"))])
/- HOL4: DoubleProg_env_13 = write «toWord» Double_toWord_v DoubleProg_env_12 -/
def DoubleProg_env_13 : sem_env v :=
  write (mlit "toWord") Double_toWord_v DoubleProg_env_12
/- HOL4: Double_fromString_v =
  Recclosure
    (merge_env DoubleProg_env_13
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))))
    [(«fromString»,«s»,
      Let (SOME « v0») (App Opapp [Var (Short «preparestring»); Var (Short «s»)])
        (Let NONE (App (FFI «double_fromString») [Var (Short « v0»); Var (Short «bytes»)])
           (Let (SOME «err»)
              (App Opapp [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «bytes»)]; Lit (IntLit 0)])
              (Let (SOME « v1») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
                 (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «=»); Var (Short «err»)]; Var (Short « v1»)])
                    (If (Var (Short « v2»))
                       (Let (SOME « v3») (App Opapp [Var (Short «read_bytes»); Lit (IntLit 1)])
                          (Let (SOME « v4») (App Opapp [Var (Short «fromWord»); Var (Short « v3»)])
                             (Con (SOME (Short «Some»)) [Var (Short « v4»)]))) (Con (SOME (Short «None»)) [])))))))]
    «fromString» -/
def Double_fromString_v : v :=
  Recclosure (merge_env DoubleProg_env_13 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) [((mlit "fromString"),(mlit "s"), ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "preparestring")), ast.Var (Short (mlit "s"))]) (ast.Let none (ast.App (FFI (mlit "double_fromString")) [ast.Var (Short (mlit " v0")), ast.Var (Short (mlit "bytes"))]) (ast.Let (some (mlit "err")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "bytes"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "err"))], ast.Var (Short (mlit " v1"))]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.Var (Short (mlit "read_bytes")), ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v4")) (ast.App Opapp [ast.Var (Short (mlit "fromWord")), ast.Var (Short (mlit " v3"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit " v4"))]))) (ast.Con (some (Short (mlit "None"))) [])))))))] (mlit "fromString")
/- HOL4: DoubleProg_env_14 = write «fromString» Double_fromString_v DoubleProg_env_13 -/
def DoubleProg_env_14 : sem_env v :=
  write (mlit "fromString") Double_fromString_v DoubleProg_env_13
/- HOL4: Double_toString_v =
  Recclosure
    (merge_env DoubleProg_env_14
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))))
    [(«toString»,«d»,
      Let (SOME « v0») (App Opapp [Var (Short «toWord»); Var (Short «d»)])
        (Let NONE (App Opapp [App Opapp [Var (Short «write_bytes»); Lit (IntLit 0)]; Var (Short « v0»)])
           (Let NONE (App (FFI «double_toString») [Lit (StrLit «»); Var (Short «bytes»)])
              (Let (SOME « v2») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
                 (Let (SOME « v1») (App Opapp [Var (Long «Word8Array» (Short «length»)); Var (Short «bytes»)])
                    (Let (SOME «n»)
                       (App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp [Var (Long «Word8Array» (Short «scanEq»)); Lit (IntLit 0)];
                                 Var (Short « v1»)]; Var (Short « v2»)]; Var (Short «bytes»)])
                       (Let (SOME « v3») (App Opapp [Var (Long «Word8Array» (Short «length»)); Var (Short «bytes»)])
                          (Let (SOME « v4»)
                             (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Var (Short « v3»)])
                             (If (Var (Short « v4»))
                                (Let (SOME « v5») (Con (SOME (Short «None»)) [])
                                   (App Opapp [Var (Long «Option» (Short «valOf»)); Var (Short « v5»)]))
                                (App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Long «Word8Array» (Short «substring»)); Var (Short «bytes»)];
                                       Lit (IntLit 0)]; Var (Short «n»)]))))))))))] «toString» -/
def Double_toString_v : v :=
  Recclosure (merge_env DoubleProg_env_14 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) [((mlit "toString"),(mlit "d"), ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "toWord")), ast.Var (Short (mlit "d"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "write_bytes")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v0"))]) (ast.Let none (ast.App (FFI (mlit "double_toString")) [ast.Lit (ast.StrLit (mlit "")), ast.Var (Short (mlit "bytes"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "length"))), ast.Var (Short (mlit "bytes"))]) (ast.Let (some (mlit "n")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "scanEq"))), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit "bytes"))]) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "length"))), ast.Var (Short (mlit "bytes"))]) (ast.Let (some (mlit " v4")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit " v3"))]) (ast.If (ast.Var (Short (mlit " v4"))) (ast.Let (some (mlit " v5")) (ast.Con (some (Short (mlit "None"))) []) (ast.App Opapp [ast.Var (Long (mlit "Option") (Short (mlit "valOf"))), ast.Var (Short (mlit " v5"))])) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "bytes"))], ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "n"))]))))))))))] (mlit "toString")
/- HOL4: DoubleProg_env_15 = write «toString» Double_toString_v DoubleProg_env_14 -/
def DoubleProg_env_15 : sem_env v :=
  write (mlit "toString") Double_toString_v DoubleProg_env_14
/- HOL4: Double_fromInt_v =
  Recclosure
    (merge_env DoubleProg_env_15
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))))
    [(«fromInt»,«n»,
      Let (SOME « v0») (App Opapp [Var (Long «Word64» (Short «fromInt»)); Var (Short «n»)])
        (Let NONE (App Opapp [App Opapp [Var (Short «write_bytes»); Lit (IntLit 0)]; Var (Short « v0»)])
           (Let NONE (App (FFI «double_fromInt») [Lit (StrLit «»); Var (Short «bytes»)])
              (Let (SOME « v1») (App Opapp [Var (Short «read_bytes»); Lit (IntLit 0)])
                 (App Opapp [Var (Short «fromWord»); Var (Short « v1»)])))))] «fromInt» -/
def Double_fromInt_v : v :=
  Recclosure (merge_env DoubleProg_env_15 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) [((mlit "fromInt"),(mlit "n"), ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Long (mlit "Word64") (Short (mlit "fromInt"))), ast.Var (Short (mlit "n"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "write_bytes")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v0"))]) (ast.Let none (ast.App (FFI (mlit "double_fromInt")) [ast.Lit (ast.StrLit (mlit "")), ast.Var (Short (mlit "bytes"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Short (mlit "read_bytes")), ast.Lit (ast.IntLit 0)]) (ast.App Opapp [ast.Var (Short (mlit "fromWord")), ast.Var (Short (mlit " v1"))])))))] (mlit "fromInt")
/- HOL4: DoubleProg_env_16 = write «fromInt» Double_fromInt_v DoubleProg_env_15 -/
def DoubleProg_env_16 : sem_env v :=
  write (mlit "fromInt") Double_fromInt_v DoubleProg_env_15
/- HOL4: Double_toInt_v =
  Recclosure
    (merge_env DoubleProg_env_16
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))))
    [(«toInt»,«d»,
      Let (SOME « v0») (App Opapp [Var (Short «toWord»); Var (Short «d»)])
        (Let NONE (App Opapp [App Opapp [Var (Short «write_bytes»); Lit (IntLit 0)]; Var (Short « v0»)])
           (Let NONE (App (FFI «double_toInt») [Lit (StrLit «»); Var (Short «bytes»)])
              (Let (SOME « v1») (App Opapp [Var (Short «read_bytes»); Lit (IntLit 0)])
                 (App Opapp [Var (Long «Word64» (Short «toIntSigned»)); Var (Short « v1»)])))))] «toInt» -/
def Double_toInt_v : v :=
  Recclosure (merge_env DoubleProg_env_16 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) [((mlit "toInt"),(mlit "d"), ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "toWord")), ast.Var (Short (mlit "d"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "write_bytes")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v0"))]) (ast.Let none (ast.App (FFI (mlit "double_toInt")) [ast.Lit (ast.StrLit (mlit "")), ast.Var (Short (mlit "bytes"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Short (mlit "read_bytes")), ast.Lit (ast.IntLit 0)]) (ast.App Opapp [ast.Var (Long (mlit "Word64") (Short (mlit "toIntSigned"))), ast.Var (Short (mlit " v1"))])))))] (mlit "toInt")
/- HOL4: DoubleProg_env_17 = write «toInt» Double_toInt_v DoubleProg_env_16 -/
def DoubleProg_env_17 : sem_env v :=
  write (mlit "toInt") Double_toInt_v DoubleProg_env_16
/- HOL4: Double_pow_v =
  Recclosure
    (merge_env DoubleProg_env_17
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))))
    [(«pow»,«x»,
      Fun «y»
        (Let (SOME « v0») (App Opapp [Var (Short «toWord»); Var (Short «x»)])
           (Let NONE (App Opapp [App Opapp [Var (Short «write_bytes»); Lit (IntLit 0)]; Var (Short « v0»)])
              (Let (SOME « v1») (App Opapp [Var (Short «toWord»); Var (Short «y»)])
                 (Let NONE (App Opapp [App Opapp [Var (Short «write_bytes»); Lit (IntLit 8)]; Var (Short « v1»)])
                    (Let NONE (App (FFI «double_pow») [Lit (StrLit «»); Var (Short «bytes»)])
                       (Let (SOME « v2») (App Opapp [Var (Short «read_bytes»); Lit (IntLit 0)])
                          (App Opapp [Var (Short «fromWord»); Var (Short « v2»)]))))))))] «pow» -/
def Double_pow_v : v :=
  Recclosure (merge_env DoubleProg_env_17 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) [((mlit "pow"),(mlit "x"), ast.Fun (mlit "y") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "toWord")), ast.Var (Short (mlit "x"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "write_bytes")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Short (mlit "toWord")), ast.Var (Short (mlit "y"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "write_bytes")), ast.Lit (ast.IntLit 8)], ast.Var (Short (mlit " v1"))]) (ast.Let none (ast.App (FFI (mlit "double_pow")) [ast.Lit (ast.StrLit (mlit "")), ast.Var (Short (mlit "bytes"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.Var (Short (mlit "read_bytes")), ast.Lit (ast.IntLit 0)]) (ast.App Opapp [ast.Var (Short (mlit "fromWord")), ast.Var (Short (mlit " v2"))]))))))))] (mlit "pow")
/- HOL4: DoubleProg_env_18 = write «pow» Double_pow_v DoubleProg_env_17 -/
def DoubleProg_env_18 : sem_env v :=
  write (mlit "pow") Double_pow_v DoubleProg_env_17
/- HOL4: Double_ln_v =
  Recclosure
    (merge_env DoubleProg_env_18
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))))
    [(«ln»,«d»,
      Let (SOME « v0») (App Opapp [Var (Short «toWord»); Var (Short «d»)])
        (Let NONE (App Opapp [App Opapp [Var (Short «write_bytes»); Lit (IntLit 0)]; Var (Short « v0»)])
           (Let NONE (App (FFI «double_ln») [Lit (StrLit «»); Var (Short «bytes»)])
              (Let (SOME « v1») (App Opapp [Var (Short «read_bytes»); Lit (IntLit 0)])
                 (App Opapp [Var (Short «fromWord»); Var (Short « v1»)])))))] «ln» -/
def Double_ln_v : v :=
  Recclosure (merge_env DoubleProg_env_18 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) [((mlit "ln"),(mlit "d"), ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "toWord")), ast.Var (Short (mlit "d"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "write_bytes")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v0"))]) (ast.Let none (ast.App (FFI (mlit "double_ln")) [ast.Lit (ast.StrLit (mlit "")), ast.Var (Short (mlit "bytes"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Short (mlit "read_bytes")), ast.Lit (ast.IntLit 0)]) (ast.App Opapp [ast.Var (Short (mlit "fromWord")), ast.Var (Short (mlit " v1"))])))))] (mlit "ln")
/- HOL4: DoubleProg_env_19 = write «ln» Double_ln_v DoubleProg_env_18 -/
def DoubleProg_env_19 : sem_env v :=
  write (mlit "ln") Double_ln_v DoubleProg_env_18
/- HOL4: Double_exp_v =
  Recclosure
    (merge_env DoubleProg_env_19
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))))
    [(«exp»,«d»,
      Let (SOME « v0») (App Opapp [Var (Short «toWord»); Var (Short «d»)])
        (Let NONE (App Opapp [App Opapp [Var (Short «write_bytes»); Lit (IntLit 0)]; Var (Short « v0»)])
           (Let NONE (App (FFI «double_exp») [Lit (StrLit «»); Var (Short «bytes»)])
              (Let (SOME « v1») (App Opapp [Var (Short «read_bytes»); Lit (IntLit 0)])
                 (App Opapp [Var (Short «fromWord»); Var (Short « v1»)])))))] «exp» -/
def Double_exp_v : v :=
  Recclosure (merge_env DoubleProg_env_19 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) [((mlit "exp"),(mlit "d"), ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "toWord")), ast.Var (Short (mlit "d"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "write_bytes")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v0"))]) (ast.Let none (ast.App (FFI (mlit "double_exp")) [ast.Lit (ast.StrLit (mlit "")), ast.Var (Short (mlit "bytes"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Short (mlit "read_bytes")), ast.Lit (ast.IntLit 0)]) (ast.App Opapp [ast.Var (Short (mlit "fromWord")), ast.Var (Short (mlit " v1"))])))))] (mlit "exp")
/- HOL4: DoubleProg_env_20 = write «exp» Double_exp_v DoubleProg_env_19 -/
def DoubleProg_env_20 : sem_env v :=
  write (mlit "exp") Double_exp_v DoubleProg_env_19
/- HOL4: Double_floor_v =
  Recclosure
    (merge_env DoubleProg_env_20
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env))))
    [(«floor»,«d»,
      Let (SOME « v0») (App Opapp [Var (Short «toWord»); Var (Short «d»)])
        (Let NONE (App Opapp [App Opapp [Var (Short «write_bytes»); Lit (IntLit 0)]; Var (Short « v0»)])
           (Let NONE (App (FFI «double_floor») [Lit (StrLit «»); Var (Short «bytes»)])
              (Let (SOME « v1») (App Opapp [Var (Short «read_bytes»); Lit (IntLit 0)])
                 (App Opapp [Var (Short «fromWord»); Var (Short « v1»)])))))] «floor» -/
def Double_floor_v : v :=
  Recclosure (merge_env DoubleProg_env_20 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) [((mlit "floor"),(mlit "d"), ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "toWord")), ast.Var (Short (mlit "d"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "write_bytes")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v0"))]) (ast.Let none (ast.App (FFI (mlit "double_floor")) [ast.Lit (ast.StrLit (mlit "")), ast.Var (Short (mlit "bytes"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Short (mlit "read_bytes")), ast.Lit (ast.IntLit 0)]) (ast.App Opapp [ast.Var (Short (mlit "fromWord")), ast.Var (Short (mlit " v1"))])))))] (mlit "floor")
/- HOL4: DoubleProg_env_21 = write «floor» Double_floor_v DoubleProg_env_20 -/
def DoubleProg_env_21 : sem_env v :=
  write (mlit "floor") Double_floor_v DoubleProg_env_20
/- HOL4: Double_fma_v =
  Closure
    (merge_env DoubleProg_env_21
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «x»
    (Fun «y» (Fun «z» (App (Arith FMA Float64T) [Var (Short «z»); Var (Short «x»); Var (Short «y»)]))) -/
def Double_fma_v : v :=
  Closure (merge_env DoubleProg_env_21 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "z") (ast.App (ast.Arith FMA Float64T) [ast.Var (Short (mlit "z")), ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))])))
/- HOL4: DoubleProg_env_22 = write «fma» Double_fma_v DoubleProg_env_21 -/
def DoubleProg_env_22 : sem_env v :=
  write (mlit "fma") Double_fma_v DoubleProg_env_21
/- HOL4: double_plus_v =
  Closure
    (merge_env DoubleProg_env_22
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (Fun «v2» (App (Arith Add Float64T) [Var (Short «v1»); Var (Short «v2»)])) -/
def double_plus_v : v :=
  Closure (merge_env DoubleProg_env_22 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Add Float64T) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: DoubleProg_env_23 = write «+» double_plus_v DoubleProg_env_22 -/
def DoubleProg_env_23 : sem_env v :=
  write (mlit "+") double_plus_v DoubleProg_env_22
/- HOL4: double_minus_v =
  Closure
    (merge_env DoubleProg_env_23
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (Fun «v2» (App (Arith Sub Float64T) [Var (Short «v1»); Var (Short «v2»)])) -/
def double_minus_v : v :=
  Closure (merge_env DoubleProg_env_23 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Sub Float64T) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: DoubleProg_env_24 = write «-» double_minus_v DoubleProg_env_23 -/
def DoubleProg_env_24 : sem_env v :=
  write (mlit "-") double_minus_v DoubleProg_env_23
/- HOL4: double_times_v =
  Closure
    (merge_env DoubleProg_env_24
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (Fun «v2» (App (Arith Mul Float64T) [Var (Short «v1»); Var (Short «v2»)])) -/
def double_times_v : v :=
  Closure (merge_env DoubleProg_env_24 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Mul Float64T) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: DoubleProg_env_25 = write «*» double_times_v DoubleProg_env_24 -/
def DoubleProg_env_25 : sem_env v :=
  write (mlit "*") double_times_v DoubleProg_env_24
/- HOL4: double_div_v =
  Closure
    (merge_env DoubleProg_env_25
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (Fun «v2» (App (Arith (Div RoundDown) Float64T) [Var (Short «v1»); Var (Short «v2»)])) -/
def double_div_v : v :=
  Closure (merge_env DoubleProg_env_25 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith (ast.Div RoundDown) Float64T) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: DoubleProg_env_26 = write «/» double_div_v DoubleProg_env_25 -/
def DoubleProg_env_26 : sem_env v :=
  write (mlit "/") double_div_v DoubleProg_env_25
/- HOL4: double_lt_v =
  Closure
    (merge_env DoubleProg_env_26
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (Fun «v2» (App (Test (Compare Lt) Float64T) [Var (Short «v1»); Var (Short «v2»)])) -/
def double_lt_v : v :=
  Closure (merge_env DoubleProg_env_26 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Lt) Float64T) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: DoubleProg_env_27 = write «<» double_lt_v DoubleProg_env_26 -/
def DoubleProg_env_27 : sem_env v :=
  write (mlit "<") double_lt_v DoubleProg_env_26
/- HOL4: double_le_v =
  Closure
    (merge_env DoubleProg_env_27
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (Fun «v2» (App (Test (Compare Leq) Float64T) [Var (Short «v1»); Var (Short «v2»)])) -/
def double_le_v : v :=
  Closure (merge_env DoubleProg_env_27 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Leq) Float64T) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: DoubleProg_env_28 = write «<=» double_le_v DoubleProg_env_27 -/
def DoubleProg_env_28 : sem_env v :=
  write (mlit "<=") double_le_v DoubleProg_env_27
/- HOL4: double_gt_v =
  Closure
    (merge_env DoubleProg_env_28
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (Fun «v2» (App (Test (Compare Gt) Float64T) [Var (Short «v1»); Var (Short «v2»)])) -/
def double_gt_v : v :=
  Closure (merge_env DoubleProg_env_28 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Gt) Float64T) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: DoubleProg_env_29 = write «>» double_gt_v DoubleProg_env_28 -/
def DoubleProg_env_29 : sem_env v :=
  write (mlit ">") double_gt_v DoubleProg_env_28
/- HOL4: double_ge_v =
  Closure
    (merge_env DoubleProg_env_29
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (Fun «v2» (App (Test (Compare Geq) Float64T) [Var (Short «v1»); Var (Short «v2»)])) -/
def double_ge_v : v :=
  Closure (merge_env DoubleProg_env_29 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test (ast.Compare ast.Geq) Float64T) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: DoubleProg_env_30 = write «>=» double_ge_v DoubleProg_env_29 -/
def DoubleProg_env_30 : sem_env v :=
  write (mlit ">=") double_ge_v DoubleProg_env_29
/- HOL4: double_eq_v =
  Closure
    (merge_env DoubleProg_env_30
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (Fun «v2» (App (Test Equal Float64T) [Var (Short «v1»); Var (Short «v2»)])) -/
def double_eq_v : v :=
  Closure (merge_env DoubleProg_env_30 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Test ast.Equal Float64T) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: DoubleProg_env_31 = write «=» double_eq_v DoubleProg_env_30 -/
def DoubleProg_env_31 : sem_env v :=
  write (mlit "=") double_eq_v DoubleProg_env_30
/- HOL4: double_abs_v =
  Closure
    (merge_env DoubleProg_env_31
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (App (Arith Absolute Float64T) [Var (Short «v1»)]) -/
def double_abs_v : v :=
  Closure (merge_env DoubleProg_env_31 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.App (ast.Arith Absolute Float64T) [ast.Var (Short (mlit "v1"))])
/- HOL4: DoubleProg_env_32 = write «abs» double_abs_v DoubleProg_env_31 -/
def DoubleProg_env_32 : sem_env v :=
  write (mlit "abs") double_abs_v DoubleProg_env_31
/- HOL4: double_sqrt_v =
  Closure
    (merge_env DoubleProg_env_32
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (App (Arith Sqrt Float64T) [Var (Short «v1»)]) -/
def double_sqrt_v : v :=
  Closure (merge_env DoubleProg_env_32 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.App (ast.Arith Sqrt Float64T) [ast.Var (Short (mlit "v1"))])
/- HOL4: DoubleProg_env_33 = write «sqrt» double_sqrt_v DoubleProg_env_32 -/
def DoubleProg_env_33 : sem_env v :=
  write (mlit "sqrt") double_sqrt_v DoubleProg_env_32
/- HOL4: double_uminus_v =
  Closure
    (merge_env DoubleProg_env_33
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (App (Arith Neg Float64T) [Var (Short «v1»)]) -/
def double_uminus_v : v :=
  Closure (merge_env DoubleProg_env_33 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.App (ast.Arith ast.Neg Float64T) [ast.Var (Short (mlit "v1"))])
/- HOL4: DoubleProg_env_34 = write «~» double_uminus_v DoubleProg_env_33 -/
def DoubleProg_env_34 : sem_env v :=
  write (mlit "~") double_uminus_v DoubleProg_env_33
/- HOL4: significand_v =
  Closure
    (merge_env DoubleProg_env_34
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (App (Arith And (WordT W64)) [App (FromTo Float64T (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0xFFFFFFFFFFFFFw)]) -/
def significand_v : v :=
  Closure (merge_env DoubleProg_env_34 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.App (ast.Arith ast.And (WordT W64)) [ast.App (ast.FromTo Float64T (WordT W64)) [ast.Var (Short (mlit "v1"))], ast.Lit (ast.Word64 (n2w 0xFFFFFFFFFFFFF))])
/- HOL4: DoubleProg_env_35 = write «significand» significand_v DoubleProg_env_34 -/
def DoubleProg_env_35 : sem_env v :=
  write (mlit "significand") significand_v DoubleProg_env_34
/- HOL4: exponent_v =
  Closure
    (merge_env DoubleProg_env_35
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (App (Arith And (WordT W64))
       [App (Arith (Shift Lsr) (WordT W64)) [App (FromTo Float64T (WordT W64)) [Var (Short «v1»)]; Lit (Word64 52w)];
        Lit (Word64 2047w)]) -/
def exponent_v : v :=
  Closure (merge_env DoubleProg_env_35 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.App (ast.Arith ast.And (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.FromTo Float64T (WordT W64)) [ast.Var (Short (mlit "v1"))], ast.Lit (ast.Word64 (n2w 52))], ast.Lit (ast.Word64 (n2w 2047))])
/- HOL4: DoubleProg_env_36 = write «exponent» exponent_v DoubleProg_env_35 -/
def DoubleProg_env_36 : sem_env v :=
  write (mlit "exponent") exponent_v DoubleProg_env_35
/- HOL4: sign_v =
  Closure
    (merge_env DoubleProg_env_36
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (App (Arith And (WordT W64))
       [App (Arith (Shift Lsr) (WordT W64)) [App (FromTo Float64T (WordT W64)) [Var (Short «v1»)]; Lit (Word64 63w)];
        Lit (Word64 1w)]) -/
def sign_v : v :=
  Closure (merge_env DoubleProg_env_36 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.App (ast.Arith ast.And (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsr) (WordT W64)) [ast.App (ast.FromTo Float64T (WordT W64)) [ast.Var (Short (mlit "v1"))], ast.Lit (ast.Word64 (n2w 63))], ast.Lit (ast.Word64 (n2w 1))])
/- HOL4: DoubleProg_env_37 = write «sign» sign_v DoubleProg_env_36 -/
def DoubleProg_env_37 : sem_env v :=
  write (mlit "sign") sign_v DoubleProg_env_36
/- HOL4: construct_v =
  Closure
    (merge_env DoubleProg_env_37
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v3»
    (Fun «v1»
       (Fun «v2»
          (App (FromTo (WordT W64) Float64T)
             [App (Arith Or (WordT W64))
                [App (Arith (Shift Lsl) (WordT W64))
                   [App (Arith And (WordT W64)) [Var (Short «v3»); Lit (Word64 1w)]; Lit (Word64 63w)];
                 App (Arith Or (WordT W64))
                   [App (Arith (Shift Lsl) (WordT W64))
                      [App (Arith And (WordT W64)) [Var (Short «v1»); Lit (Word64 2047w)]; Lit (Word64 52w)];
                    App (Arith And (WordT W64)) [Var (Short «v2»); Lit (Word64 0xFFFFFFFFFFFFFw)]]]]))) -/
def construct_v : v :=
  Closure (merge_env DoubleProg_env_37 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v3") (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.FromTo (WordT W64) Float64T) [ast.App (ast.Arith ast.Or (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith ast.And (WordT W64)) [ast.Var (Short (mlit "v3")), ast.Lit (ast.Word64 (n2w 1))], ast.Lit (ast.Word64 (n2w 63))], ast.App (ast.Arith ast.Or (WordT W64)) [ast.App (ast.Arith (ast.Shift Lsl) (WordT W64)) [ast.App (ast.Arith ast.And (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 2047))], ast.Lit (ast.Word64 (n2w 52))], ast.App (ast.Arith ast.And (WordT W64)) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Word64 (n2w 0xFFFFFFFFFFFFF))]]]])))
/- HOL4: DoubleProg_env_38 = write «construct» construct_v DoubleProg_env_37 -/
def DoubleProg_env_38 : sem_env v :=
  write (mlit "construct") construct_v DoubleProg_env_37
/- HOL4: fnext_hi_v =
  Closure
    (merge_env DoubleProg_env_38
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (App (FromTo (WordT W64) Float64T)
       [App (Arith Add (WordT W64)) [App (FromTo Float64T (WordT W64)) [Var (Short «v1»)]; Lit (Word64 1w)]]) -/
def fnext_hi_v : v :=
  Closure (merge_env DoubleProg_env_38 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.App (ast.FromTo (WordT W64) Float64T) [ast.App (ast.Arith ast.Add (WordT W64)) [ast.App (ast.FromTo Float64T (WordT W64)) [ast.Var (Short (mlit "v1"))], ast.Lit (ast.Word64 (n2w 1))]])
/- HOL4: DoubleProg_env_39 = write «fnext_hi» fnext_hi_v DoubleProg_env_38 -/
def DoubleProg_env_39 : sem_env v :=
  write (mlit "fnext_hi") fnext_hi_v DoubleProg_env_38
/- HOL4: fnext_lo_v =
  Closure
    (merge_env DoubleProg_env_39
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (App (FromTo (WordT W64) Float64T)
       [App (Arith Sub (WordT W64)) [App (FromTo Float64T (WordT W64)) [Var (Short «v1»)]; Lit (Word64 1w)]]) -/
def fnext_lo_v : v :=
  Closure (merge_env DoubleProg_env_39 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.App (ast.FromTo (WordT W64) Float64T) [ast.App (ast.Arith ast.Sub (WordT W64)) [ast.App (ast.FromTo Float64T (WordT W64)) [ast.Var (Short (mlit "v1"))], ast.Lit (ast.Word64 (n2w 1))]])
/- HOL4: DoubleProg_env_40 = write «fnext_lo» fnext_lo_v DoubleProg_env_39 -/
def DoubleProg_env_40 : sem_env v :=
  write (mlit "fnext_lo") fnext_lo_v DoubleProg_env_39
/- HOL4: float_is_finite_v =
  Closure
    (merge_env DoubleProg_env_40
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (App (Arith Not BoolT)
       [App (Test Equal (WordT W64)) [App Opapp [Var (Short «exponent»); Var (Short «v1»)]; Lit (Word64 2047w)]]) -/
def float_is_finite_v : v :=
  Closure (merge_env DoubleProg_env_40 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.App (ast.Arith ast.Not BoolT) [ast.App (ast.Test ast.Equal (WordT W64)) [ast.App Opapp [ast.Var (Short (mlit "exponent")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.Word64 (n2w 2047))]])
/- HOL4: DoubleProg_env_41 = write «float_is_finite» float_is_finite_v DoubleProg_env_40 -/
def DoubleProg_env_41 : sem_env v :=
  write (mlit "float_is_finite") float_is_finite_v DoubleProg_env_40
/- HOL4: float_is_zero_v =
  Closure
    (merge_env DoubleProg_env_41
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v1»
    (Log Andalso (App (Test Equal (WordT W64)) [App Opapp [Var (Short «exponent»); Var (Short «v1»)]; Lit (Word64 0w)])
       (App (Test Equal (WordT W64)) [App Opapp [Var (Short «significand»); Var (Short «v1»)]; Lit (Word64 0w)])) -/
def float_is_zero_v : v :=
  Closure (merge_env DoubleProg_env_41 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v1") (ast.Log Andalso (ast.App (ast.Test ast.Equal (WordT W64)) [ast.App Opapp [ast.Var (Short (mlit "exponent")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.Word64 (n2w 0))]) (ast.App (ast.Test ast.Equal (WordT W64)) [ast.App Opapp [ast.Var (Short (mlit "significand")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.Word64 (n2w 0))]))
/- HOL4: DoubleProg_env_42 = write «float_is_zero» float_is_zero_v DoubleProg_env_41 -/
def DoubleProg_env_42 : sem_env v :=
  write (mlit "float_is_zero") float_is_zero_v DoubleProg_env_41
/- HOL4: DoubleProg_env_43 = write «flt_max» flt_max_v DoubleProg_env_42 -/
def DoubleProg_env_43 : sem_env v :=
  write (mlit "flt_max") flt_max_v DoubleProg_env_42
/- HOL4: DoubleProg_env_44 = write «maxulp» maxulp_v DoubleProg_env_43 -/
def DoubleProg_env_44 : sem_env v :=
  write (mlit "maxulp") maxulp_v DoubleProg_env_43
/- HOL4: DoubleProg_env_45 = write «twicemaxulp» twicemaxulp_v DoubleProg_env_44 -/
def DoubleProg_env_45 : sem_env v :=
  write (mlit "twicemaxulp") twicemaxulp_v DoubleProg_env_44
/- HOL4: ffloat_ulp_v =
  Closure
    (merge_env DoubleProg_env_45
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «v2»
    (Let (SOME «v1») (App (Arith Absolute Float64T) [Var (Short «v2»)])
       (If (App Opapp [Var (Short «float_is_finite»); Var (Short «v1»)])
          (If (App Equality [Var (Short «v1»); Var (Short «flt_max»)]) (Var (Short «maxulp»))
             (App (Arith Sub Float64T) [App Opapp [Var (Short «fnext_hi»); Var (Short «v1»)]; Var (Short «v1»)]))
          (Var (Short «twicemaxulp»)))) -/
def ffloat_ulp_v : v :=
  Closure (merge_env DoubleProg_env_45 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App (ast.Arith Absolute Float64T) [ast.Var (Short (mlit "v2"))]) (ast.If (ast.App Opapp [ast.Var (Short (mlit "float_is_finite")), ast.Var (Short (mlit "v1"))]) (ast.If (ast.App Equality [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "flt_max"))]) (ast.Var (Short (mlit "maxulp"))) (ast.App (ast.Arith ast.Sub Float64T) [ast.App Opapp [ast.Var (Short (mlit "fnext_hi")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v1"))])) (ast.Var (Short (mlit "twicemaxulp")))))
/- HOL4: DoubleProg_env_46 = write «ffloat_ulp» ffloat_ulp_v DoubleProg_env_45 -/
def DoubleProg_env_46 : sem_env v :=
  write (mlit "ffloat_ulp") ffloat_ulp_v DoubleProg_env_45
/- HOL4: DoubleProg_env_47 = write «posinf64» posinf64_v DoubleProg_env_46 -/
def DoubleProg_env_47 : sem_env v :=
  write (mlit "posinf64") posinf64_v DoubleProg_env_46
/- HOL4: DoubleProg_env_48 = write «neginf64» neginf64_v DoubleProg_env_47 -/
def DoubleProg_env_48 : sem_env v :=
  write (mlit "neginf64") neginf64_v DoubleProg_env_47
/- HOL4: DoubleProg_env_49 = write «posmin64» posmin64_v DoubleProg_env_48 -/
def DoubleProg_env_49 : sem_env v :=
  write (mlit "posmin64") posmin64_v DoubleProg_env_48
/- HOL4: DoubleProg_env_50 = write «poszero64» poszero64_v DoubleProg_env_49 -/
def DoubleProg_env_50 : sem_env v :=
  write (mlit "poszero64") poszero64_v DoubleProg_env_49
/- HOL4: Double_pp_double_v =
  Closure
    (merge_env DoubleProg_env_50
       (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) «x»
    (App Opapp [Var (Long «PrettyPrinter» (Short «token»)); App Opapp [Var (Short «toString»); Var (Short «x»)]]) -/
def Double_pp_double_v : v :=
  Closure (merge_env DoubleProg_env_50 (merge_env DoubleProg_env_11 (merge_env empty_env (merge_env CommandLineProg_env_6 init_env)))) (mlit "x") (ast.App Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "token"))), ast.App Opapp [ast.Var (Short (mlit "toString")), ast.Var (Short (mlit "x"))]])
/- HOL4: DoubleProg_env_51 = write «pp_double» Double_pp_double_v DoubleProg_env_50 -/
def DoubleProg_env_51 : sem_env v :=
  write (mlit "pp_double") Double_pp_double_v DoubleProg_env_50
/- HOL4: DoubleProg_env_52 = merge_env DoubleProg_env_51 empty_env -/
def DoubleProg_env_52 : sem_env v :=
  merge_env DoubleProg_env_51 empty_env
/- HOL4: DoubleProg_env_53 = write_mod «Double» DoubleProg_env_52 CommandLineProg_env_6 -/
def DoubleProg_env_53 : sem_env v :=
  write_mod (mlit "Double") DoubleProg_env_52 CommandLineProg_env_6
/- HOL4: ∀ffi po.
    DoubleProg_st (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 13;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := empty_1_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def DoubleProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [W8array [(n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0)]], next_type_stamp := 13, next_exn_stamp := 5, ptr_eq_oracle := empty_1_po x.2}
/- HOL4: ∀ffi po.
    DoubleProg_st_0 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 13;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := flt_max_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def DoubleProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [W8array [(n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0)]], next_type_stamp := 13, next_exn_stamp := 5, ptr_eq_oracle := flt_max_po x.2}
/- HOL4: ∀ffi po.
    DoubleProg_st_1 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 13;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := maxulp_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def DoubleProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [W8array [(n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0)]], next_type_stamp := 13, next_exn_stamp := 5, ptr_eq_oracle := maxulp_po x.2}
/- HOL4: ∀ffi po.
    DoubleProg_st_2 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 13;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := twicemaxulp_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def DoubleProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [W8array [(n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0)]], next_type_stamp := 13, next_exn_stamp := 5, ptr_eq_oracle := twicemaxulp_po x.2}
/- HOL4: ∀ffi po.
    DoubleProg_st_3 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 13;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := posinf64_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def DoubleProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [W8array [(n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0)]], next_type_stamp := 13, next_exn_stamp := 5, ptr_eq_oracle := posinf64_po x.2}
/- HOL4: ∀ffi po.
    DoubleProg_st_4 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 13;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := neginf64_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def DoubleProg_st_4 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [W8array [(n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0)]], next_type_stamp := 13, next_exn_stamp := 5, ptr_eq_oracle := neginf64_po x.2}
/- HOL4: ∀ffi po.
    DoubleProg_st_5 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 13;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := posmin64_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def DoubleProg_st_5 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [W8array [(n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0)]], next_type_stamp := 13, next_exn_stamp := 5, ptr_eq_oracle := posmin64_po x.2}
/- HOL4: ∀ffi po.
    DoubleProg_st_6 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 13;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := poszero64_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def DoubleProg_st_6 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [W8array [(n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0), (n2w 0)]], next_type_stamp := 13, next_exn_stamp := 5, ptr_eq_oracle := poszero64_po x.2}

private structure TemporaryCode where
  temp_twicemaxulp_code : ast.exp
  temp_significand_code : ast.exp
  temp_sign_code : ast.exp
  temp_preparestring_code : ast.exp
  temp_poszero64_code : ast.exp
  temp_posmin64_code : ast.exp
  temp_posinf64_code : ast.exp
  temp_neginf64_code : ast.exp
  temp_maxulp_code : ast.exp
  temp_is_0_byte_code : ast.exp
  temp_fnext_lo_code : ast.exp
  temp_fnext_hi_code : ast.exp
  temp_flt_max_code : ast.exp
  temp_float_is_zero_code : ast.exp
  temp_float_is_finite_code : ast.exp
  temp_ffloat_ulp_code : ast.exp
  temp_exponent_code : ast.exp
  temp_double_uminus_code : ast.exp
  temp_double_times_code : ast.exp
  temp_double_sqrt_code : ast.exp
  temp_double_plus_code : ast.exp
  temp_double_minus_code : ast.exp
  temp_double_lt_code : ast.exp
  temp_double_le_code : ast.exp
  temp_double_gt_code : ast.exp
  temp_double_ge_code : ast.exp
  temp_double_eq_code : ast.exp
  temp_double_div_code : ast.exp
  temp_double_abs_code : ast.exp
  temp_construct_code : ast.exp
  temp_byte_7_code : ast.exp
  temp_byte_6_code : ast.exp
  temp_byte_5_code : ast.exp
  temp_byte_4_code : ast.exp
  temp_byte_3_code : ast.exp
  temp_byte_2_code : ast.exp
  temp_byte_1_code : ast.exp
  temp_byte_0_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: DoubleProg$@temp____twicemaxulp_code____ : exp -/
def temp_twicemaxulp_code : ast.exp := temporaryCode.temp_twicemaxulp_code
/- HOL4: DoubleProg$@temp____significand_code____ : exp -/
def temp_significand_code : ast.exp := temporaryCode.temp_significand_code
/- HOL4: DoubleProg$@temp____sign_code____ : exp -/
def temp_sign_code : ast.exp := temporaryCode.temp_sign_code
/- HOL4: DoubleProg$@temp____preparestring_code____ : exp -/
def temp_preparestring_code : ast.exp := temporaryCode.temp_preparestring_code
/- HOL4: DoubleProg$@temp____poszero64_code____ : exp -/
def temp_poszero64_code : ast.exp := temporaryCode.temp_poszero64_code
/- HOL4: DoubleProg$@temp____posmin64_code____ : exp -/
def temp_posmin64_code : ast.exp := temporaryCode.temp_posmin64_code
/- HOL4: DoubleProg$@temp____posinf64_code____ : exp -/
def temp_posinf64_code : ast.exp := temporaryCode.temp_posinf64_code
/- HOL4: DoubleProg$@temp____neginf64_code____ : exp -/
def temp_neginf64_code : ast.exp := temporaryCode.temp_neginf64_code
/- HOL4: DoubleProg$@temp____maxulp_code____ : exp -/
def temp_maxulp_code : ast.exp := temporaryCode.temp_maxulp_code
/- HOL4: DoubleProg$@temp____is_0_byte_code____ : exp -/
def temp_is_0_byte_code : ast.exp := temporaryCode.temp_is_0_byte_code
/- HOL4: DoubleProg$@temp____fnext_lo_code____ : exp -/
def temp_fnext_lo_code : ast.exp := temporaryCode.temp_fnext_lo_code
/- HOL4: DoubleProg$@temp____fnext_hi_code____ : exp -/
def temp_fnext_hi_code : ast.exp := temporaryCode.temp_fnext_hi_code
/- HOL4: DoubleProg$@temp____flt_max_code____ : exp -/
def temp_flt_max_code : ast.exp := temporaryCode.temp_flt_max_code
/- HOL4: DoubleProg$@temp____float_is_zero_code____ : exp -/
def temp_float_is_zero_code : ast.exp := temporaryCode.temp_float_is_zero_code
/- HOL4: DoubleProg$@temp____float_is_finite_code____ : exp -/
def temp_float_is_finite_code : ast.exp := temporaryCode.temp_float_is_finite_code
/- HOL4: DoubleProg$@temp____ffloat_ulp_code____ : exp -/
def temp_ffloat_ulp_code : ast.exp := temporaryCode.temp_ffloat_ulp_code
/- HOL4: DoubleProg$@temp____exponent_code____ : exp -/
def temp_exponent_code : ast.exp := temporaryCode.temp_exponent_code
/- HOL4: DoubleProg$@temp____double_uminus_code____ : exp -/
def temp_double_uminus_code : ast.exp := temporaryCode.temp_double_uminus_code
/- HOL4: DoubleProg$@temp____double_times_code____ : exp -/
def temp_double_times_code : ast.exp := temporaryCode.temp_double_times_code
/- HOL4: DoubleProg$@temp____double_sqrt_code____ : exp -/
def temp_double_sqrt_code : ast.exp := temporaryCode.temp_double_sqrt_code
/- HOL4: DoubleProg$@temp____double_plus_code____ : exp -/
def temp_double_plus_code : ast.exp := temporaryCode.temp_double_plus_code
/- HOL4: DoubleProg$@temp____double_minus_code____ : exp -/
def temp_double_minus_code : ast.exp := temporaryCode.temp_double_minus_code
/- HOL4: DoubleProg$@temp____double_lt_code____ : exp -/
def temp_double_lt_code : ast.exp := temporaryCode.temp_double_lt_code
/- HOL4: DoubleProg$@temp____double_le_code____ : exp -/
def temp_double_le_code : ast.exp := temporaryCode.temp_double_le_code
/- HOL4: DoubleProg$@temp____double_gt_code____ : exp -/
def temp_double_gt_code : ast.exp := temporaryCode.temp_double_gt_code
/- HOL4: DoubleProg$@temp____double_ge_code____ : exp -/
def temp_double_ge_code : ast.exp := temporaryCode.temp_double_ge_code
/- HOL4: DoubleProg$@temp____double_eq_code____ : exp -/
def temp_double_eq_code : ast.exp := temporaryCode.temp_double_eq_code
/- HOL4: DoubleProg$@temp____double_div_code____ : exp -/
def temp_double_div_code : ast.exp := temporaryCode.temp_double_div_code
/- HOL4: DoubleProg$@temp____double_abs_code____ : exp -/
def temp_double_abs_code : ast.exp := temporaryCode.temp_double_abs_code
/- HOL4: DoubleProg$@temp____construct_code____ : exp -/
def temp_construct_code : ast.exp := temporaryCode.temp_construct_code
/- HOL4: DoubleProg$@temp____byte_7_code____ : exp -/
def temp_byte_7_code : ast.exp := temporaryCode.temp_byte_7_code
/- HOL4: DoubleProg$@temp____byte_6_code____ : exp -/
def temp_byte_6_code : ast.exp := temporaryCode.temp_byte_6_code
/- HOL4: DoubleProg$@temp____byte_5_code____ : exp -/
def temp_byte_5_code : ast.exp := temporaryCode.temp_byte_5_code
/- HOL4: DoubleProg$@temp____byte_4_code____ : exp -/
def temp_byte_4_code : ast.exp := temporaryCode.temp_byte_4_code
/- HOL4: DoubleProg$@temp____byte_3_code____ : exp -/
def temp_byte_3_code : ast.exp := temporaryCode.temp_byte_3_code
/- HOL4: DoubleProg$@temp____byte_2_code____ : exp -/
def temp_byte_2_code : ast.exp := temporaryCode.temp_byte_2_code
/- HOL4: DoubleProg$@temp____byte_1_code____ : exp -/
def temp_byte_1_code : ast.exp := temporaryCode.temp_byte_1_code
/- HOL4: DoubleProg$@temp____byte_0_code____ : exp -/
def temp_byte_0_code : ast.exp := temporaryCode.temp_byte_0_code


/- HOL4: significand f = w2w (f.Significand) -/
theorem significand_correct (f : F64) : significand f = w2w f.Significand := by
  have hs := f.Sign.isLt
  have he := f.Exponent.isLt
  have hm := f.Significand.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [significand,float_to_fp64, _root_.Aux.word_concat_fin, word_and, word_lsr, w2w, n2w, w2n,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simp only [Aux.dimindex_fin 1 (by decide), Aux.dimindex_fin 11 (by decide),
    Aux.dimindex_fin 12 (by decide), Aux.dimindex_fin 52 (by decide), Aux.dimindex_64] at *
  rw [show 4503599627370495 % 2^64 = 2^52-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/- HOL4: f.Significand = w2w (significand f) -/
theorem significand_correct' (f : F64) : f.Significand = w2w (significand f) := by
  rw [significand_correct]
  have h := f.Significand.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [w2w,n2w,w2n,BitVec.toNat_ofNat]
  simp only [Aux.dimindex_fin 52 (by decide),Aux.dimindex_64] at *
  omega

/- HOL4: exponent f = w2w f.Exponent -/
theorem exponent_correct (f : F64) : exponent f = w2w f.Exponent := by
  have hs := f.Sign.isLt
  have he := f.Exponent.isLt
  have hm := f.Significand.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [exponent,float_to_fp64, _root_.Aux.word_concat_fin, word_and, word_lsr, w2w, n2w, w2n,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simp only [Aux.dimindex_fin 1 (by decide), Aux.dimindex_fin 11 (by decide),
    Aux.dimindex_fin 12 (by decide), Aux.dimindex_fin 52 (by decide), Aux.dimindex_64] at *
  rw [show 2047 % 2^64 = 2^11-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/- HOL4: f.Exponent = w2w (exponent f) -/
theorem exponent_correct' (f : F64) : f.Exponent = w2w (exponent f) := by
  rw [exponent_correct]
  have h := f.Exponent.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [w2w,n2w,w2n,BitVec.toNat_ofNat]
  simp only [Aux.dimindex_fin 11 (by decide),Aux.dimindex_64] at *
  omega

/- HOL4: sign f = w2w f.Sign -/
theorem sign_correct (f : F64) : sign f = w2w f.Sign := by
  have hs := f.Sign.isLt
  have he := f.Exponent.isLt
  have hm := f.Significand.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [sign,float_to_fp64, _root_.Aux.word_concat_fin, word_and, word_lsr, w2w, n2w, w2n,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simp only [Aux.dimindex_fin 1 (by decide), Aux.dimindex_fin 11 (by decide),
    Aux.dimindex_fin 12 (by decide), Aux.dimindex_fin 52 (by decide), Aux.dimindex_64] at *
  rw [show 1 % 2^64 = 2^1-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/- HOL4: f.Sign = w2w (sign f) -/
theorem sign_correct' (f : F64) : f.Sign = w2w (sign f) := by
  rw [sign_correct]
  have h := f.Sign.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [w2w,n2w,w2n,BitVec.toNat_ofNat]
  simp only [Aux.dimindex_fin 1 (by decide),Aux.dimindex_64] at *
  omega

/- HOL4: ∀w. w2w ((10 -- 0) w) = w2w (w2w w) -/
theorem w2w'_11 :
    ∀ w : word α, (w2w (word_bits 10 0 w) : word γ) = w2w (w2w w : word (Fin 11)) := by
  intro w
  apply BitVec.eq_of_toNat_eq
  simp only [word_bits, BITS, w2w,n2w,w2n,BitVec.toNat_ofNat,Aux.dimindex_fin 11 (by decide),
    Nat.pow_zero,Nat.div_one]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) w.isLt)]

/- HOL4: ∀w. w2w ((51 -- 0) w) = w2w (w2w w) -/
theorem w2w'_52 :
    ∀ w : word α, (w2w (word_bits 51 0 w) : word γ) = w2w (w2w w : word (Fin 52)) := by
  intro w
  apply BitVec.eq_of_toNat_eq
  simp only [word_bits, BITS, w2w,n2w,w2n,BitVec.toNat_ofNat,Aux.dimindex_fin 52 (by decide),
    Nat.pow_zero,Nat.div_one]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) w.isLt)]

/- HOL4: ∀w. w2w ((0 -- 0) w) = w2w (w2w w) -/
theorem w2w'_01 :
    ∀ w : word α, (w2w (word_bits 0 0 w) : word γ) = w2w (w2w w : word (Fin 1)) := by
  intro w
  apply BitVec.eq_of_toNat_eq
  simp only [word_bits, BITS, w2w,n2w,w2n,BitVec.toNat_ofNat,Aux.dimindex_fin 1 (by decide),
    Nat.pow_zero,Nat.div_one]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) w.isLt)]

/- HOL4: w2w ((10 -- 0) w) = w2w w -/
theorem w2w_range_11 (w : word64) :
    (w2w (word_bits 10 0 w) : word (Fin 11)) = w2w w := by
  apply BitVec.eq_of_toNat_eq
  simp only [word_bits,BITS,w2w,n2w,w2n,BitVec.toNat_ofNat]
  simp only [Aux.dimindex_fin 11 (by decide),Aux.dimindex_64]
  omega

/- HOL4: w2w ((51 -- 0) w) = w2w w -/
theorem w2w_range_52 (w : word64) :
    (w2w (word_bits 51 0 w) : word (Fin 52)) = w2w w := by
  apply BitVec.eq_of_toNat_eq
  simp only [word_bits,BITS,w2w,n2w,w2n,BitVec.toNat_ofNat]
  simp only [Aux.dimindex_fin 52 (by decide),Aux.dimindex_64]
  omega

/- HOL4: w2w ((0 -- 0) w) = w2w w -/
theorem w2w_range_01 (w : word64) :
    (w2w (word_bits 0 0 w) : word (Fin 1)) = w2w w := by
  apply BitVec.eq_of_toNat_eq
  simp only [word_bits,BITS,w2w,n2w,w2n,BitVec.toNat_ofNat]
  simp only [Aux.dimindex_fin 1 (by decide),Aux.dimindex_64]
  omega

/- HOL4: construct sig exp sgf = <|
    Sign := w2w sig;
    Exponent := w2w exp;
    Significand := w2w sgf
  |> -/
theorem construct_correct (sig exp sgf : word64) :
    construct sig exp sgf = { Sign := w2w sig, Exponent := w2w exp, Significand := w2w sgf } := by
  have join (m n k : Nat) (hn : n < 2^k) :
      (m <<< k ||| n) = 2^k * m + n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_mul_add _ hn _]
    by_cases h : i < k
    · simp [h,Nat.not_le_of_lt h]
    · have he : n < 2^i := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))
      simp [h,Nat.le_of_not_gt h,Nat.testBit_lt_two_pow he]
  let f : F64 := ⟨w2w sig,w2w exp,w2w sgf⟩
  suffices word_or (word_or (word_lsl (word_and sig (n2w 1)) 63)
      (word_lsl (word_and exp (n2w 2047)) 52)) (word_and sgf (n2w 0xFFFFFFFFFFFFF)) =
      float_to_fp64 f by
    unfold construct
    rw [this]
    exact Aux.M5PartA.floatRound _
  apply BitVec.eq_of_toNat_eq
  simp only [f,float_to_fp64,_root_.Aux.word_concat_fin,word_and,word_or,word_lsl,n2w,w2n,w2w,
    BitVec.toNat_or,BitVec.toNat_and,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat]
  simp only [Aux.dimindex_fin 1 (by decide),Aux.dimindex_fin 11 (by decide),
    Aux.dimindex_fin 12 (by decide),Aux.dimindex_fin 52 (by decide), Aux.dimindex_64]
  rw [show 1 % 2^64 = 2^1-1 from rfl,show 2047 % 2^64 = 2^11-1 from rfl,
    show 0xFFFFFFFFFFFFF % 2^64 = 2^52-1 from rfl]
  simp only [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show sig.toNat % 2^1 * 2^63 < 2^64 by omega),
      Nat.mod_eq_of_lt (show exp.toNat % 2^11 * 2^52 < 2^64 by omega)]
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, join _ _ 63 (by rw [Nat.shiftLeft_eq]; omega)]
  rw [show 2^63 * (sig.toNat % 2^1) + ((exp.toNat % 2^11) <<< 52) =
      (sig.toNat % 2^1 * 2^11 + exp.toNat % 2^11) <<< 52 by simp only [Nat.shiftLeft_eq]; omega]
  rw [join _ _ 52 (by omega)]
  omega

/- HOL4: <| Sign := sig; Exponent := exp; Significand := sgf |> =
  construct (w2w sig) (w2w exp) (w2w sgf) -/
theorem construct_correct' (sig : word1) (exp : word (Fin 11)) (sgf : word (Fin 52)) :
    ({ Sign := sig, Exponent := exp, Significand := sgf } : F64) =
      construct (w2w sig) (w2w exp) (w2w sgf) := by
  rw [construct_correct]
  have hs := sig.isLt
  have he := exp.isLt
  have hm := sgf.isLt
  simp only [float.mk.injEq, ← BitVec.toNat_inj,w2w,n2w,w2n,BitVec.toNat_ofNat]
  simp only [Aux.dimindex_fin 1 (by decide), Aux.dimindex_fin 11 (by decide),
    Aux.dimindex_fin 12 (by decide), Aux.dimindex_fin 52 (by decide), Aux.dimindex_64] at *
  omega

/- HOL4: float_is_finite f ⇔ exponent f ≠ 0x7FFw -/
theorem float_is_finite_characterisation (f : F64) :
    float_is_finite f ↔ exponent f ≠ 0x7FF := by
  rw [exponent_correct]
  have he := f.Exponent.isLt
  have eq : f.Exponent = UINT_MAXw ↔ (w2w f.Exponent : word64) = 0x7FF := by
    change _ ↔ (w2w f.Exponent : word64) = n2w 2047
    simp only [← BitVec.toNat_inj,UINT_MAXw,word_T,UINT_MAX,dimword,w2w,w2n,n2w,
      BitVec.toNat_ofNat,BitVec.toNat_ofNatLT,BitVec.toNat_ofNat]
    simp only [Aux.dimindex_fin 11 (by decide),Aux.dimindex_64] at *
    omega
  unfold float_is_finite float_value_of
  rw [Ne, ← eq]
  by_cases e : f.Exponent = UINT_MAXw
  · rw [if_pos e]
    by_cases g : f.Significand = 0
    · rw [if_pos g]; simp [e]
    · rw [if_neg g]; simp [e]
  · rw [if_neg e]; simp [e]

/- HOL4: float_is_zero f ⇔ exponent f = 0w ∧ significand f = 0w -/
theorem float_is_zero_characterisation (f : F64) :
    float_is_zero f ↔ exponent f = 0 ∧ significand f = 0 := by
  rw [exponent_correct,significand_correct]
  have he := f.Exponent.isLt
  have hm := f.Significand.isLt
  have eq : ((w2w f.Exponent : word64) = 0 ∧ (w2w f.Significand : word64) = 0) ↔
      f.Exponent = 0 ∧ w2n f.Significand = 0 := by
    have z {n : Nat} : (0 : BitVec n).toNat = 0 := rfl
    simp only [← BitVec.toNat_inj,w2w,w2n,n2w,BitVec.toNat_ofNat,z]
    simp only [Aux.dimindex_fin 11 (by decide),Aux.dimindex_fin 52 (by decide),Aux.dimindex_64] at *
    omega
  rw [eq]
  have mx : (UINT_MAXw : word (Fin 11)) ≠ 0 := by
    simp only [ne_eq,← BitVec.toNat_inj,UINT_MAXw,word_T,UINT_MAX,dimword,n2w,
      BitVec.toNat_ofNat,BitVec.toNat_zero,Aux.dimindex_fin 11 (by decide)]
    decide
  unfold float_is_zero float_value_of
  by_cases h : f.Exponent = UINT_MAXw
  · rw [if_pos h]
    have bad : ¬ (f.Exponent = 0 ∧ w2n f.Significand = 0) := fun he => mx (h.symm.trans he.1)
    by_cases hs : f.Significand = 0
    · rw [if_pos hs]; exact iff_of_false id bad
    · rw [if_neg hs]; exact iff_of_false id bad
  rw [if_neg h]
  change float_to_real f = 0 ↔ _
  unfold float_to_real
  split
  · next h => rw [Aux.M6PartC.denormZero, and_iff_right h]
  · next h => simp only [h,false_and,iff_false]; exact Aux.M6PartC.normalNZ _ _ _ _ _

/- HOL4: flt_max = float_top (:52 # 11) -/
theorem flt_max_correct : flt_max = float_top (Fin 52) (Fin 11) := by
  change (⟨n2w 0,n2w 2046,n2w 0xFFFFFFFFFFFFF⟩ : F64) = ⟨n2w 0,UINT_MAXw - n2w 1,UINT_MAXw⟩
  simp only [float.mk.injEq,← BitVec.toNat_inj, UINT_MAXw,word_T,
    UINT_MAX,dimword,n2w,BitVec.toNat_sub, BitVec.toNat_ofNat,BitVec.toNat_zero,BitVec.toNat_one]
  simp only [Aux.dimindex_fin 1 (by decide), Aux.dimindex_fin 11 (by decide),
    Aux.dimindex_fin 12 (by decide), Aux.dimindex_fin 52 (by decide), Aux.dimindex_64]
  decide

/- HOL4: FINITE 𝕌(:α) ∧ FINITE 𝕌(:β) ∧
  w2n w2 + y < 2 ** precision(:β) ⇒
  (w1:α word) @@ (w2:β word) + n2w y = (w1 @@ (w2 + n2w y)) : γ word -/
theorem word_addR_concat (w1 : word α) (w2 : word β) (y : Nat) :
    FINITE (UNIV : set α) ∧ FINITE (UNIV : set β) ∧
    w2n w2 + y < 2 ^ precision β →
    (word_concat w1 w2 : word γ) + n2w y = word_concat w1 (w2 + n2w y) := by
  rintro ⟨ha,hb,h⟩
  exact _root_.Aux.concat_add_low w1 w2 y (_root_.Aux.dimindex_le_sum_right ha hb) h

/- HOL4: (w1 : unit word) @@ ((w2 : 11 word) @@ (w3 : 52 word)):63 word =
  ((w1 @@ w2) : 12 word @@ w3) : word64 -/
theorem fp64_word_concat_assoc (w1 : word1) (w2 : word (Fin 11)) (w3 : word (Fin 52)) :
    (word_concat w1 (word_concat w2 w3 : word (Fin 63)) : word64) =
      word_concat (word_concat w1 w2 : word (Fin 12)) w3 := by
  have hs := w1.isLt
  have he := w2.isLt
  have hm := w3.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [_root_.Aux.word_concat_fin,w2n,n2w,BitVec.toNat_ofNat]
  simp only [Aux.dimindex_fin 1 (by decide), Aux.dimindex_fin 11 (by decide),
    Aux.dimindex_fin 12 (by decide), Aux.dimindex_fin 52 (by decide), Aux.dimindex_64,Aux.dimindex_fin 63 (by decide)] at *
  omega

/- HOL4: float_is_finite f ⇒ next_hi f = fnext_hi f -/
theorem next_hi_fnext_hi (f : F64) : float_is_finite f → next_hi f = fnext_hi f := by
  intro hf
  rw [float_is_finite_characterisation,exponent_correct] at hf
  change (w2w f.Exponent : word64) ≠ n2w 2047 at hf
  simp only [ne_eq,← BitVec.toNat_inj,w2w,n2w,w2n,BitVec.toNat_ofNat] at hf
  have hs := f.Sign.isLt
  have he := f.Exponent.isLt
  have hm := f.Significand.isLt
  unfold fnext_hi
  rw [← Aux.M5PartA.floatRound (next_hi f)]
  apply congrArg fp64_to_float
  apply BitVec.eq_of_toNat_eq
  have one {n : Nat} : (1 : BitVec n).toNat = 1 % 2^n := rfl
  have zero {n : Nat} : (0 : BitVec n).toNat = 0 % 2^n := rfl
  unfold next_hi
  split <;>
    simp only [word_lo,word_T,UINT_MAX,dimword,float_to_fp64,_root_.Aux.word_concat_fin,w2n,n2w,
      BitVec.toNat_ofNat,BitVec.toNat_add,one,zero] at * <;>
    simp only [Aux.dimindex_fin 1 (by decide),Aux.dimindex_fin 11 (by decide),
      Aux.dimindex_fin 12 (by decide),Aux.dimindex_fin 52 (by decide),Aux.dimindex_64] at * <;>
    omega

/- HOL4: float_is_finite f ∧ ¬float_is_zero f ⇒ next_lo f = fnext_lo f -/
theorem next_lo_fnext_lo (f : F64) :
    float_is_finite f ∧ ¬ float_is_zero f → next_lo f = fnext_lo f := by
  rintro ⟨hf,hz⟩
  rw [float_is_zero_characterisation,exponent_correct,significand_correct] at hz
  change ¬ ((w2w f.Exponent : word64) = n2w 0 ∧ (w2w f.Significand : word64) = n2w 0) at hz
  simp only [← BitVec.toNat_inj,w2w,n2w,w2n,BitVec.toNat_ofNat] at hz
  rw [float_is_finite_characterisation,exponent_correct] at hf
  change (w2w f.Exponent : word64) ≠ n2w 2047 at hf
  simp only [ne_eq,← BitVec.toNat_inj,w2w,n2w,w2n,BitVec.toNat_ofNat] at hf
  have hs := f.Sign.isLt
  have he := f.Exponent.isLt
  have hm := f.Significand.isLt
  unfold fnext_lo
  rw [← Aux.M5PartA.floatRound (next_lo f)]
  apply congrArg fp64_to_float
  apply BitVec.eq_of_toNat_eq
  have one {n : Nat} : (1 : BitVec n).toNat = 1 % 2^n := rfl
  have zero {n : Nat} : (0 : BitVec n).toNat = 0 % 2^n := rfl
  unfold next_lo
  split <;>
    simp only [word_lo,word_T,UINT_MAX,dimword,float_to_fp64,_root_.Aux.word_concat_fin,w2n,n2w,
      BitVec.toNat_ofNat,BitVec.toNat_sub,one,zero] at * <;>
    simp only [Aux.dimindex_fin 1 (by decide),Aux.dimindex_fin 11 (by decide),
      Aux.dimindex_fin 12 (by decide),Aux.dimindex_fin 52 (by decide),Aux.dimindex_64] at * <;>
    omega

/- HOL4: f2r maxulp = ulpᶠ (float_top (:52 # 11)) -/
theorem maxulp_correct : f2r maxulp = float_ulp (float_top (Fin 52) (Fin 11)) := by
  unfold f2r float_to_real float_ulp ULP
  have hm : maxulp.Exponent ≠ 0 := by
    simp only [ne_eq,← BitVec.toNat_inj,maxulp,n2w,BitVec.toNat_ofNat,BitVec.toNat_zero,
      Aux.dimindex_fin 11 (by decide)]
    decide
  rw [if_neg hm,Aux.M6PartC.normalRat,Aux.M6PartC.ratTwo,Aux.M6PartC.ratTwo,
    Aux.M6PartC.ratDiv _ _ (Aux.M6PartC.posPow _),Aux.M6PartC.ratInj]
  have z {n : Nat} : (0 : BitVec n).toNat = 0 := rfl
  have o {n : Nat} : (1 : BitVec n).toNat = 1 % 2^n := rfl
  simp only [maxulp,float_top,z,o,← BitVec.toNat_inj,UINT_MAXw,word_T,UINT_MAX,dimword,w2n,n2w,
    BitVec.toNat_ofNat,BitVec.toNat_sub,
    INT_MAX,INT_MIN,Aux.dimindex_fin 1 (by decide),Aux.dimindex_fin 11 (by decide),
    Aux.dimindex_fin 52 (by decide)]
  change ((-1 : Rat)^0 * (2^1994 / 2^1023) * (1 + 0 / 2^52)) = 2^2046 / 2^1075
  grind

/- HOL4: ∀x. 0 ≤ x ⇒ realax$abs x = x -/
theorem ABS_REFL' : ∀ x : real, 0 ≤ x → HOL.abs x = x := by
  intro x h
  exact if_pos h

/- HOL4: (0 ≤ x ⇔ 0 ≤ y) ∧ abs y < abs x ⇒
                    abs (x - y) = abs x - abs y -/
theorem abs_sub_lemma (x y : real) :
    (0 ≤ x ↔ 0 ≤ y) ∧ HOL.abs y < HOL.abs x →
    HOL.abs (x - y) = HOL.abs x - HOL.abs y := by
  rintro ⟨hs,h⟩
  by_cases hx : 0 ≤ x
  · rw [ABS_REFL' _ hx,ABS_REFL' _ (hs.mp hx)] at h ⊢
    exact Aux.M6PartC.absDiffCut x y h
  · have hy : ¬ 0 ≤ y := mt hs.mpr hx
    rw [show HOL.abs x = -x from if_neg hx,show HOL.abs y = -y from if_neg hy] at h ⊢
    have lt := Aux.M6PartC.negLtCut h
    rw [show HOL.abs (x-y) = -(x-y) from if_neg (Aux.M6PartC.diffNegCut lt)]
    apply Aux.M6PartC.cutExt
    intro q
    rw [Aux.M6PartC.negSubCut]
    have neg : -(x-y) = y-x := by
      apply Aux.M6PartC.cutExt
      intro r
      rw [Aux.M6PartC.negCut]
      change (∃ b, ¬ (x + -y).cut b ∧ r < -b) ↔ (y + -x).cut r
      simp only [Aux.M6PartC.addCut,Aux.M6PartC.negCut]
      constructor
      · rintro ⟨b,hb,hr⟩
        let δ := (-b-r)/4
        obtain ⟨a,ha,hout⟩ := Aux.M6PartC.nearCut x δ (by unfold δ; grind)
        refine ⟨a-b-δ,-a-2*δ,?_,⟨a+δ,hout,by unfold δ; grind⟩,by unfold δ; grind⟩
        exact Classical.byContradiction fun h => hb
          ⟨a,b-a+δ/2,ha,⟨a-b-δ,h,by unfold δ; grind⟩,by unfold δ; grind⟩
      · rintro ⟨a,b,ha,⟨c,hc,hbc⟩,hr⟩
        refine ⟨c-a,?_,by grind⟩
        rintro ⟨i,j,hi,⟨k,hk,hjk⟩,he⟩
        have := Aux.M6PartC.upperCut hi hc
        have := Aux.M6PartC.upperCut ha hk
        grind
    rw [neg]

/- HOL4: float_is_finite f ⇒
  float_to_real (ffloat_ulp f) = ulpᶠ f -/
theorem ffloat_ulp_correct (f : F64) :
    float_is_finite f → float_to_real (ffloat_ulp f) = float_ulp f := by
  intro hf
  have ha : float_is_finite (float_abs f) :=
    (Aux.M6PartC.expBound _).mpr ((Aux.M6PartC.expBound f).mp hf)
  have hu : float_ulp f = float_ulp (float_abs f) := rfl
  simp only [ffloat_ulp,float64_abs_thm,if_pos ha,hu,← next_hi_fnext_hi _ ha,flt_max_correct]
  split
  · next h => rw [h]; exact maxulp_correct
  · next h => exact Aux.M6PartC.spacing _ rfl ha h

end DoubleProg
