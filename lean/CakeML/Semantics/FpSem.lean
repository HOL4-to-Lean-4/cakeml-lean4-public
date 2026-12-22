/-
  Translation of CakeML `semantics/fpSemScript.sml` (milestone 1).
  Everything of HOL4 theory `fpSem` is in namespace `fpSem`.
  The HOL4 datatype `fp_cmp` is `fpSem.fp_cmp_t` here, because the HOL4 constant `fp_cmp`
  (a function on `ast.opb`) has the same name.
-/
import CakeML.Semantics.Ast
open Classical

noncomputable section

namespace fpSem
open HOL ast

/- HOL4: Datatype:
  fp_cmp = FP_Less | FP_LessEqual | FP_Greater | FP_GreaterEqual | FP_Equal -/
inductive fp_cmp_t where
  | FP_Less | FP_LessEqual | FP_Greater | FP_GreaterEqual | FP_Equal
  deriving Inhabited, DecidableEq

export fp_cmp_t (FP_Less FP_LessEqual FP_Greater FP_GreaterEqual FP_Equal)

/- HOL4: Datatype:
  fp_uop = FP_Abs | FP_Neg | FP_Sqrt -/
inductive fp_uop where
  | FP_Abs | FP_Neg | FP_Sqrt
  deriving Inhabited, DecidableEq

export fp_uop (FP_Abs FP_Neg FP_Sqrt)

/- HOL4: Datatype:
  fp_bop = FP_Add | FP_Sub | FP_Mul | FP_Div -/
inductive fp_bop where
  | FP_Add | FP_Sub | FP_Mul | FP_Div
  deriving Inhabited, DecidableEq

export fp_bop (FP_Add FP_Sub FP_Mul FP_Div)

/- HOL4: Datatype:
  fp_top = FP_Fma -/
inductive fp_top where
  | FP_Fma
  deriving Inhabited, DecidableEq

export fp_top (FP_Fma)

/- HOL4: Definition fix_NaN_def:
  fix_NaN (w:word64) = if fp64_isNan w then -1w else w -/
def fix_NaN (w : word64) : word64 := if fp64_isNan w then -1 else w

/- HOL4: Definition fp_cmp_def:
  fp_cmp cmp =
  case cmp of
  | Lt  => fp64_lessThan
  | Leq => fp64_lessEqual
  | Gt  => fp64_greaterThan
  | Geq => fp64_greaterEqual -/
def fp_cmp (cmp : opb) : word64 → word64 → Prop :=
  match cmp with
  | .Lt => fp64_lessThan
  | .Leq => fp64_lessEqual
  | .Gt => fp64_greaterThan
  | .Geq => fp64_greaterEqual

/- HOL4: Definition fp_cmp_comp_def:
  fp_cmp_comp fop =
  case fop of
    FP_Less => fp64_lessThan
  | FP_LessEqual => fp64_lessEqual
  | FP_Greater => fp64_greaterThan
  | FP_GreaterEqual => fp64_greaterEqual
  | FP_Equal => fp64_equal -/
def fp_cmp_comp (fop : fp_cmp_t) : word64 → word64 → Prop :=
  match fop with
  | .FP_Less => fp64_lessThan
  | .FP_LessEqual => fp64_lessEqual
  | .FP_Greater => fp64_greaterThan
  | .FP_GreaterEqual => fp64_greaterEqual
  | .FP_Equal => fp64_equal

/- HOL4: Definition fp_uop_comp_def:
  fp_uop_comp fop =
  case fop of
    FP_Abs => fp64_abs
  | FP_Neg => fp64_negate
  | FP_Sqrt => λx. fix_NaN (fp64_sqrt roundTiesToEven x) -/
def fp_uop_comp (fop : fp_uop) : word64 → word64 :=
  match fop with
  | .FP_Abs => fp64_abs
  | .FP_Neg => fp64_negate
  | .FP_Sqrt => fun x => fix_NaN (fp64_sqrt roundTiesToEven x)

/- HOL4: Definition fp_bop_comp_def:
  fp_bop_comp fop =
  case fop of
  | FP_Add => λx y. fix_NaN (fp64_add roundTiesToEven x y)
  | FP_Sub => λx y. fix_NaN (fp64_sub roundTiesToEven x y)
  | FP_Mul => λx y. fix_NaN (fp64_mul roundTiesToEven x y)
  | FP_Div => λx y. fix_NaN (fp64_div roundTiesToEven x y) -/
def fp_bop_comp (fop : fp_bop) : word64 → word64 → word64 :=
  match fop with
  | .FP_Add => fun x y => fix_NaN (fp64_add roundTiesToEven x y)
  | .FP_Sub => fun x y => fix_NaN (fp64_sub roundTiesToEven x y)
  | .FP_Mul => fun x y => fix_NaN (fp64_mul roundTiesToEven x y)
  | .FP_Div => fun x y => fix_NaN (fp64_div roundTiesToEven x y)

/- HOL4: Definition fpfma_def:
  fpfma v1 v2 v3 = fix_NaN (fp64_mul_add roundTiesToEven v2 v3 v1) -/
def fpfma (v1 v2 v3 : word64) : word64 := fix_NaN (fp64_mul_add roundTiesToEven v2 v3 v1)

/- HOL4: Definition fp_top_comp_def:
  fp_top_comp fop = fpfma -/
def fp_top_comp {α : Type} (_ : α) : word64 → word64 → word64 → word64 := fpfma

end fpSem

end
