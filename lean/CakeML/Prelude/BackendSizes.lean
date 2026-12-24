import CakeML.Prelude.SemanticsSizes
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Semantics.FpSem

/-! Size functions and case constants of datatypes from `backend_common`, `fpSem` and `ast` that the
closLang size functions and the closLang/closSem `case_eq` theorems mention. -/

open HOL
noncomputable section

/- HOL4: smallnum_op_size x = 0 (enumeration type of backend_common) -/
def backend_common.smallnum_op_size (_ : backend_common.smallnum_op) : Nat := 0

/- HOL4: opw_size x = 0 (enumeration type of backend_common) -/
def backend_common.opw_size (_ : backend_common.opw) : Nat := 0

/- HOL4: fp_cmp_size x = 0 (enumeration type of fpSem) -/
def fpSem.fp_cmp_size (_ : fpSem.fp_cmp_t) : Nat := 0

/- HOL4: fp_uop_size x = 0 (enumeration type of fpSem) -/
def fpSem.fp_uop_size (_ : fpSem.fp_uop) : Nat := 0

/- HOL4: fp_bop_size x = 0 (enumeration type of fpSem) -/
def fpSem.fp_bop_size (_ : fpSem.fp_bop) : Nat := 0

/- HOL4: fp_top_size x = 0 (enumeration type of fpSem) -/
def fpSem.fp_top_size (_ : fpSem.fp_top) : Nat := 0

/- HOL4: (∀a0 f f0 v. thunk_op_CASE (AllocThunk a0) f f0 v = f a0) ∧
  (∀a0 f f0 v. thunk_op_CASE (UpdateThunk a0) f f0 v = f0 a0) ∧
  ∀f f0 v. thunk_op_CASE ForceThunk f f0 v = v -/
def ast.thunk_op_CASE {α : Type} (x : ast.thunk_op) (f g : ast.thunk_mode → α) (v : α) : α :=
  match x with
  | .AllocThunk m => f m
  | .UpdateThunk m => g m
  | .ForceThunk => v

end
