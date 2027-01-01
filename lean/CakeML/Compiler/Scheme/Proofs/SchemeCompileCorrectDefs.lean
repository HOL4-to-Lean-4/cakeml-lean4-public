import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Scheme.SchemeAstDefs
import CakeML.Compiler.Scheme.SchemeSemantics
import CakeML.Compiler.Scheme.SchemeToCake
import CakeML.Compiler.Scheme.Proofs.SchemeToCakeProofDefs
import CakeML.Semantics.Proofs.PrimSemEnv
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.Semantics
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Scheme.Proofs.SchemeToCakeEnvDefs
import CakeML.Translator.EvaluateDec
import CakeML.Translator.MlProg
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Compiler.Scheme.Proofs.SchemeSemanticsPropsDefs
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_compileCorrect
open HOL
open ffi (ExtCall FFI_failed IO_event Oracle_final Oracle_return ffi_outcome ffi_state ffiname io_event oracle_result)
open mlstring (implode mlstring)
open scheme_ast (cont exp prim val)

/- HOL4: v_to_string (SNum v0) = IO_event (ExtCall «scheme_out») (MAP (n2w ∘ ORD) "num") [] ∧
  v_to_string (SBool F) = IO_event (ExtCall «scheme_out») (MAP (n2w ∘ ORD) "#f") [] ∧
  v_to_string (SBool T) = IO_event (ExtCall «scheme_out») (MAP (n2w ∘ ORD) "#t") [] ∧
  v_to_string (Wrong v1) = IO_event (ExtCall «scheme_out») (MAP (n2w ∘ ORD) "unspecified") [] ∧
  v_to_string (PairP v2) = IO_event (ExtCall «scheme_out») (MAP (n2w ∘ ORD) "pair") [] ∧
  v_to_string Null = IO_event (ExtCall «scheme_out») (MAP (n2w ∘ ORD) "null") [] ∧
  v_to_string (Prim v) = IO_event (ExtCall «scheme_out») (MAP (n2w ∘ ORD) "proc") [] ∧
  v_to_string (Proc v7 v8 v9 v10) = IO_event (ExtCall «scheme_out») (MAP (n2w ∘ ORD) "proc") [] ∧
  v_to_string (Throw v11) = IO_event (ExtCall «scheme_out») (MAP (n2w ∘ ORD) "proc") [] -/
def v_to_string : val → io_event
  | val.SNum v0 => IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (lit "num")) []
  | val.SBool b =>
    if b then (IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (lit "#t")) []) else (IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (lit "#f")) [])
  | val.Wrong v1 =>
    IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (lit "unspecified")) []
  | val.PairP v2 => IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (lit "pair")) []
  | val.Null => IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (lit "null")) []
  | val.Prim v => IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (lit "proc")) []
  | val.Proc v7 v8 v9 v10 =>
    IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (lit "proc")) []
  | val.Throw v11 => IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (lit "proc")) []

/- HOL4: scheme_out_oracle =
  <|oracle :=
      (λffi_name _0 _1 _2. if ffi_name = ExtCall «scheme_out» then Oracle_return () [] else Oracle_final FFI_failed);
    ffi_state := (); io_events := []|> -/
def scheme_out_oracle : ffi_state Unit :=
  {
    oracle := fun ffi_name _0 _1 _2 =>
      if ffi_name = ExtCall (implode (lit "scheme_out")) then Oracle_return () [] else Oracle_final FFI_failed,
    ffi_state := (), io_events := [] : ffi_state Unit }

end scheme_compileCorrect
