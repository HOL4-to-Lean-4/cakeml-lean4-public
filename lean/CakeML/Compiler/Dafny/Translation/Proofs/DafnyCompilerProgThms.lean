import CakeML.Compiler.Dafny.Translation.Proofs.DafnyRemoveAssertProgThms
import CakeML.Compiler.Dafny.SexpToDafny
import CakeML.Compiler.Dafny.DafnyToCakeml
import CakeML.Compiler.Dafny.DafnyFreshen
import CakeML.Compiler.Dafny.DafnyRemoveAssert
import CakeML.Compiler.Dafny.DafnyCompiler
import CakeML.Compiler.Dafny.Translation.Generated.DafnyCompilerProg
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
attribute [local irreducible] HOL.lit
open Classical
open Aux.CodeProof (unEq unEq')
namespace dafny_compilerProg
open HOL
open AstProg (DEC_TYPE)
open SexpProg (SEXP_TYPE)
open ast (dec)
open dafny_ast (program)
open dafny_astProg (DAFNY_AST_PROGRAM_TYPE)
open dafny_compiler (cmlm_to_str compile dfy_to_cml main_function unpack)
open ml_translator (Arrow LIST_TYPE STRING_TYPE)
open mlsexp (sexp)
open mlstring (mlstring)
open semanticPrimitives (v)
open std_prelude (SUM_TYPE)

/- HOL4: (DAFNY_AST_PROGRAM_TYPE --> SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) compile compile_v -/
theorem compile_v_thm :
    Arrow DAFNY_AST_PROGRAM_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) compile compile_v := by
  code_proof; front_side
  all_goals (have q := ‹scheme_to_cake.codegen _ = _›; unfold scheme_to_cake.codegen at q; cases q; rfl)

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) dfy_to_cml dfy_to_cml_v -/
theorem dfy_to_cml_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) dfy_to_cml dfy_to_cml_v := by
  code_proof; front_side

/- HOL4: (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) --> LIST_TYPE DEC_TYPE) unpack unpack_v -/
theorem unpack_v_thm :
    Arrow (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) (LIST_TYPE DEC_TYPE) unpack unpack_v := by
  code_proof; front_side

/- HOL4: (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) --> STRING_TYPE) cmlm_to_str cmlm_to_str_v -/
theorem cmlm_to_str_v_thm :
    Arrow (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) STRING_TYPE cmlm_to_str cmlm_to_str_v := by
  code_proof; front_side

/- HOL4: (SEXP_TYPE --> STRING_TYPE) main_function main_function_v -/
theorem main_function_v_thm : Arrow SEXP_TYPE STRING_TYPE main_function main_function_v := by
  code_proof; front_side

end dafny_compilerProg
