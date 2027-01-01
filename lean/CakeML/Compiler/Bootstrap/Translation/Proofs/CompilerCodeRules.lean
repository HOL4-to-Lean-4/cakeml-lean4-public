import CakeML.Compiler.Bootstrap.Translation.Proofs.CompilerPassForms
import CakeML.Compiler.Bootstrap.Translation.Proofs.CompilerPassEq
import CakeML.Compiler.Bootstrap.Translation.Proofs.CompilerCodeLookups
import CakeML.Translator.CodeProofTac
import CakeML.Compiler.Bootstrap.Translation.Proofs.Ag32ProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.Arm7ProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.Arm8ProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.BasisDefProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.CandleKernelProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.DecProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.DecodeProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.DecodeProgDirect
import CakeML.Compiler.Bootstrap.Translation.Proofs.ExplorerProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromBviProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromBvlProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromCakeProgThms1
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromCakeProgThms2
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromClosProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromDataProgThms1
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromDataProgThms2
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromFlatProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromLabProgThms1
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromLabProgThms2
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromStackProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromWordProgThms1
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromWordProgThms2
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromWordProgThms3
import CakeML.Compiler.Bootstrap.Translation.Proofs.HolBaseProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.InferProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.LexerProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.MipsProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.ParserProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.ParserProgDirect
import CakeML.Compiler.Bootstrap.Translation.Proofs.PrintingProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.RegAllocProgThms1
import CakeML.Compiler.Bootstrap.Translation.Proofs.RegAllocProgThms2
import CakeML.Compiler.Bootstrap.Translation.Proofs.RegAllocProgThms3
import CakeML.Compiler.Bootstrap.Translation.Proofs.RiscvProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.X64ProgThms
/-! What the proofs of compiler_commonProg's theorems start from: the facts of the earlier theories and the relation of each type. -/
open Aux.CodeProof
set_option maxRecDepth 100000
code_rel mlstring.mlstring ml_translator.STRING_TYPE
code_rel List ml_translator.LIST_TYPE
code_rel Prod ml_translator.PAIR_TYPE
code_rel Sum std_prelude.SUM_TYPE
code_rel Option std_prelude.OPTION_TYPE
code_rel ml_monadBase.exc from_labProg.ML_MONADBASE_EXC_TYPE
code_rel Nat ml_translator.NUM
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option warn.sorry false
open Classical
namespace compiler_commonProg
open HOL
open AstProg (DEC_TYPE LOCS_TYPE)
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open ast (dec locs)
open backend_common (metadata)
open backend_passes (any_prog compile_tap to_bvi_all to_bvl_all to_clos_all to_data_all to_flat_all to_lab_all to_stack_all to_target_all to_word_all)
open compiler (ast_locs_to_string compile compile_error compile_main current_build_info_str error_to_str format_compiler_result help_string parse_cml_input parse_sexp_input parse_top_config)
open explorerProg (BACKEND_COMMON_METADATA_TYPE BVI_EXP_TYPE BVL_EXP_TYPE CLOSLANG_EXP_TYPE DATALANG_PROG_TYPE FLATLANG_EXP_TYPE)
open ffi (ffiname)
open from_labProg (BACKEND_CONFIG_TYPE FFI_FFINAME_TYPE LABLANG_SEC_TYPE ML_MONADBASE_EXC_TYPE NAMESPACE_NAMESPACE_TYPE PRESLANG_TAP_CONFIG_TYPE)
open from_stackProg (STACKLANG_PROG_TYPE)
open from_wordProg (BACKEND_PASSES_ANY_PROG_TYPE WORDLANG_PROG_TYPE)
open infer (inf_env init_config)
open inferProg (INFER_INF_ENV_TYPE TYPESYSTEM_T_TYPE)
open labLang (sec)
open misc (app_list)
open ml_monadBase (exc)
open ml_translator (Arrow BOOL CHAR LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE WORD)
open mlstring (mlstring)
open presLang (default_tap_config tap_config)
open primTypes (prim_tenv)
open semanticPrimitives (v)
open std_prelude (APP_LIST_TYPE OPTION_TYPE SUM_TYPE)
open typeSystem (t type_env)

/-- the side conditions that `code_proof` leaves: a type has an element, equality on strings, small numbers -/
macro "code_side" : tactic => `(tactic| all_goals first
  | infer_instance | exact ⟨[]⟩ | exact ⟨Classical.choice inferInstance⟩ | assumption | exact ⟨by assumption⟩
  | exact (ml_translator.EqualityType_NUM_BOOL (α := Fin 8) (β := Fin 8)).2.2.2.2.2.1 | omega | exact ⟨default⟩ | exact backend_passes.remove_ticks_ne _
  | exact ag32Prog.EqualityType_ASM_ARCHITECTURE_TYPE | exact (ml_translator.EqualityType_NUM_BOOL (α := Fin 8) (β := Fin 8)).1
  | (unfold ml_translator.PRECONDITION; omega) | (simp only [HOL.MAX, HOL.LENGTH]; split <;> omega) | trace_state)
