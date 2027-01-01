import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.ClosInterp
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.FlatToClos
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Prelude.AsmSize
import CakeML.Prelude.BackendMetadataSizes
import CakeML.Prelude.BackendRecordSizes
import CakeML.Prelude.BagExtra
import CakeML.Prelude.BagImage
import CakeML.Prelude.BagOrder
import CakeML.Prelude.BasisOperations
import CakeML.Prelude.Byte
import CakeML.Prelude.CandleLists
import CakeML.Prelude.CardinalSets
import CakeML.Prelude.CollectionOverloads
import CakeML.Prelude.Core
import CakeML.Prelude.Cv
import CakeML.Prelude.CvInference
import CakeML.Prelude.DatatypeSets
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Gcd
import CakeML.Prelude.Ieee
import CakeML.Prelude.IeeeConversions
import CakeML.Prelude.IndexedListRelations
import CakeML.Prelude.InitialAlgebra
import CakeML.Prelude.Int
import CakeML.Prelude.LazyAppend
import CakeML.Prelude.List
import CakeML.Prelude.Llist
import CakeML.Prelude.LlistExtra
import CakeML.Prelude.LogicalOverloads
import CakeML.Prelude.M16Library
import CakeML.Prelude.M18Library
import CakeML.Prelude.M21Library
import CakeML.Prelude.M21LibraryB
import CakeML.Prelude.Multiword
import CakeML.Prelude.Numerals
import CakeML.Prelude.PatternMatches
import CakeML.Prelude.PredSet
import CakeML.Prelude.PredSetExtra
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.PrimitiveEliminators
import CakeML.Prelude.RatBasis
import CakeML.Prelude.Real
import CakeML.Prelude.Recursion
import CakeML.Prelude.RichList
import CakeML.Prelude.RichListSublist
import CakeML.Prelude.SemanticsSizes
import CakeML.Prelude.Specification
import CakeML.Prelude.Sptree
import CakeML.Prelude.String
import CakeML.Prelude.Toto
import CakeML.Prelude.Transfer
import CakeML.Prelude.Translator
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.WordDivision
import CakeML.Prelude.WordHexString
import CakeML.Prelude.WordLangSizes
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.Ast
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.FromFlatProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromFlatProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromFlatProg3
import CakeML.Replay.FromFlatProofs10
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace from_flatProg
open HOL
open AstProg (ARITH_TYPE LIT_TYPE PRIM_TYPE_TYPE SHIFT_TYPE TEST_TYPE WORD_SIZE_TYPE)
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open ast (arith prim_type shift test word_size)
open backend (config from_flat)
open backend_common (chr_tag div_tag runtime_ctor_tag runtime_exn_tag smallnum_op subscript_tag tra)
open closLang (const has_install has_install_list)
open clos_interp (attach_interpreter can_interpret can_interpret_list can_interpret_op check_size check_size_list check_size_op clos_interp_el clos_interp_rev clos_interpreter clos_interpreter_body compile_init insert_interp insert_interp1 nontrivial_size opt_interp opt_interp1 to_constant to_constant_list to_constant_op)
open explorerProg (BACKEND_COMMON_SMALLNUM_OP_TYPE BACKEND_COMMON_TRA_TYPE CLOSLANG_CONST_TYPE CLOSLANG_EXP_TYPE CLOSLANG_OP_TYPE FLATLANG_EXP_TYPE FLATLANG_OP_TYPE FLATLANG_PAT_TYPE)
open flatLang (encode_ctor_tag pat)
open flat_to_clos (CopyByteAw8 CopyByteStr CopyWord_checked SmartCons arg1 arg2 compile compile_arith compile_decs compile_lit compile_op compile_prog compile_quot compile_rem compile_scan compile_shift compile_sign_differs compile_smallnum_arith compile_smallnum_div compile_smallnum_test compile_trunc_div compile_unsafe_index dest_Constant dest_Constants dest_nop dest_pat inc_compile_decs join_strings)
open from_labProg (BACKEND_CONFIG_TYPE)
open ml_translator (Arrow BOOL EqualityType LIST_TYPE NUM PAIR_TYPE STRING_TYPE WORD)
open mlstring (mlstring)
open semanticPrimitives (v)
open std_prelude (OPTION_TYPE)

/- HOL4:  [.] (a --> LIST_TYPE a --> NUM) findi indexedlists_findi_v -/
theorem indexedlists_findi_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a → Arrow a (Arrow (LIST_TYPE a) NUM) findi indexedlists_findi_v := by replayed

/- HOL4: (NUM --> OPTION_TYPE NUM --> NUM) encode_ctor_tag flatlang_encode_ctor_tag_v -/
theorem flatlang_encode_ctor_tag_v_thm :
    Arrow NUM (Arrow (OPTION_TYPE NUM) NUM) encode_ctor_tag flatlang_encode_ctor_tag_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) SmartCons
    flat_to_clos_smartcons_v -/
theorem flat_to_clos_smartcons_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow NUM (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE)) SmartCons
      flat_to_clos_smartcons_v := by replayed

/- HOL4: (STRING_TYPE --> STRING_TYPE --> STRING_TYPE) join_strings flat_to_clos_join_strings_v -/
theorem flat_to_clos_join_strings_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) join_strings flat_to_clos_join_strings_v := by replayed

/- HOL4: (LIST_TYPE FLATLANG_EXP_TYPE --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a)) inc_compile_decs
    flat_to_clos_inc_compile_decs_v -/
theorem flat_to_clos_inc_compile_decs_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE FLATLANG_EXP_TYPE) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a)) inc_compile_decs
      flat_to_clos_inc_compile_decs_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE a) --> OPTION_TYPE (PAIR_TYPE STRING_TYPE a)) dest_pat flat_to_clos_dest_pat_v -/
theorem flat_to_clos_dest_pat_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE a)) (OPTION_TYPE (PAIR_TYPE STRING_TYPE a)) dest_pat
      flat_to_clos_dest_pat_v := by replayed

/- HOL4: (FLATLANG_OP_TYPE --> LIST_TYPE FLATLANG_EXP_TYPE --> OPTION_TYPE FLATLANG_EXP_TYPE) dest_nop flat_to_clos_dest_nop_v -/
theorem flat_to_clos_dest_nop_v_thm :
    Arrow FLATLANG_OP_TYPE (Arrow (LIST_TYPE FLATLANG_EXP_TYPE) (OPTION_TYPE FLATLANG_EXP_TYPE)) dest_nop
      flat_to_clos_dest_nop_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> OPTION_TYPE (LIST_TYPE CLOSLANG_CONST_TYPE)) dest_Constants
    flat_to_clos_dest_constants_v -/
theorem flat_to_clos_dest_constants_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (OPTION_TYPE (LIST_TYPE CLOSLANG_CONST_TYPE)) dest_Constants
      flat_to_clos_dest_constants_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> OPTION_TYPE CLOSLANG_CONST_TYPE) dest_Constant flat_to_clos_dest_constant_v -/
theorem flat_to_clos_dest_constant_v_thm :
    Arrow CLOSLANG_EXP_TYPE (OPTION_TYPE CLOSLANG_CONST_TYPE) dest_Constant flat_to_clos_dest_constant_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> BOOL --> BOOL --> CLOSLANG_EXP_TYPE) CopyWord_checked flat_to_clos_copyword_checked_v -/
theorem flat_to_clos_copyword_checked_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow BOOL (Arrow BOOL CLOSLANG_EXP_TYPE)) CopyWord_checked
      flat_to_clos_copyword_checked_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> CLOSLANG_EXP_TYPE) CopyByteStr flat_to_clos_copybytestr_v -/
theorem flat_to_clos_copybytestr_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE CLOSLANG_EXP_TYPE CopyByteStr flat_to_clos_copybytestr_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> CLOSLANG_EXP_TYPE) CopyByteAw8 flat_to_clos_copybyteaw8_v -/
theorem flat_to_clos_copybyteaw8_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE CLOSLANG_EXP_TYPE CopyByteAw8 flat_to_clos_copybyteaw8_v := by replayed

/- HOL4: (LIST_TYPE (OPTION_TYPE STRING_TYPE) --> LIST_TYPE FLATLANG_EXP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE) compile
    flat_to_clos_compile_v -/
theorem flat_to_clos_compile_v_thm :
    Arrow (LIST_TYPE (OPTION_TYPE STRING_TYPE)) (Arrow (LIST_TYPE FLATLANG_EXP_TYPE) (LIST_TYPE CLOSLANG_EXP_TYPE))
      compile flat_to_clos_compile_v := by replayed

/- HOL4: (a --> (LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) --> LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE)
    compile_unsafe_index flat_to_clos_compile_unsafe_index_v -/
theorem flat_to_clos_compile_unsafe_index_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a
      (Arrow (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE)
        (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE))
      compile_unsafe_index flat_to_clos_compile_unsafe_index_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> BOOL --> NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) compile_trunc_div
    flat_to_clos_compile_trunc_div_v -/
theorem flat_to_clos_compile_trunc_div_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow BOOL (Arrow NUM (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE)))
      compile_trunc_div flat_to_clos_compile_trunc_div_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> TEST_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) compile_smallnum_test
    flat_to_clos_compile_smallnum_test_v -/
theorem flat_to_clos_compile_smallnum_test_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow TEST_TYPE (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE))
      compile_smallnum_test flat_to_clos_compile_smallnum_test_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> BACKEND_COMMON_SMALLNUM_OP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE)
    compile_smallnum_div flat_to_clos_compile_smallnum_div_v -/
theorem flat_to_clos_compile_smallnum_div_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE
      (Arrow BACKEND_COMMON_SMALLNUM_OP_TYPE (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE)) compile_smallnum_div
      flat_to_clos_compile_smallnum_div_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> ARITH_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) compile_smallnum_arith
    flat_to_clos_compile_smallnum_arith_v -/
theorem flat_to_clos_compile_smallnum_arith_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow ARITH_TYPE (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE))
      compile_smallnum_arith flat_to_clos_compile_smallnum_arith_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> NUM --> CLOSLANG_EXP_TYPE) compile_sign_differs flat_to_clos_compile_sign_differs_v -/
theorem flat_to_clos_compile_sign_differs_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow NUM CLOSLANG_EXP_TYPE) compile_sign_differs flat_to_clos_compile_sign_differs_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> WORD_SIZE_TYPE --> SHIFT_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE)
    compile_shift flat_to_clos_compile_shift_v -/
theorem flat_to_clos_compile_shift_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE
      (Arrow WORD_SIZE_TYPE (Arrow SHIFT_TYPE (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE))) compile_shift
      flat_to_clos_compile_shift_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> BOOL --> LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) compile_scan
    flat_to_clos_compile_scan_v -/
theorem flat_to_clos_compile_scan_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow BOOL (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE)) compile_scan
      flat_to_clos_compile_scan_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> NUM --> CLOSLANG_EXP_TYPE) compile_rem flat_to_clos_compile_rem_v -/
theorem flat_to_clos_compile_rem_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow NUM CLOSLANG_EXP_TYPE) compile_rem flat_to_clos_compile_rem_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> NUM --> CLOSLANG_EXP_TYPE) compile_quot flat_to_clos_compile_quot_v -/
theorem flat_to_clos_compile_quot_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow NUM CLOSLANG_EXP_TYPE) compile_quot flat_to_clos_compile_quot_v := by replayed

/- HOL4: (LIST_TYPE FLATLANG_EXP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE) compile_prog flat_to_clos_compile_prog_v -/
theorem flat_to_clos_compile_prog_v_thm :
    Arrow (LIST_TYPE FLATLANG_EXP_TYPE) (LIST_TYPE CLOSLANG_EXP_TYPE) compile_prog flat_to_clos_compile_prog_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> FLATLANG_OP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) compile_op
    flat_to_clos_compile_op_v -/
theorem flat_to_clos_compile_op_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow FLATLANG_OP_TYPE (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE))
      compile_op flat_to_clos_compile_op_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> LIT_TYPE --> CLOSLANG_EXP_TYPE) compile_lit flat_to_clos_compile_lit_v -/
theorem flat_to_clos_compile_lit_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow LIT_TYPE CLOSLANG_EXP_TYPE) compile_lit flat_to_clos_compile_lit_v := by replayed

/- HOL4: (LIST_TYPE FLATLANG_EXP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE) compile_decs flat_to_clos_compile_decs_v -/
theorem flat_to_clos_compile_decs_v_thm :
    Arrow (LIST_TYPE FLATLANG_EXP_TYPE) (LIST_TYPE CLOSLANG_EXP_TYPE) compile_decs flat_to_clos_compile_decs_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> ARITH_TYPE --> PRIM_TYPE_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE)
    compile_arith flat_to_clos_compile_arith_v -/
theorem flat_to_clos_compile_arith_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE
      (Arrow ARITH_TYPE (Arrow PRIM_TYPE_TYPE (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE))) compile_arith
      flat_to_clos_compile_arith_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> (CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) --> CLOSLANG_EXP_TYPE)
    arg2 flat_to_clos_arg2_v -/
theorem flat_to_clos_arg2_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE)
      (Arrow (Arrow CLOSLANG_EXP_TYPE (Arrow CLOSLANG_EXP_TYPE CLOSLANG_EXP_TYPE)) CLOSLANG_EXP_TYPE) arg2
      flat_to_clos_arg2_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> (CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) --> CLOSLANG_EXP_TYPE) arg1
    flat_to_clos_arg1_v -/
theorem flat_to_clos_arg1_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (Arrow (Arrow CLOSLANG_EXP_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE) arg1
      flat_to_clos_arg1_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> BOOL) has_install closlang_has_install_v -/
theorem closlang_has_install_v_thm : Arrow CLOSLANG_EXP_TYPE BOOL has_install closlang_has_install_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> BOOL) has_install_list closlang_has_install_list_v -/
theorem closlang_has_install_list_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) BOOL has_install_list closlang_has_install_list_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> CLOSLANG_CONST_TYPE) to_constant clos_interp_to_constant_v -/
theorem clos_interp_to_constant_v_thm :
    Arrow CLOSLANG_EXP_TYPE CLOSLANG_CONST_TYPE to_constant clos_interp_to_constant_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> NUM --> CLOSLANG_CONST_TYPE --> CLOSLANG_CONST_TYPE) to_constant_op clos_interp_to_constant_op_v -/
theorem clos_interp_to_constant_op_v_thm :
    Arrow CLOSLANG_OP_TYPE (Arrow NUM (Arrow CLOSLANG_CONST_TYPE CLOSLANG_CONST_TYPE)) to_constant_op
      clos_interp_to_constant_op_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_CONST_TYPE) to_constant_list clos_interp_to_constant_list_v -/
theorem clos_interp_to_constant_list_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_CONST_TYPE to_constant_list clos_interp_to_constant_list_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> OPTION_TYPE CLOSLANG_EXP_TYPE) opt_interp clos_interp_opt_interp_v -/
theorem clos_interp_opt_interp_v_thm :
    Arrow CLOSLANG_EXP_TYPE (OPTION_TYPE CLOSLANG_EXP_TYPE) opt_interp clos_interp_opt_interp_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) opt_interp1 clos_interp_opt_interp1_v -/
theorem clos_interp_opt_interp1_v_thm :
    Arrow CLOSLANG_EXP_TYPE CLOSLANG_EXP_TYPE opt_interp1 clos_interp_opt_interp1_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> BOOL) nontrivial_size clos_interp_nontrivial_size_v -/
theorem clos_interp_nontrivial_size_v_thm :
    Arrow CLOSLANG_EXP_TYPE BOOL nontrivial_size clos_interp_nontrivial_size_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE) insert_interp clos_interp_insert_interp_v -/
theorem clos_interp_insert_interp_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE CLOSLANG_EXP_TYPE) insert_interp clos_interp_insert_interp_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) insert_interp1 clos_interp_insert_interp1_v -/
theorem clos_interp_insert_interp1_v_thm :
    Arrow CLOSLANG_EXP_TYPE CLOSLANG_EXP_TYPE insert_interp1 clos_interp_insert_interp1_v := by replayed

/- HOL4: (BOOL --> CLOSLANG_EXP_TYPE) compile_init clos_interp_compile_init_v -/
theorem clos_interp_compile_init_v_thm :
    Arrow BOOL CLOSLANG_EXP_TYPE compile_init clos_interp_compile_init_v := by replayed

/- HOL4: CLOSLANG_EXP_TYPE clos_interpreter clos_interp_clos_interpreter_v -/
theorem clos_interp_clos_interpreter_v_thm :
    CLOSLANG_EXP_TYPE clos_interpreter clos_interp_clos_interpreter_v := by replayed

/- HOL4: CLOSLANG_EXP_TYPE clos_interpreter_body clos_interp_clos_interpreter_body_v -/
theorem clos_interp_clos_interpreter_body_v_thm :
    CLOSLANG_EXP_TYPE clos_interpreter_body clos_interp_clos_interpreter_body_v := by replayed

/- HOL4: CLOSLANG_EXP_TYPE clos_interpreter clos_interp_clos_interpreter_1_v -/
theorem clos_interp_clos_interpreter_1_v_thm :
    CLOSLANG_EXP_TYPE clos_interpreter clos_interp_clos_interpreter_1_v := by replayed

/- HOL4: CLOSLANG_EXP_TYPE clos_interp_rev clos_interp_clos_interp_rev_v -/
theorem clos_interp_clos_interp_rev_v_thm : CLOSLANG_EXP_TYPE clos_interp_rev clos_interp_clos_interp_rev_v := by replayed

/- HOL4: CLOSLANG_EXP_TYPE clos_interp_el clos_interp_clos_interp_el_v -/
theorem clos_interp_clos_interp_el_v_thm : CLOSLANG_EXP_TYPE clos_interp_el clos_interp_clos_interp_el_v := by replayed

/- HOL4: (NUM --> CLOSLANG_EXP_TYPE --> NUM) check_size clos_interp_check_size_v -/
theorem clos_interp_check_size_v_thm :
    Arrow NUM (Arrow CLOSLANG_EXP_TYPE NUM) check_size clos_interp_check_size_v := by replayed

/- HOL4: (NUM --> CLOSLANG_OP_TYPE --> NUM --> NUM) check_size_op clos_interp_check_size_op_v -/
theorem clos_interp_check_size_op_v_thm :
    Arrow NUM (Arrow CLOSLANG_OP_TYPE (Arrow NUM NUM)) check_size_op clos_interp_check_size_op_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> NUM) check_size_list clos_interp_check_size_list_v -/
theorem clos_interp_check_size_list_v_thm :
    Arrow NUM (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) NUM) check_size_list clos_interp_check_size_list_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> BOOL) can_interpret clos_interp_can_interpret_v -/
theorem clos_interp_can_interpret_v_thm :
    Arrow CLOSLANG_EXP_TYPE BOOL can_interpret clos_interp_can_interpret_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> NUM --> BOOL) can_interpret_op clos_interp_can_interpret_op_v -/
theorem clos_interp_can_interpret_op_v_thm :
    Arrow CLOSLANG_OP_TYPE (Arrow NUM BOOL) can_interpret_op clos_interp_can_interpret_op_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> BOOL) can_interpret_list clos_interp_can_interpret_list_v -/
theorem clos_interp_can_interpret_list_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) BOOL can_interpret_list clos_interp_can_interpret_list_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE) attach_interpreter clos_interp_attach_interpreter_v -/
theorem clos_interp_attach_interpreter_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE CLOSLANG_EXP_TYPE) attach_interpreter clos_interp_attach_interpreter_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE --> LIST_TYPE FLATLANG_EXP_TYPE -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))) from_flat
    backend_from_flat_v -/
theorem backend_from_flat_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BACKEND_CONFIG_TYPE
        (Arrow (LIST_TYPE FLATLANG_EXP_TYPE)
          (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))))
      from_flat backend_from_flat_v := by replayed

/- HOL4: NUM subscript_tag backend_common_subscript_tag_v -/
theorem backend_common_subscript_tag_v_thm : NUM subscript_tag backend_common_subscript_tag_v := by replayed

/- HOL4: (NUM --> NUM) runtime_exn_tag backend_common_runtime_exn_tag_v -/
theorem backend_common_runtime_exn_tag_v_thm :
    Arrow NUM NUM runtime_exn_tag backend_common_runtime_exn_tag_v := by replayed

/- HOL4: (NUM --> NUM) runtime_ctor_tag backend_common_runtime_ctor_tag_v -/
theorem backend_common_runtime_ctor_tag_v_thm :
    Arrow NUM NUM runtime_ctor_tag backend_common_runtime_ctor_tag_v := by replayed

/- HOL4: NUM div_tag backend_common_div_tag_v -/
theorem backend_common_div_tag_v_thm : NUM div_tag backend_common_div_tag_v := by replayed

/- HOL4: NUM chr_tag backend_common_chr_tag_v -/
theorem backend_common_chr_tag_v_thm : NUM chr_tag backend_common_chr_tag_v := by replayed

end from_flatProg
