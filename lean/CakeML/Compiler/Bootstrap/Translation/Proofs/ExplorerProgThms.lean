import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlsexp
import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.SexpProg
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.DataLang
import CakeML.Compiler.Backend.DisplayLang
import CakeML.Compiler.Backend.JsonLang
import CakeML.Compiler.Backend.PresLang
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Misc.Misc
import CakeML.Prelude.BackendMetadataSizes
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
import CakeML.Semantics.FpSem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg2
import CakeML.Replay.ExplorerProofs8
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace explorerProg
open HOL
open AstProg (ARITH_TYPE AST_T_TYPE DEC_TYPE DIV_ROUND_TYPE EXP_TYPE ID_TYPE LIT_TYPE LOP_TYPE OPB_TYPE OP_TYPE PAT_TYPE PRIM_TYPE_TYPE SHIFT_TYPE TEST_TYPE THUNK_MODE_TYPE THUNK_OP_TYPE WORD_SIZE_TYPE)
open SexpProg (STR_TREE_TYPE)
open ast (arith ast_t dec div_round lop opb prim_type shift test thunk_mode thunk_op word_size)
open backend_common (metadata opw)
open closLang (const const_part)
open clos_to_bvl (add_src_names get_src_names)
open dataLang (prog)
open displayLang (display_to_str_tree display_to_str_tree_list sExp)
open fpSem (fp_bop fp_cmp_t fp_top fp_uop)
open hol_baseProg (SPTREE_SPT_TYPE)
open jsonLang (concat_with encode_str json_to_mlstring mem_to_string n_rev_hex_digs num_to_hex_digit obj printable)
open misc (app_list)
open ml_translator (Arrow BOOL CHAR EqualityType INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE)
open mlsexp (str_tree)
open mlstring (mlstring)
open presLang (add_name_hint arith_to_display ast_t_to_display ast_t_to_display_list attach_name bool_to_display bvi_fun_to_display bvi_to_display bvi_to_display_lets bvi_to_display_list bvi_to_strs bvl_fun_to_display bvl_to_display bvl_to_display_lets bvl_to_display_list bvl_to_strs clos_dec_to_display clos_fun_to_display clos_op_to_display clos_to_display clos_to_display_letrecs clos_to_display_lets clos_to_display_list clos_to_strs commas const_part_to_display const_to_display const_to_display_list data_fun_to_display data_prog_to_display data_prog_to_display_list data_seqs data_to_strs display_num_as_varn div_round_to_display empty_item exp_to_display exp_to_display_list flat_op_to_display flat_pat_to_display flat_pat_to_display_list flat_to_display flat_to_display_list flat_to_strs fp_bop_to_display fp_cmp_to_display fp_top_to_display fp_uop_to_display fun_flat_to_display_list fun_to_display_list id_to_display int_to_display item_with_num item_with_nums lit_to_display lop_to_display map_to_append num_set_to_display num_to_display num_to_hex num_to_hex_mlstring num_to_varn num_to_varn_aux num_to_varn_list op_to_display opb_to_display opt_con_to_display opw_to_display pat_exp_to_display_list pat_flat_to_display_list pat_to_display pat_to_display_list prim_type_to_display separate_lines shift_to_display source_to_display_dec source_to_display_dec_list source_to_strs string_imp test_to_display thunk_mode_to_display thunk_op_to_display word_size_to_display word_to_display)
open semanticPrimitives (v)
open sptree (spts_to_alist spts_to_alist_add_pause spts_to_alist_aux toSortedAList)
open std_prelude (APP_LIST_TYPE OPTION_TYPE)

/- HOL4: (NUM --> DISPLAYLANG_SEXP_TYPE) word_to_display word_to_display_v -/
theorem word_to_display_v_thm : Arrow NUM DISPLAYLANG_SEXP_TYPE word_to_display word_to_display_v := by replayed

/- HOL4: (WORD_SIZE_TYPE --> DISPLAYLANG_SEXP_TYPE) word_size_to_display word_size_to_display_v -/
theorem word_size_to_display_v_thm :
    Arrow WORD_SIZE_TYPE DISPLAYLANG_SEXP_TYPE word_size_to_display word_size_to_display_v := by replayed

/- HOL4:  [.] (SPTREE_SPT_TYPE a --> LIST_TYPE (PAIR_TYPE NUM a)) toSortedAList tosortedalist_v -/
theorem tosortedalist_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a → Arrow (SPTREE_SPT_TYPE a) (LIST_TYPE (PAIR_TYPE NUM a)) toSortedAList tosortedalist_v := by replayed

/- HOL4: (THUNK_OP_TYPE --> DISPLAYLANG_SEXP_TYPE) thunk_op_to_display thunk_op_to_display_v -/
theorem thunk_op_to_display_v_thm :
    Arrow THUNK_OP_TYPE DISPLAYLANG_SEXP_TYPE thunk_op_to_display thunk_op_to_display_v := by replayed

/- HOL4: (THUNK_MODE_TYPE --> DISPLAYLANG_SEXP_TYPE) thunk_mode_to_display thunk_mode_to_display_v -/
theorem thunk_mode_to_display_v_thm :
    Arrow THUNK_MODE_TYPE DISPLAYLANG_SEXP_TYPE thunk_mode_to_display thunk_mode_to_display_v := by replayed

/- HOL4: (TEST_TYPE --> DISPLAYLANG_SEXP_TYPE) test_to_display test_to_display_v -/
theorem test_to_display_v_thm : Arrow TEST_TYPE DISPLAYLANG_SEXP_TYPE test_to_display test_to_display_v := by replayed

/- HOL4: (STRING_TYPE --> DISPLAYLANG_SEXP_TYPE) string_imp string_imp_v -/
theorem string_imp_v_thm : Arrow STRING_TYPE DISPLAYLANG_SEXP_TYPE string_imp string_imp_v := by replayed

/- HOL4:  [.]
(NUM --> LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a)) --> LIST_TYPE (PAIR_TYPE NUM a) --> LIST_TYPE (PAIR_TYPE NUM a))
    spts_to_alist spts_to_alist_v -/
theorem spts_to_alist_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
      Arrow NUM
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a)))
          (Arrow (LIST_TYPE (PAIR_TYPE NUM a)) (LIST_TYPE (PAIR_TYPE NUM a))))
        spts_to_alist spts_to_alist_v := by replayed

/- HOL4:  [.]
(NUM --> LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a)) --> LIST_TYPE (PAIR_TYPE NUM a) -->
   LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a)) --> LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a)) --> BOOL -->
   PAIR_TYPE NUM
     (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a))) (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM a)) BOOL)))
    spts_to_alist_aux spts_to_alist_aux_v -/
theorem spts_to_alist_aux_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
      Arrow NUM
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a)))
          (Arrow (LIST_TYPE (PAIR_TYPE NUM a))
            (Arrow (LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a)))
              (Arrow (LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a)))
                (Arrow BOOL
                  (PAIR_TYPE NUM
                    (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a)))
                      (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM a)) BOOL))))))))
        spts_to_alist_aux spts_to_alist_aux_v := by replayed

/- HOL4: (NUM --> LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a)) --> LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a)))
    spts_to_alist_add_pause spts_to_alist_add_pause_v -/
theorem spts_to_alist_add_pause_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a))) (LIST_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE a))))
      spts_to_alist_add_pause spts_to_alist_add_pause_v := by replayed

/- HOL4: (LIST_TYPE DEC_TYPE --> APP_LIST_TYPE STRING_TYPE) source_to_strs source_to_strs_v -/
theorem source_to_strs_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) (APP_LIST_TYPE STRING_TYPE) source_to_strs source_to_strs_v := by replayed

/- HOL4: (DEC_TYPE --> DISPLAYLANG_SEXP_TYPE) source_to_display_dec source_to_display_dec_v -/
theorem source_to_display_dec_v_thm :
    Arrow DEC_TYPE DISPLAYLANG_SEXP_TYPE source_to_display_dec source_to_display_dec_v := by replayed

/- HOL4: (LIST_TYPE DEC_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE) source_to_display_dec_list source_to_display_dec_list_v -/
theorem source_to_display_dec_list_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE) source_to_display_dec_list source_to_display_dec_list_v := by replayed

/- HOL4: (SHIFT_TYPE --> DISPLAYLANG_SEXP_TYPE) shift_to_display shift_to_display_v -/
theorem shift_to_display_v_thm : Arrow SHIFT_TYPE DISPLAYLANG_SEXP_TYPE shift_to_display shift_to_display_v := by replayed

/- HOL4: (STRING_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE --> DISPLAYLANG_SEXP_TYPE) separate_lines separate_lines_v -/
theorem separate_lines_v_thm :
    Arrow STRING_TYPE (Arrow (LIST_TYPE DISPLAYLANG_SEXP_TYPE) DISPLAYLANG_SEXP_TYPE) separate_lines separate_lines_v := by replayed

/- HOL4: (CHAR --> BOOL) printable printable_v -/
theorem printable_v_thm : Arrow CHAR BOOL printable printable_v := by replayed

/- HOL4: (PRIM_TYPE_TYPE --> DISPLAYLANG_SEXP_TYPE) prim_type_to_display prim_type_to_display_v -/
theorem prim_type_to_display_v_thm :
    Arrow PRIM_TYPE_TYPE DISPLAYLANG_SEXP_TYPE prim_type_to_display prim_type_to_display_v := by replayed

/- HOL4: (PAT_TYPE --> DISPLAYLANG_SEXP_TYPE) pat_to_display pat_to_display_v -/
theorem pat_to_display_v_thm : Arrow PAT_TYPE DISPLAYLANG_SEXP_TYPE pat_to_display pat_to_display_v := by replayed

/- HOL4: (LIST_TYPE PAT_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE) pat_to_display_list pat_to_display_list_v -/
theorem pat_to_display_list_v_thm :
    Arrow (LIST_TYPE PAT_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE) pat_to_display_list pat_to_display_list_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE) --> LIST_TYPE DISPLAYLANG_SEXP_TYPE)
    pat_flat_to_display_list pat_flat_to_display_list_v -/
theorem pat_flat_to_display_list_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE)) (LIST_TYPE DISPLAYLANG_SEXP_TYPE)
      pat_flat_to_display_list pat_flat_to_display_list_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE) --> LIST_TYPE DISPLAYLANG_SEXP_TYPE) pat_exp_to_display_list
    pat_exp_to_display_list_v -/
theorem pat_exp_to_display_list_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE)) (LIST_TYPE DISPLAYLANG_SEXP_TYPE) pat_exp_to_display_list
      pat_exp_to_display_list_v := by replayed

/- HOL4: (BACKEND_COMMON_OPW_TYPE --> DISPLAYLANG_SEXP_TYPE) opw_to_display opw_to_display_v -/
theorem opw_to_display_v_thm :
    Arrow BACKEND_COMMON_OPW_TYPE DISPLAYLANG_SEXP_TYPE opw_to_display opw_to_display_v := by replayed

/- HOL4: (OPTION_TYPE (PAIR_TYPE NUM (OPTION_TYPE NUM)) --> DISPLAYLANG_SEXP_TYPE) opt_con_to_display opt_con_to_display_v -/
theorem opt_con_to_display_v_thm :
    Arrow (OPTION_TYPE (PAIR_TYPE NUM (OPTION_TYPE NUM))) DISPLAYLANG_SEXP_TYPE opt_con_to_display opt_con_to_display_v := by replayed

/- HOL4: (OPB_TYPE --> DISPLAYLANG_SEXP_TYPE) opb_to_display opb_to_display_v -/
theorem opb_to_display_v_thm : Arrow OPB_TYPE DISPLAYLANG_SEXP_TYPE opb_to_display opb_to_display_v := by replayed

/- HOL4: (OP_TYPE --> DISPLAYLANG_SEXP_TYPE) op_to_display op_to_display_v -/
theorem op_to_display_v_thm : Arrow OP_TYPE DISPLAYLANG_SEXP_TYPE op_to_display op_to_display_v := by replayed

/- HOL4: (NUM --> STRING_TYPE) num_to_varn num_to_varn_v -/
theorem num_to_varn_v_thm : Arrow NUM STRING_TYPE num_to_varn num_to_varn_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE STRING_TYPE) num_to_varn_list num_to_varn_list_v -/
theorem num_to_varn_list_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE STRING_TYPE)) num_to_varn_list num_to_varn_list_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CHAR) num_to_varn_aux num_to_varn_aux_v -/
theorem num_to_varn_aux_v_thm : Arrow NUM (LIST_TYPE CHAR) num_to_varn_aux num_to_varn_aux_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CHAR) num_to_hex num_to_hex_v -/
theorem num_to_hex_v_thm : Arrow NUM (LIST_TYPE CHAR) num_to_hex num_to_hex_v := by replayed

/- HOL4: (NUM --> STRING_TYPE) num_to_hex_mlstring num_to_hex_mlstring_v -/
theorem num_to_hex_mlstring_v_thm : Arrow NUM STRING_TYPE num_to_hex_mlstring num_to_hex_mlstring_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CHAR) num_to_hex_digit num_to_hex_digit_v -/
theorem num_to_hex_digit_v_thm : Arrow NUM (LIST_TYPE CHAR) num_to_hex_digit num_to_hex_digit_v := by replayed

/- HOL4: (NUM --> DISPLAYLANG_SEXP_TYPE) num_to_display num_to_display_v -/
theorem num_to_display_v_thm : Arrow NUM DISPLAYLANG_SEXP_TYPE num_to_display num_to_display_v := by replayed

/- HOL4:  [.] (SPTREE_SPT_TYPE a --> DISPLAYLANG_SEXP_TYPE) num_set_to_display num_set_to_display_v -/
theorem num_set_to_display_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a → Arrow (SPTREE_SPT_TYPE a) DISPLAYLANG_SEXP_TYPE num_set_to_display num_set_to_display_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE CHAR) n_rev_hex_digs n_rev_hex_digs_v -/
theorem n_rev_hex_digs_v_thm : Arrow NUM (Arrow NUM (LIST_TYPE CHAR)) n_rev_hex_digs n_rev_hex_digs_v := by replayed

/- HOL4: (PAIR_TYPE STRING_TYPE JSONLANG_OBJ_TYPE --> APP_LIST_TYPE STRING_TYPE) mem_to_string mem_to_string_v -/
theorem mem_to_string_v_thm :
    Arrow (PAIR_TYPE STRING_TYPE JSONLANG_OBJ_TYPE) (APP_LIST_TYPE STRING_TYPE) mem_to_string mem_to_string_v := by replayed

/- HOL4: ((b --> LIST_TYPE a) --> LIST_TYPE b --> APP_LIST_TYPE a) map_to_append map_to_append_v -/
theorem map_to_append_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (Arrow b (LIST_TYPE a)) (Arrow (LIST_TYPE b) (APP_LIST_TYPE a)) map_to_append map_to_append_v := by replayed

/- HOL4: (LOP_TYPE --> DISPLAYLANG_SEXP_TYPE) lop_to_display lop_to_display_v -/
theorem lop_to_display_v_thm : Arrow LOP_TYPE DISPLAYLANG_SEXP_TYPE lop_to_display lop_to_display_v := by replayed

/- HOL4: (LIT_TYPE --> DISPLAYLANG_SEXP_TYPE) lit_to_display lit_to_display_v -/
theorem lit_to_display_v_thm : Arrow LIT_TYPE DISPLAYLANG_SEXP_TYPE lit_to_display lit_to_display_v := by replayed

/- HOL4: (JSONLANG_OBJ_TYPE --> APP_LIST_TYPE STRING_TYPE) json_to_mlstring json_to_mlstring_v -/
theorem json_to_mlstring_v_thm :
    Arrow JSONLANG_OBJ_TYPE (APP_LIST_TYPE STRING_TYPE) json_to_mlstring json_to_mlstring_v := by replayed

/- HOL4: (STRING_TYPE --> LIST_TYPE NUM --> DISPLAYLANG_SEXP_TYPE) item_with_nums item_with_nums_v -/
theorem item_with_nums_v_thm :
    Arrow STRING_TYPE (Arrow (LIST_TYPE NUM) DISPLAYLANG_SEXP_TYPE) item_with_nums item_with_nums_v := by replayed

/- HOL4: (STRING_TYPE --> NUM --> DISPLAYLANG_SEXP_TYPE) item_with_num item_with_num_v -/
theorem item_with_num_v_thm :
    Arrow STRING_TYPE (Arrow NUM DISPLAYLANG_SEXP_TYPE) item_with_num item_with_num_v := by replayed

/- HOL4: (INT --> DISPLAYLANG_SEXP_TYPE) int_to_display int_to_display_v -/
theorem int_to_display_v_thm : Arrow INT DISPLAYLANG_SEXP_TYPE int_to_display int_to_display_v := by replayed

/- HOL4: (ID_TYPE STRING_TYPE STRING_TYPE --> DISPLAYLANG_SEXP_TYPE) id_to_display id_to_display_v -/
theorem id_to_display_v_thm :
    Arrow (ID_TYPE STRING_TYPE STRING_TYPE) DISPLAYLANG_SEXP_TYPE id_to_display id_to_display_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> SPTREE_SPT_TYPE STRING_TYPE --> SPTREE_SPT_TYPE STRING_TYPE) get_src_names
    get_src_names_v -/
theorem get_src_names_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (Arrow (SPTREE_SPT_TYPE STRING_TYPE) (SPTREE_SPT_TYPE STRING_TYPE)) get_src_names
      get_src_names_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) --> LIST_TYPE DISPLAYLANG_SEXP_TYPE)
    fun_to_display_list fun_to_display_list_v -/
theorem fun_to_display_list_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE))) (LIST_TYPE DISPLAYLANG_SEXP_TYPE)
      fun_to_display_list fun_to_display_list_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE FLATLANG_EXP_TYPE)) --> LIST_TYPE DISPLAYLANG_SEXP_TYPE)
    fun_flat_to_display_list fun_flat_to_display_list_v -/
theorem fun_flat_to_display_list_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE FLATLANG_EXP_TYPE))) (LIST_TYPE DISPLAYLANG_SEXP_TYPE)
      fun_flat_to_display_list fun_flat_to_display_list_v := by replayed

/- HOL4: (FPSEM_FP_UOP_TYPE --> DISPLAYLANG_SEXP_TYPE) fp_uop_to_display fp_uop_to_display_v -/
theorem fp_uop_to_display_v_thm :
    Arrow FPSEM_FP_UOP_TYPE DISPLAYLANG_SEXP_TYPE fp_uop_to_display fp_uop_to_display_v := by replayed

/- HOL4: (FPSEM_FP_TOP_TYPE --> DISPLAYLANG_SEXP_TYPE) fp_top_to_display fp_top_to_display_v -/
theorem fp_top_to_display_v_thm :
    Arrow FPSEM_FP_TOP_TYPE DISPLAYLANG_SEXP_TYPE fp_top_to_display fp_top_to_display_v := by replayed

/- HOL4: (FPSEM_FP_CMP_TYPE --> DISPLAYLANG_SEXP_TYPE) fp_cmp_to_display fp_cmp_to_display_v -/
theorem fp_cmp_to_display_v_thm :
    Arrow FPSEM_FP_CMP_TYPE DISPLAYLANG_SEXP_TYPE fp_cmp_to_display fp_cmp_to_display_v := by replayed

/- HOL4: (FPSEM_FP_BOP_TYPE --> DISPLAYLANG_SEXP_TYPE) fp_bop_to_display fp_bop_to_display_v -/
theorem fp_bop_to_display_v_thm :
    Arrow FPSEM_FP_BOP_TYPE DISPLAYLANG_SEXP_TYPE fp_bop_to_display fp_bop_to_display_v := by replayed

/- HOL4: (LIST_TYPE FLATLANG_EXP_TYPE --> APP_LIST_TYPE STRING_TYPE) flat_to_strs flat_to_strs_v -/
theorem flat_to_strs_v_thm :
    Arrow (LIST_TYPE FLATLANG_EXP_TYPE) (APP_LIST_TYPE STRING_TYPE) flat_to_strs flat_to_strs_v := by replayed

/- HOL4: (FLATLANG_EXP_TYPE --> DISPLAYLANG_SEXP_TYPE) flat_to_display flat_to_display_v -/
theorem flat_to_display_v_thm :
    Arrow FLATLANG_EXP_TYPE DISPLAYLANG_SEXP_TYPE flat_to_display flat_to_display_v := by replayed

/- HOL4: (LIST_TYPE FLATLANG_EXP_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE) flat_to_display_list flat_to_display_list_v -/
theorem flat_to_display_list_v_thm :
    Arrow (LIST_TYPE FLATLANG_EXP_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE) flat_to_display_list flat_to_display_list_v := by replayed

/- HOL4: (FLATLANG_PAT_TYPE --> DISPLAYLANG_SEXP_TYPE) flat_pat_to_display flat_pat_to_display_v -/
theorem flat_pat_to_display_v_thm :
    Arrow FLATLANG_PAT_TYPE DISPLAYLANG_SEXP_TYPE flat_pat_to_display flat_pat_to_display_v := by replayed

/- HOL4: (LIST_TYPE FLATLANG_PAT_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE) flat_pat_to_display_list flat_pat_to_display_list_v -/
theorem flat_pat_to_display_list_v_thm :
    Arrow (LIST_TYPE FLATLANG_PAT_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE) flat_pat_to_display_list
      flat_pat_to_display_list_v := by replayed

/- HOL4: (FLATLANG_OP_TYPE --> DISPLAYLANG_SEXP_TYPE) flat_op_to_display flat_op_to_display_v -/
theorem flat_op_to_display_v_thm :
    Arrow FLATLANG_OP_TYPE DISPLAYLANG_SEXP_TYPE flat_op_to_display flat_op_to_display_v := by replayed

/- HOL4: (EXP_TYPE --> DISPLAYLANG_SEXP_TYPE) exp_to_display exp_to_display_v -/
theorem exp_to_display_v_thm : Arrow EXP_TYPE DISPLAYLANG_SEXP_TYPE exp_to_display exp_to_display_v := by replayed

/- HOL4: (LIST_TYPE EXP_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE) exp_to_display_list exp_to_display_list_v -/
theorem exp_to_display_list_v_thm :
    Arrow (LIST_TYPE EXP_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE) exp_to_display_list exp_to_display_list_v := by replayed

/- HOL4: (BOOL --> STRING_TYPE --> STRING_TYPE) encode_str encode_str_v -/
theorem encode_str_v_thm : Arrow BOOL (Arrow STRING_TYPE STRING_TYPE) encode_str encode_str_v := by replayed

/- HOL4: (STRING_TYPE --> DISPLAYLANG_SEXP_TYPE) empty_item empty_item_v -/
theorem empty_item_v_thm : Arrow STRING_TYPE DISPLAYLANG_SEXP_TYPE empty_item empty_item_v := by replayed

/- HOL4: (DIV_ROUND_TYPE --> DISPLAYLANG_SEXP_TYPE) div_round_to_display div_round_to_display_v -/
theorem div_round_to_display_v_thm :
    Arrow DIV_ROUND_TYPE DISPLAYLANG_SEXP_TYPE div_round_to_display div_round_to_display_v := by replayed

/- HOL4: (DISPLAYLANG_SEXP_TYPE --> STR_TREE_TYPE) display_to_str_tree display_to_str_tree_v -/
theorem display_to_str_tree_v_thm :
    Arrow DISPLAYLANG_SEXP_TYPE STR_TREE_TYPE display_to_str_tree display_to_str_tree_v := by replayed

/- HOL4: (LIST_TYPE DISPLAYLANG_SEXP_TYPE --> LIST_TYPE STR_TREE_TYPE) display_to_str_tree_list display_to_str_tree_list_v -/
theorem display_to_str_tree_list_v_thm :
    Arrow (LIST_TYPE DISPLAYLANG_SEXP_TYPE) (LIST_TYPE STR_TREE_TYPE) display_to_str_tree_list display_to_str_tree_list_v := by replayed

/- HOL4: (NUM --> DISPLAYLANG_SEXP_TYPE) display_num_as_varn display_num_as_varn_v -/
theorem display_num_as_varn_v_thm :
    Arrow NUM DISPLAYLANG_SEXP_TYPE display_num_as_varn display_num_as_varn_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   APP_LIST_TYPE STRING_TYPE) data_to_strs data_to_strs_v -/
theorem data_to_strs_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
      (APP_LIST_TYPE STRING_TYPE) data_to_strs data_to_strs_v := by replayed

/- HOL4: (DATALANG_PROG_TYPE --> APP_LIST_TYPE DATALANG_PROG_TYPE) data_seqs data_seqs_v -/
theorem data_seqs_v_thm : Arrow DATALANG_PROG_TYPE (APP_LIST_TYPE DATALANG_PROG_TYPE) data_seqs data_seqs_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE STRING_TYPE --> DATALANG_PROG_TYPE --> DISPLAYLANG_SEXP_TYPE) data_prog_to_display
    data_prog_to_display_v -/
theorem data_prog_to_display_v_thm :
    Arrow NUM (Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow DATALANG_PROG_TYPE DISPLAYLANG_SEXP_TYPE)) data_prog_to_display
      data_prog_to_display_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE STRING_TYPE --> LIST_TYPE DATALANG_PROG_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE)
    data_prog_to_display_list data_prog_to_display_list_v -/
theorem data_prog_to_display_list_v_thm :
    Arrow NUM
      (Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow (LIST_TYPE DATALANG_PROG_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE)))
      data_prog_to_display_list data_prog_to_display_list_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE a)) -->
   DISPLAYLANG_SEXP_TYPE) data_fun_to_display data_fun_to_display_v -/
theorem data_fun_to_display_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE a))) DISPLAYLANG_SEXP_TYPE) data_fun_to_display
      data_fun_to_display_v := by replayed

/- HOL4: (CLOSLANG_CONST_TYPE --> DISPLAYLANG_SEXP_TYPE) const_to_display const_to_display_v -/
theorem const_to_display_v_thm :
    Arrow CLOSLANG_CONST_TYPE DISPLAYLANG_SEXP_TYPE const_to_display const_to_display_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_CONST_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE) const_to_display_list const_to_display_list_v -/
theorem const_to_display_list_v_thm :
    Arrow (LIST_TYPE CLOSLANG_CONST_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE) const_to_display_list const_to_display_list_v := by replayed

/- HOL4: (CLOSLANG_CONST_PART_TYPE --> DISPLAYLANG_SEXP_TYPE) const_part_to_display const_part_to_display_v -/
theorem const_part_to_display_v_thm :
    Arrow CLOSLANG_CONST_PART_TYPE DISPLAYLANG_SEXP_TYPE const_part_to_display const_part_to_display_v := by replayed

/- HOL4: (LIST_TYPE (APP_LIST_TYPE a) --> APP_LIST_TYPE a --> APP_LIST_TYPE a) concat_with concat_with_v -/
theorem concat_with_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (APP_LIST_TYPE a)) (Arrow (APP_LIST_TYPE a) (APP_LIST_TYPE a)) concat_with concat_with_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> STRING_TYPE) commas commas_v -/
theorem commas_v_thm : Arrow (LIST_TYPE STRING_TYPE) STRING_TYPE commas commas_v := by replayed

/- HOL4: (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE a)))) -->
   APP_LIST_TYPE STRING_TYPE) clos_to_strs clos_to_strs_v -/
theorem clos_to_strs_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow
      (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
        (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE a)))))
      (APP_LIST_TYPE STRING_TYPE) clos_to_strs clos_to_strs_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> NUM --> CLOSLANG_EXP_TYPE --> DISPLAYLANG_SEXP_TYPE) clos_to_display
    clos_to_display_v -/
theorem clos_to_display_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow NUM (Arrow CLOSLANG_EXP_TYPE DISPLAYLANG_SEXP_TYPE)) clos_to_display
      clos_to_display_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE)
    clos_to_display_list clos_to_display_list_v -/
theorem clos_to_display_list_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE)
      (Arrow NUM (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE))) clos_to_display_list
      clos_to_display_list_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> NUM --> NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE)
    clos_to_display_lets clos_to_display_lets_v -/
theorem clos_to_display_lets_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE)
      (Arrow NUM (Arrow NUM (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE)))) clos_to_display_lets
      clos_to_display_lets_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> NUM --> NUM --> NUM --> LIST_TYPE (PAIR_TYPE NUM CLOSLANG_EXP_TYPE) -->
   LIST_TYPE DISPLAYLANG_SEXP_TYPE) clos_to_display_letrecs clos_to_display_letrecs_v -/
theorem clos_to_display_letrecs_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE)
      (Arrow NUM
        (Arrow NUM (Arrow NUM (Arrow (LIST_TYPE (PAIR_TYPE NUM CLOSLANG_EXP_TYPE)) (LIST_TYPE DISPLAYLANG_SEXP_TYPE)))))
      clos_to_display_letrecs clos_to_display_letrecs_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> CLOSLANG_OP_TYPE --> DISPLAYLANG_SEXP_TYPE) clos_op_to_display clos_op_to_display_v -/
theorem clos_op_to_display_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow CLOSLANG_OP_TYPE DISPLAYLANG_SEXP_TYPE) clos_op_to_display
      clos_op_to_display_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE a)) -->
   DISPLAYLANG_SEXP_TYPE) clos_fun_to_display clos_fun_to_display_v -/
theorem clos_fun_to_display_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE a))) DISPLAYLANG_SEXP_TYPE) clos_fun_to_display
      clos_fun_to_display_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> CLOSLANG_EXP_TYPE --> DISPLAYLANG_SEXP_TYPE) clos_dec_to_display
    clos_dec_to_display_v -/
theorem clos_dec_to_display_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow CLOSLANG_EXP_TYPE DISPLAYLANG_SEXP_TYPE) clos_dec_to_display
      clos_dec_to_display_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   APP_LIST_TYPE STRING_TYPE) bvl_to_strs bvl_to_strs_v -/
theorem bvl_to_strs_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
      (APP_LIST_TYPE STRING_TYPE) bvl_to_strs bvl_to_strs_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> NUM --> BVL_EXP_TYPE --> DISPLAYLANG_SEXP_TYPE) bvl_to_display bvl_to_display_v -/
theorem bvl_to_display_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow NUM (Arrow BVL_EXP_TYPE DISPLAYLANG_SEXP_TYPE)) bvl_to_display
      bvl_to_display_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> NUM --> LIST_TYPE BVL_EXP_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE)
    bvl_to_display_list bvl_to_display_list_v -/
theorem bvl_to_display_list_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow NUM (Arrow (LIST_TYPE BVL_EXP_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE)))
      bvl_to_display_list bvl_to_display_list_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> NUM --> NUM --> LIST_TYPE BVL_EXP_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE)
    bvl_to_display_lets bvl_to_display_lets_v -/
theorem bvl_to_display_lets_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE)
      (Arrow NUM (Arrow NUM (Arrow (LIST_TYPE BVL_EXP_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE)))) bvl_to_display_lets
      bvl_to_display_lets_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a)) --> DISPLAYLANG_SEXP_TYPE)
    bvl_fun_to_display bvl_fun_to_display_v -/
theorem bvl_fun_to_display_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))) DISPLAYLANG_SEXP_TYPE) bvl_fun_to_display
      bvl_fun_to_display_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   APP_LIST_TYPE STRING_TYPE) bvi_to_strs bvi_to_strs_v -/
theorem bvi_to_strs_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
      (APP_LIST_TYPE STRING_TYPE) bvi_to_strs bvi_to_strs_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> NUM --> BVI_EXP_TYPE --> DISPLAYLANG_SEXP_TYPE) bvi_to_display bvi_to_display_v -/
theorem bvi_to_display_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow NUM (Arrow BVI_EXP_TYPE DISPLAYLANG_SEXP_TYPE)) bvi_to_display
      bvi_to_display_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> NUM --> LIST_TYPE BVI_EXP_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE)
    bvi_to_display_list bvi_to_display_list_v -/
theorem bvi_to_display_list_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow NUM (Arrow (LIST_TYPE BVI_EXP_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE)))
      bvi_to_display_list bvi_to_display_list_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> NUM --> NUM --> LIST_TYPE BVI_EXP_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE)
    bvi_to_display_lets bvi_to_display_lets_v -/
theorem bvi_to_display_lets_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE)
      (Arrow NUM (Arrow NUM (Arrow (LIST_TYPE BVI_EXP_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE)))) bvi_to_display_lets
      bvi_to_display_lets_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a)) --> DISPLAYLANG_SEXP_TYPE)
    bvi_fun_to_display bvi_fun_to_display_v -/
theorem bvi_fun_to_display_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))) DISPLAYLANG_SEXP_TYPE) bvi_fun_to_display
      bvi_fun_to_display_v := by replayed

/- HOL4: (BOOL --> DISPLAYLANG_SEXP_TYPE) bool_to_display bool_to_display_v -/
theorem bool_to_display_v_thm : Arrow BOOL DISPLAYLANG_SEXP_TYPE bool_to_display bool_to_display_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE STRING_TYPE --> OPTION_TYPE NUM --> STRING_TYPE) attach_name attach_name_v -/
theorem attach_name_v_thm :
    Arrow (SPTREE_SPT_TYPE STRING_TYPE) (Arrow (OPTION_TYPE NUM) STRING_TYPE) attach_name attach_name_v := by replayed

/- HOL4: (AST_T_TYPE --> DISPLAYLANG_SEXP_TYPE) ast_t_to_display ast_t_to_display_v -/
theorem ast_t_to_display_v_thm : Arrow AST_T_TYPE DISPLAYLANG_SEXP_TYPE ast_t_to_display ast_t_to_display_v := by replayed

/- HOL4: (LIST_TYPE AST_T_TYPE --> LIST_TYPE DISPLAYLANG_SEXP_TYPE) ast_t_to_display_list ast_t_to_display_list_v -/
theorem ast_t_to_display_list_v_thm :
    Arrow (LIST_TYPE AST_T_TYPE) (LIST_TYPE DISPLAYLANG_SEXP_TYPE) ast_t_to_display_list ast_t_to_display_list_v := by replayed

/- HOL4: (ARITH_TYPE --> DISPLAYLANG_SEXP_TYPE) arith_to_display arith_to_display_v -/
theorem arith_to_display_v_thm : Arrow ARITH_TYPE DISPLAYLANG_SEXP_TYPE arith_to_display arith_to_display_v := by replayed

/- HOL4: (NUM --> LIST_TYPE STRING_TYPE --> SPTREE_SPT_TYPE STRING_TYPE --> SPTREE_SPT_TYPE STRING_TYPE) add_src_names
    add_src_names_v -/
theorem add_src_names_v_thm :
    Arrow NUM (Arrow (LIST_TYPE STRING_TYPE) (Arrow (SPTREE_SPT_TYPE STRING_TYPE) (SPTREE_SPT_TYPE STRING_TYPE)))
      add_src_names add_src_names_v := by replayed

/- HOL4: (STRING_TYPE --> STRING_TYPE --> STRING_TYPE) add_name_hint add_name_hint_v -/
theorem add_name_hint_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) add_name_hint add_name_hint_v := by replayed

end explorerProg
