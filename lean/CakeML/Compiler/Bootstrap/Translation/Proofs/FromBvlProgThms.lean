import CakeML.Basis.ListProgSaved
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.BviInline
import CakeML.Compiler.Backend.BviLet
import CakeML.Compiler.Backend.BviTailrec
import CakeML.Compiler.Backend.BviTmc
import CakeML.Compiler.Backend.Bvl
import CakeML.Compiler.Backend.BvlConst
import CakeML.Compiler.Backend.BvlHandle
import CakeML.Compiler.Backend.BvlInline
import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DbVars
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Misc.Misc
import CakeML.Prelude.AsmSize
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
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg3
import CakeML.Replay.FromBvlProofs19
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace from_bvlProg
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open backend (from_bvl)
open backend_common (add_annotation add_metadata annotation bool_to_tag bvl_num_stubs bvl_to_bvi_namespaces cons_tag false_tag metadata nil_tag small_enough_int true_tag)
open bvi_inline (bvi_mk_tick canonical_wrapper inline_all inline_exp inline_exps remove_ticks_exp remove_ticks_exps wrapper_ok)
open bvi_tailrec (LAST1 apply_op arg_ty args_from assoc_op check_exp check_op decide_ty dummy from_op get_bin_args has_rec has_rec1 id_from_op index_of is_arith is_const is_rel let_wrap op_eq op_ty op_type opbinargs push_call rewrite scan_expr term_ok term_ok_any term_ok_int to_op try_swap try_update update_context v_ty)
open bvi_tmc (bind bvi_to_cb bvi_to_cb_aux bvi_to_cb_aux_sing call_block call_to_cb cb_to_bvi_worker cb_to_bvi_worker_aux cb_to_bvi_wrapper dest_Cons fill_hole finalise_cons find_call float_call mut_cons optimise_call pure_exp pure_exps pure_op rewrite_worker rewrite_wrapper shift_cb shift_vars subst substs update_cons)
open bvl (mk_tick)
open bvl_const (SmartOp SmartOp1 SmartOp2 SmartOp_flip case_op_const dest_EqualInt dest_simple)
open bvl_handle (LetLet OptionalLetLet SmartLet can_raise can_raise1 compile_any compile_seqs dest_Seq dest_handle_If dest_handle_Let dest_handle_Raise handle_adj_vars handle_adj_vars1 handle_simp handle_simp_list make_handle)
open bvl_inline (dest_op is_small is_small_aux let_op let_op_sing must_inline optimise remove_ticks tick_compile_prog tick_inline tick_inline_all var_list)
open bvl_to_bvi (AllocGlobal_code ConcatByte_code ConcatByte_location FromListByte_code FromListByte_location InitGlobals_code InitGlobals_max ListLength_code ListLength_location SumListLength_code SumListLength_location ToListByte_code ToListByte_location alloc_glob_count bvl_to_bvi_compile_inc_all compile_aux compile_exps compile_int compile_list compile_op compile_single destLet stubs)
open closLang (op)
open db_vars (db_to_set db_to_set_acc db_var_set mk_Union vars_from_list)
open explorerProg (BACKEND_COMMON_ANNOTATION_TYPE BACKEND_COMMON_METADATA_TYPE BVI_EXP_TYPE BVL_EXP_TYPE CLOSLANG_OP_TYPE)
open from_labProg (BACKEND_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open misc (app_list enumerate)
open ml_translator (Arrow BOOL EqualityType INT LIST_TYPE NUM PAIR_TYPE PRECONDITION UNIT_TYPE WORD)
open semanticPrimitives (v)
open std_prelude (APP_LIST_TYPE OPTION_TYPE SUM_TYPE)

/- HOL4: (NUM --> a --> LIST_TYPE a) REPLICATE rich_list_replicate_4_v -/
theorem rich_list_replicate_4_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow a (LIST_TYPE a)) REPLICATE rich_list_replicate_4_v := by replayed

/- HOL4: (NUM --> LIST_TYPE a --> LIST_TYPE (PAIR_TYPE NUM a)) enumerate misc_enumerate_v -/
theorem misc_enumerate_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE (PAIR_TYPE NUM a))) enumerate misc_enumerate_v := by replayed

/- HOL4: (NUM --> LIST_TYPE a --> OPTION_TYPE a) oEL list_oel_3_v -/
theorem list_oel_3_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE a) (OPTION_TYPE a)) oEL list_oel_3_v := by replayed

/- HOL4: ((b --> c --> a) --> LIST_TYPE b --> LIST_TYPE c --> LIST_TYPE a) MAP2 list_map2_2_v -/
theorem list_map2_2_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) :
    Arrow (Arrow b (Arrow c a)) (Arrow (LIST_TYPE b) (Arrow (LIST_TYPE c) (LIST_TYPE a))) MAP2 list_map2_2_v := by replayed

/- HOL4: (LIST_TYPE NUM --> DB_VARS_DB_VAR_SET_TYPE) vars_from_list db_vars_vars_from_list_v -/
theorem db_vars_vars_from_list_v_thm :
    Arrow (LIST_TYPE NUM) DB_VARS_DB_VAR_SET_TYPE vars_from_list db_vars_vars_from_list_v := by replayed

/- HOL4: (DB_VARS_DB_VAR_SET_TYPE --> DB_VARS_DB_VAR_SET_TYPE --> DB_VARS_DB_VAR_SET_TYPE) mk_Union db_vars_mk_union_v -/
theorem db_vars_mk_union_v_thm :
    Arrow DB_VARS_DB_VAR_SET_TYPE (Arrow DB_VARS_DB_VAR_SET_TYPE DB_VARS_DB_VAR_SET_TYPE) mk_Union db_vars_mk_union_v := by replayed

/- HOL4: (DB_VARS_DB_VAR_SET_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) db_to_set db_vars_db_to_set_v -/
theorem db_vars_db_to_set_v_thm :
    Arrow DB_VARS_DB_VAR_SET_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) db_to_set db_vars_db_to_set_v := by replayed

/- HOL4: (NUM --> DB_VARS_DB_VAR_SET_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) db_to_set_acc
    db_vars_db_to_set_acc_v -/
theorem db_vars_db_to_set_acc_v_thm :
    Arrow NUM (Arrow DB_VARS_DB_VAR_SET_TYPE (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)))
      db_to_set_acc db_vars_db_to_set_acc_v := by replayed

/- HOL4: NUM ToListByte_location bvl_to_bvi_tolistbyte_location_v -/
theorem bvl_to_bvi_tolistbyte_location_v_thm : NUM ToListByte_location bvl_to_bvi_tolistbyte_location_v := by replayed

/- HOL4: PAIR_TYPE NUM BVI_EXP_TYPE ToListByte_code bvl_to_bvi_tolistbyte_code_v -/
theorem bvl_to_bvi_tolistbyte_code_v_thm :
    PAIR_TYPE NUM BVI_EXP_TYPE ToListByte_code bvl_to_bvi_tolistbyte_code_v := by replayed

/- HOL4: NUM SumListLength_location bvl_to_bvi_sumlistlength_location_v -/
theorem bvl_to_bvi_sumlistlength_location_v_thm :
    NUM SumListLength_location bvl_to_bvi_sumlistlength_location_v := by replayed

/- HOL4: PAIR_TYPE NUM BVI_EXP_TYPE SumListLength_code bvl_to_bvi_sumlistlength_code_v -/
theorem bvl_to_bvi_sumlistlength_code_v_thm :
    PAIR_TYPE NUM BVI_EXP_TYPE SumListLength_code bvl_to_bvi_sumlistlength_code_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
    stubs bvl_to_bvi_stubs_v -/
theorem bvl_to_bvi_stubs_v_thm :
    Arrow NUM
      (Arrow NUM (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))) stubs
      bvl_to_bvi_stubs_v := by replayed

/- HOL4: NUM ListLength_location bvl_to_bvi_listlength_location_v -/
theorem bvl_to_bvi_listlength_location_v_thm : NUM ListLength_location bvl_to_bvi_listlength_location_v := by replayed

/- HOL4: PAIR_TYPE NUM BVI_EXP_TYPE ListLength_code bvl_to_bvi_listlength_code_v -/
theorem bvl_to_bvi_listlength_code_v_thm :
    PAIR_TYPE NUM BVI_EXP_TYPE ListLength_code bvl_to_bvi_listlength_code_v := by replayed

/- HOL4: NUM InitGlobals_max bvl_to_bvi_initglobals_max_v -/
theorem bvl_to_bvi_initglobals_max_v_thm : NUM InitGlobals_max bvl_to_bvi_initglobals_max_v := by replayed

/- HOL4: (NUM --> NUM --> PAIR_TYPE NUM BVI_EXP_TYPE) InitGlobals_code bvl_to_bvi_initglobals_code_v -/
theorem bvl_to_bvi_initglobals_code_v_thm :
    Arrow NUM (Arrow NUM (PAIR_TYPE NUM BVI_EXP_TYPE)) InitGlobals_code bvl_to_bvi_initglobals_code_v := by replayed

/- HOL4: NUM FromListByte_location bvl_to_bvi_fromlistbyte_location_v -/
theorem bvl_to_bvi_fromlistbyte_location_v_thm :
    NUM FromListByte_location bvl_to_bvi_fromlistbyte_location_v := by replayed

/- HOL4: PAIR_TYPE NUM BVI_EXP_TYPE FromListByte_code bvl_to_bvi_fromlistbyte_code_v -/
theorem bvl_to_bvi_fromlistbyte_code_v_thm :
    PAIR_TYPE NUM BVI_EXP_TYPE FromListByte_code bvl_to_bvi_fromlistbyte_code_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> PAIR_TYPE (LIST_TYPE BVL_EXP_TYPE) BVL_EXP_TYPE) destLet bvl_to_bvi_destlet_v -/
theorem bvl_to_bvi_destlet_v_thm :
    Arrow BVL_EXP_TYPE (PAIR_TYPE (LIST_TYPE BVL_EXP_TYPE) BVL_EXP_TYPE) destLet bvl_to_bvi_destlet_v := by replayed

/- HOL4: NUM ConcatByte_location bvl_to_bvi_concatbyte_location_v -/
theorem bvl_to_bvi_concatbyte_location_v_thm : NUM ConcatByte_location bvl_to_bvi_concatbyte_location_v := by replayed

/- HOL4: PAIR_TYPE NUM BVI_EXP_TYPE ConcatByte_code bvl_to_bvi_concatbyte_code_v -/
theorem bvl_to_bvi_concatbyte_code_v_thm :
    PAIR_TYPE NUM BVI_EXP_TYPE ConcatByte_code bvl_to_bvi_concatbyte_code_v := by replayed

/- HOL4: (NUM --> BVL_TO_BVI_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   PAIR_TYPE NUM
     (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
        (PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
           (PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE)) (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))))) compile
    bvl_to_bvi_compile_v -/
theorem bvl_to_bvi_compile_v_thm :
    Arrow NUM
      (Arrow BVL_TO_BVI_CONFIG_TYPE
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
          (PAIR_TYPE NUM
            (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
              (PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
                (PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE)) (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))))))
      bvl_to_bvi.compile bvl_to_bvi_compile_v := by replayed

/- HOL4: (NUM --> PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a)) -->
   PAIR_TYPE (APP_LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a)))) NUM) compile_single
    bvl_to_bvi_compile_single_v -/
theorem bvl_to_bvi_compile_single_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a)))
        (PAIR_TYPE (APP_LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a)))) NUM))
      compile_single bvl_to_bvi_compile_single_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   PAIR_TYPE NUM
     (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))) NUM))
    compile_prog bvl_to_bvi_compile_prog_v -/
theorem bvl_to_bvi_compile_prog_v_thm :
    Arrow NUM
      (Arrow NUM
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
          (PAIR_TYPE NUM
            (PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
              NUM))))
      bvl_to_bvi.compile_prog bvl_to_bvi_compile_prog_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> LIST_TYPE BVI_EXP_TYPE --> BVI_EXP_TYPE) compile_op bvl_to_bvi_compile_op_v -/
theorem bvl_to_bvi_compile_op_v_thm :
    Arrow CLOSLANG_OP_TYPE (Arrow (LIST_TYPE BVI_EXP_TYPE) BVI_EXP_TYPE) compile_op bvl_to_bvi_compile_op_v := by replayed

/- HOL4: (NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))) -->
   PAIR_TYPE (APP_LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a)))) NUM) compile_list
    bvl_to_bvi_compile_list_v -/
theorem bvl_to_bvi_compile_list_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))))
        (PAIR_TYPE (APP_LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a)))) NUM))
      compile_list bvl_to_bvi_compile_list_v := by replayed

/- HOL4: (INT --> BVI_EXP_TYPE) compile_int bvl_to_bvi_compile_int_v -/
theorem bvl_to_bvi_compile_int_v_thm : Arrow INT BVI_EXP_TYPE compile_int bvl_to_bvi_compile_int_v := by replayed

/- HOL4: (NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))) -->
   PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))))) compile_inc
    bvl_to_bvi_compile_inc_v -/
theorem bvl_to_bvi_compile_inc_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))))
        (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))))))
      bvl_to_bvi.compile_inc bvl_to_bvi_compile_inc_v := by replayed

/- HOL4: (NUM --> LIST_TYPE BVL_EXP_TYPE -->
   PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) (PAIR_TYPE (APP_LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM BVI_EXP_TYPE))) NUM))
    compile_exps bvl_to_bvi_compile_exps_v -/
theorem bvl_to_bvi_compile_exps_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE BVL_EXP_TYPE)
        (PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) (PAIR_TYPE (APP_LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM BVI_EXP_TYPE))) NUM)))
      compile_exps bvl_to_bvi_compile_exps_v := by replayed

/- HOL4: (PAIR_TYPE NUM (PAIR_TYPE a BVI_EXP_TYPE) --> APP_LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE a BVI_EXP_TYPE))) compile_aux
    bvl_to_bvi_compile_aux_v -/
theorem bvl_to_bvi_compile_aux_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (PAIR_TYPE NUM (PAIR_TYPE a BVI_EXP_TYPE)) (APP_LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE a BVI_EXP_TYPE)))
      compile_aux bvl_to_bvi_compile_aux_v := by replayed

/- HOL4: (BVL_TO_BVI_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   PAIR_TYPE BVL_TO_BVI_CONFIG_TYPE
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))
    bvl_to_bvi_compile_inc_all bvl_to_bvi_bvl_to_bvi_compile_inc_all_v -/
theorem bvl_to_bvi_bvl_to_bvi_compile_inc_all_v_thm :
    Arrow BVL_TO_BVI_CONFIG_TYPE
      (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
        (PAIR_TYPE BVL_TO_BVI_CONFIG_TYPE
          (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))))
      bvl_to_bvi_compile_inc_all bvl_to_bvi_bvl_to_bvi_compile_inc_all_v := by replayed

/- HOL4: PAIR_TYPE NUM BVI_EXP_TYPE AllocGlobal_code bvl_to_bvi_allocglobal_code_v -/
theorem bvl_to_bvi_allocglobal_code_v_thm :
    PAIR_TYPE NUM BVI_EXP_TYPE AllocGlobal_code bvl_to_bvi_allocglobal_code_v := by replayed

/- HOL4: (LIST_TYPE BVL_EXP_TYPE --> NUM) alloc_glob_count bvl_to_bvi_alloc_glob_count_v -/
theorem bvl_to_bvi_alloc_glob_count_v_thm :
    Arrow (LIST_TYPE BVL_EXP_TYPE) NUM alloc_glob_count bvl_to_bvi_alloc_glob_count_v := by replayed

/- HOL4: (NUM --> BVL_EXP_TYPE --> BVL_EXP_TYPE) mk_tick bvl_mk_tick_v -/
theorem bvl_mk_tick_v_thm : Arrow NUM (Arrow BVL_EXP_TYPE BVL_EXP_TYPE) mk_tick bvl_mk_tick_v := by replayed

/- HOL4: (NUM --> LIST_TYPE BVL_EXP_TYPE --> LIST_TYPE a --> BOOL) var_list bvl_inline_var_list_v -/
theorem bvl_inline_var_list_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE BVL_EXP_TYPE) (Arrow (LIST_TYPE a) BOOL)) var_list bvl_inline_var_list_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE (PAIR_TYPE a BVL_EXP_TYPE) --> LIST_TYPE BVL_EXP_TYPE --> LIST_TYPE BVL_EXP_TYPE) tick_inline
    bvl_inline_tick_inline_v -/
theorem bvl_inline_tick_inline_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE (PAIR_TYPE a BVL_EXP_TYPE)) (Arrow (LIST_TYPE BVL_EXP_TYPE) (LIST_TYPE BVL_EXP_TYPE))
      tick_inline bvl_inline_tick_inline_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))) -->
   PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))))) tick_inline_all
    bvl_inline_tick_inline_all_v -/
theorem bvl_inline_tick_inline_all_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))))
          (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))))
            (PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
              (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))))))))
      tick_inline_all bvl_inline_tick_inline_all_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))) -->
   PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))))) tick_compile_prog
    bvl_inline_tick_compile_prog_v -/
theorem bvl_inline_tick_compile_prog_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))))
          (PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
            (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a)))))))
      tick_compile_prog bvl_inline_tick_compile_prog_v := by replayed

/- HOL4: (LIST_TYPE BVL_EXP_TYPE --> LIST_TYPE BVL_EXP_TYPE) remove_ticks bvl_inline_remove_ticks_v -/
theorem bvl_inline_remove_ticks_v_thm :
    Arrow (LIST_TYPE BVL_EXP_TYPE) (LIST_TYPE BVL_EXP_TYPE) remove_ticks bvl_inline_remove_ticks_v := by replayed

/- HOL4:  [.]
(Eq BOOL v8 --> Eq NUM v7 --> Eq (PAIR_TYPE a (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE b))) v9 -->
   PAIR_TYPE a (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE b))) optimise bvl_inline_optimise_v -/
theorem bvl_inline_optimise_v_thm {α β : Type} [Nonempty α] [Nonempty β] (v8 : Prop) (v7 : Nat) (v9 : α × Nat × bvl.exp × β) (a : α → v → Prop) (b : β → v → Prop) :
    PRECONDITION (bvl_inline_optimise_side v8 v7 v9) →
      Arrow (ml_translator.Eq BOOL v8)
        (Arrow (ml_translator.Eq NUM v7)
          (Arrow (ml_translator.Eq (PAIR_TYPE a (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE b))) v9)
            (PAIR_TYPE a (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE b)))))
        optimise bvl_inline_optimise_v := by replayed

/- HOL4: (NUM --> NUM --> BVL_EXP_TYPE --> BOOL) must_inline bvl_inline_must_inline_v -/
theorem bvl_inline_must_inline_v_thm :
    Arrow NUM (Arrow NUM (Arrow BVL_EXP_TYPE BOOL)) must_inline bvl_inline_must_inline_v := by replayed

/- HOL4: (LIST_TYPE BVL_EXP_TYPE --> LIST_TYPE BVL_EXP_TYPE) let_op bvl_inline_let_op_v -/
theorem bvl_inline_let_op_v_thm :
    Arrow (LIST_TYPE BVL_EXP_TYPE) (LIST_TYPE BVL_EXP_TYPE) let_op bvl_inline_let_op_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> BVL_EXP_TYPE) let_op_sing bvl_inline_let_op_sing_v -/
theorem bvl_inline_let_op_sing_v_thm : Arrow BVL_EXP_TYPE BVL_EXP_TYPE let_op_sing bvl_inline_let_op_sing_v := by replayed

/- HOL4: (NUM --> BVL_EXP_TYPE --> BOOL) is_small bvl_inline_is_small_v -/
theorem bvl_inline_is_small_v_thm : Arrow NUM (Arrow BVL_EXP_TYPE BOOL) is_small bvl_inline_is_small_v := by replayed

/- HOL4: (NUM --> LIST_TYPE BVL_EXP_TYPE --> NUM) is_small_aux bvl_inline_is_small_aux_v -/
theorem bvl_inline_is_small_aux_v_thm :
    Arrow NUM (Arrow (LIST_TYPE BVL_EXP_TYPE) NUM) is_small_aux bvl_inline_is_small_aux_v := by replayed

/- HOL4: (NUM --> LIST_TYPE BVL_EXP_TYPE --> BOOL) is_rec bvl_inline_is_rec_v -/
theorem bvl_inline_is_rec_v_thm :
    Arrow NUM (Arrow (LIST_TYPE BVL_EXP_TYPE) BOOL) bvl_inline.is_rec bvl_inline_is_rec_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> LIST_TYPE a --> OPTION_TYPE CLOSLANG_OP_TYPE) dest_op bvl_inline_dest_op_v -/
theorem bvl_inline_dest_op_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow BVL_EXP_TYPE (Arrow (LIST_TYPE a) (OPTION_TYPE CLOSLANG_OP_TYPE)) dest_op bvl_inline_dest_op_v := by replayed

/- HOL4: (NUM --> BOOL --> NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))) -->
   PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))))) compile_prog bvl_inline_compile_prog_v -/
theorem bvl_inline_compile_prog_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow BOOL
        (Arrow NUM
          (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))))
            (PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
              (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))))))))
      bvl_inline.compile_prog bvl_inline_compile_prog_v := by replayed

/- HOL4: (NUM --> BOOL --> NUM --> SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))) -->
   PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))))) compile_inc bvl_inline_compile_inc_v -/
theorem bvl_inline_compile_inc_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow BOOL
        (Arrow NUM
          (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
            (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a))))
              (PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
                (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE a)))))))))
      bvl_inline.compile_inc bvl_inline_compile_inc_v := by replayed

/- HOL4: (LIST_TYPE BVL_EXP_TYPE --> BVL_EXP_TYPE --> BVL_EXP_TYPE) SmartLet bvl_handle_smartlet_v -/
theorem bvl_handle_smartlet_v_thm :
    Arrow (LIST_TYPE BVL_EXP_TYPE) (Arrow BVL_EXP_TYPE BVL_EXP_TYPE) SmartLet bvl_handle_smartlet_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> NUM --> DB_VARS_DB_VAR_SET_TYPE --> NUM --> NUM --> BOOL -->
   PAIR_TYPE (LIST_TYPE BVL_EXP_TYPE) (PAIR_TYPE DB_VARS_DB_VAR_SET_TYPE (PAIR_TYPE NUM BOOL))) OptionalLetLet
    bvl_handle_optionalletlet_v -/
theorem bvl_handle_optionalletlet_v_thm :
    Arrow BVL_EXP_TYPE
      (Arrow NUM
        (Arrow DB_VARS_DB_VAR_SET_TYPE
          (Arrow NUM
            (Arrow NUM
              (Arrow BOOL
                (PAIR_TYPE (LIST_TYPE BVL_EXP_TYPE) (PAIR_TYPE DB_VARS_DB_VAR_SET_TYPE (PAIR_TYPE NUM BOOL))))))))
      OptionalLetLet bvl_handle_optionalletlet_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> BVL_EXP_TYPE --> NUM --> BVL_EXP_TYPE) make_handle bvl_handle_make_handle_v -/
theorem bvl_handle_make_handle_v_thm :
    Arrow BVL_EXP_TYPE (Arrow BVL_EXP_TYPE (Arrow NUM BVL_EXP_TYPE)) make_handle bvl_handle_make_handle_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE a --> BVL_EXP_TYPE --> BVL_EXP_TYPE) LetLet bvl_handle_letlet_v -/
theorem bvl_handle_letlet_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (SPTREE_SPT_TYPE a) (Arrow BVL_EXP_TYPE BVL_EXP_TYPE)) LetLet bvl_handle_letlet_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> BVL_EXP_TYPE) handle_simp bvl_handle_handle_simp_v -/
theorem bvl_handle_handle_simp_v_thm : Arrow BVL_EXP_TYPE BVL_EXP_TYPE handle_simp bvl_handle_handle_simp_v := by replayed

/- HOL4: (LIST_TYPE BVL_EXP_TYPE --> LIST_TYPE BVL_EXP_TYPE) handle_simp_list bvl_handle_handle_simp_list_v -/
theorem bvl_handle_handle_simp_list_v_thm :
    Arrow (LIST_TYPE BVL_EXP_TYPE) (LIST_TYPE BVL_EXP_TYPE) handle_simp_list bvl_handle_handle_simp_list_v := by replayed

/- HOL4: (NUM --> NUM --> BVL_EXP_TYPE --> BVL_EXP_TYPE) handle_adj_vars bvl_handle_handle_adj_vars_v -/
theorem bvl_handle_handle_adj_vars_v_thm :
    Arrow NUM (Arrow NUM (Arrow BVL_EXP_TYPE BVL_EXP_TYPE)) handle_adj_vars bvl_handle_handle_adj_vars_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE BVL_EXP_TYPE --> LIST_TYPE BVL_EXP_TYPE) handle_adj_vars1 bvl_handle_handle_adj_vars1_v -/
theorem bvl_handle_handle_adj_vars1_v_thm :
    Arrow NUM (Arrow NUM (Arrow (LIST_TYPE BVL_EXP_TYPE) (LIST_TYPE BVL_EXP_TYPE))) handle_adj_vars1
      bvl_handle_handle_adj_vars1_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> OPTION_TYPE (PAIR_TYPE BVL_EXP_TYPE BVL_EXP_TYPE)) dest_Seq bvl_handle_dest_seq_v -/
theorem bvl_handle_dest_seq_v_thm :
    Arrow BVL_EXP_TYPE (OPTION_TYPE (PAIR_TYPE BVL_EXP_TYPE BVL_EXP_TYPE)) dest_Seq bvl_handle_dest_seq_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> OPTION_TYPE BVL_EXP_TYPE) dest_handle_Raise bvl_handle_dest_handle_raise_v -/
theorem bvl_handle_dest_handle_raise_v_thm :
    Arrow BVL_EXP_TYPE (OPTION_TYPE BVL_EXP_TYPE) dest_handle_Raise bvl_handle_dest_handle_raise_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> OPTION_TYPE (PAIR_TYPE (LIST_TYPE BVL_EXP_TYPE) BVL_EXP_TYPE)) dest_handle_Let
    bvl_handle_dest_handle_let_v -/
theorem bvl_handle_dest_handle_let_v_thm :
    Arrow BVL_EXP_TYPE (OPTION_TYPE (PAIR_TYPE (LIST_TYPE BVL_EXP_TYPE) BVL_EXP_TYPE)) dest_handle_Let
      bvl_handle_dest_handle_let_v := by replayed

/- HOL4: (BVL_EXP_TYPE -->
   OPTION_TYPE
     (SUM_TYPE (PAIR_TYPE BVL_EXP_TYPE (PAIR_TYPE BVL_EXP_TYPE BVL_EXP_TYPE))
        (PAIR_TYPE BVL_EXP_TYPE (PAIR_TYPE BVL_EXP_TYPE BVL_EXP_TYPE)))) dest_handle_If bvl_handle_dest_handle_if_v -/
theorem bvl_handle_dest_handle_if_v_thm :
    Arrow BVL_EXP_TYPE
      (OPTION_TYPE
        (SUM_TYPE (PAIR_TYPE BVL_EXP_TYPE (PAIR_TYPE BVL_EXP_TYPE BVL_EXP_TYPE))
          (PAIR_TYPE BVL_EXP_TYPE (PAIR_TYPE BVL_EXP_TYPE BVL_EXP_TYPE))))
      dest_handle_If bvl_handle_dest_handle_if_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE BVL_EXP_TYPE -->
   PAIR_TYPE (LIST_TYPE BVL_EXP_TYPE) (PAIR_TYPE DB_VARS_DB_VAR_SET_TYPE (PAIR_TYPE NUM BOOL))) compile
    bvl_handle_compile_v -/
theorem bvl_handle_compile_v_thm :
    Arrow NUM
      (Arrow NUM
        (Arrow (LIST_TYPE BVL_EXP_TYPE)
          (PAIR_TYPE (LIST_TYPE BVL_EXP_TYPE) (PAIR_TYPE DB_VARS_DB_VAR_SET_TYPE (PAIR_TYPE NUM BOOL)))))
      bvl_handle.compile bvl_handle_compile_v := by replayed

/- HOL4: (NUM --> BVL_EXP_TYPE --> OPTION_TYPE BVL_EXP_TYPE --> BVL_EXP_TYPE) compile_seqs bvl_handle_compile_seqs_v -/
theorem bvl_handle_compile_seqs_v_thm :
    Arrow NUM (Arrow BVL_EXP_TYPE (Arrow (OPTION_TYPE BVL_EXP_TYPE) BVL_EXP_TYPE)) compile_seqs bvl_handle_compile_seqs_v := by replayed

/- HOL4: (NUM --> NUM --> BVL_EXP_TYPE --> BVL_EXP_TYPE) compile_exp bvl_handle_compile_exp_v -/
theorem bvl_handle_compile_exp_v_thm :
    Arrow NUM (Arrow NUM (Arrow BVL_EXP_TYPE BVL_EXP_TYPE)) bvl_handle.compile_exp bvl_handle_compile_exp_v := by replayed

/- HOL4: (BOOL --> NUM --> NUM --> BVL_EXP_TYPE --> BVL_EXP_TYPE) compile_any bvl_handle_compile_any_v -/
theorem bvl_handle_compile_any_v_thm :
    Arrow BOOL (Arrow NUM (Arrow NUM (Arrow BVL_EXP_TYPE BVL_EXP_TYPE))) compile_any bvl_handle_compile_any_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> BOOL) can_raise bvl_handle_can_raise_v -/
theorem bvl_handle_can_raise_v_thm : Arrow BVL_EXP_TYPE BOOL can_raise bvl_handle_can_raise_v := by replayed

/- HOL4: (LIST_TYPE BVL_EXP_TYPE --> BOOL) can_raise1 bvl_handle_can_raise1_v -/
theorem bvl_handle_can_raise1_v_thm : Arrow (LIST_TYPE BVL_EXP_TYPE) BOOL can_raise1 bvl_handle_can_raise1_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> LIST_TYPE BVL_EXP_TYPE --> BVL_EXP_TYPE) SmartOp bvl_const_smartop_v -/
theorem bvl_const_smartop_v_thm :
    Arrow CLOSLANG_OP_TYPE (Arrow (LIST_TYPE BVL_EXP_TYPE) BVL_EXP_TYPE) SmartOp bvl_const_smartop_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> BVL_EXP_TYPE --> BVL_EXP_TYPE -->
   PAIR_TYPE CLOSLANG_OP_TYPE (PAIR_TYPE BVL_EXP_TYPE BVL_EXP_TYPE)) SmartOp_flip bvl_const_smartop_flip_v -/
theorem bvl_const_smartop_flip_v_thm :
    Arrow CLOSLANG_OP_TYPE
      (Arrow BVL_EXP_TYPE (Arrow BVL_EXP_TYPE (PAIR_TYPE CLOSLANG_OP_TYPE (PAIR_TYPE BVL_EXP_TYPE BVL_EXP_TYPE))))
      SmartOp_flip bvl_const_smartop_flip_v := by replayed

/- HOL4: (PAIR_TYPE CLOSLANG_OP_TYPE (PAIR_TYPE BVL_EXP_TYPE BVL_EXP_TYPE) --> BVL_EXP_TYPE) SmartOp2 bvl_const_smartop2_v -/
theorem bvl_const_smartop2_v_thm :
    Arrow (PAIR_TYPE CLOSLANG_OP_TYPE (PAIR_TYPE BVL_EXP_TYPE BVL_EXP_TYPE)) BVL_EXP_TYPE SmartOp2 bvl_const_smartop2_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> BVL_EXP_TYPE --> BVL_EXP_TYPE) SmartOp1 bvl_const_smartop1_v -/
theorem bvl_const_smartop1_v_thm :
    Arrow CLOSLANG_OP_TYPE (Arrow BVL_EXP_TYPE BVL_EXP_TYPE) SmartOp1 bvl_const_smartop1_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> LIST_TYPE a --> OPTION_TYPE BVL_EXP_TYPE) extract bvl_const_extract_v -/
theorem bvl_const_extract_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow BVL_EXP_TYPE (Arrow (LIST_TYPE a) (OPTION_TYPE BVL_EXP_TYPE)) bvl_const.extract bvl_const_extract_v := by replayed

/- HOL4: (LIST_TYPE BVL_EXP_TYPE --> LIST_TYPE (OPTION_TYPE BVL_EXP_TYPE)) extract_list bvl_const_extract_list_v -/
theorem bvl_const_extract_list_v_thm :
    Arrow (LIST_TYPE BVL_EXP_TYPE) (LIST_TYPE (OPTION_TYPE BVL_EXP_TYPE)) bvl_const.extract_list bvl_const_extract_list_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> OPTION_TYPE INT) dest_simple bvl_const_dest_simple_v -/
theorem bvl_const_dest_simple_v_thm :
    Arrow BVL_EXP_TYPE (OPTION_TYPE INT) dest_simple bvl_const_dest_simple_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> OPTION_TYPE INT) dest_EqualInt bvl_const_dest_equalint_v -/
theorem bvl_const_dest_equalint_v_thm :
    Arrow CLOSLANG_OP_TYPE (OPTION_TYPE INT) dest_EqualInt bvl_const_dest_equalint_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> BVL_EXP_TYPE) delete_var bvl_const_delete_var_v -/
theorem bvl_const_delete_var_v_thm :
    Arrow BVL_EXP_TYPE BVL_EXP_TYPE bvl_const.delete_var bvl_const_delete_var_v := by replayed

/- HOL4: (LIST_TYPE (OPTION_TYPE BVL_EXP_TYPE) --> LIST_TYPE BVL_EXP_TYPE --> LIST_TYPE BVL_EXP_TYPE) compile
    bvl_const_compile_v -/
theorem bvl_const_compile_v_thm :
    Arrow (LIST_TYPE (OPTION_TYPE BVL_EXP_TYPE)) (Arrow (LIST_TYPE BVL_EXP_TYPE) (LIST_TYPE BVL_EXP_TYPE))
      bvl_const.compile bvl_const_compile_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> BVL_EXP_TYPE) compile_exp bvl_const_compile_exp_v -/
theorem bvl_const_compile_exp_v_thm :
    Arrow BVL_EXP_TYPE BVL_EXP_TYPE bvl_const.compile_exp bvl_const_compile_exp_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> OPTION_TYPE (PAIR_TYPE CLOSLANG_OP_TYPE (PAIR_TYPE BVL_EXP_TYPE INT))) case_op_const
    bvl_const_case_op_const_v -/
theorem bvl_const_case_op_const_v_thm :
    Arrow BVL_EXP_TYPE (OPTION_TYPE (PAIR_TYPE CLOSLANG_OP_TYPE (PAIR_TYPE BVL_EXP_TYPE INT))) case_op_const
      bvl_const_case_op_const_v := by replayed

/- HOL4: (BOOL --> BVL_EXP_TYPE) Bool bvl_bool_v -/
theorem bvl_bool_v_thm : Arrow BOOL BVL_EXP_TYPE bvl.Bool bvl_bool_v := by replayed

/- HOL4: (BVI_EXP_TYPE --> BVI_EXP_TYPE --> BVI_EXP_TYPE --> BVI_EXP_TYPE) update_cons bvi_tmc_update_cons_v -/
theorem bvi_tmc_update_cons_v_thm :
    Arrow BVI_EXP_TYPE (Arrow BVI_EXP_TYPE (Arrow BVI_EXP_TYPE BVI_EXP_TYPE)) update_cons bvi_tmc_update_cons_v := by replayed

/- HOL4: (LIST_TYPE BVI_EXP_TYPE --> LIST_TYPE BVI_EXP_TYPE -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) (LIST_TYPE NUM))) substs bvi_tmc_substs_v -/
theorem bvi_tmc_substs_v_thm :
    Arrow (LIST_TYPE BVI_EXP_TYPE)
      (Arrow (LIST_TYPE BVI_EXP_TYPE) (OPTION_TYPE (PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) (LIST_TYPE NUM)))) substs
      bvi_tmc_substs_v := by replayed

/- HOL4: (LIST_TYPE BVI_EXP_TYPE --> BVI_EXP_TYPE --> OPTION_TYPE (PAIR_TYPE BVI_EXP_TYPE (LIST_TYPE NUM))) subst
    bvi_tmc_subst_v -/
theorem bvi_tmc_subst_v_thm :
    Arrow (LIST_TYPE BVI_EXP_TYPE) (Arrow BVI_EXP_TYPE (OPTION_TYPE (PAIR_TYPE BVI_EXP_TYPE (LIST_TYPE NUM)))) subst
      bvi_tmc_subst_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM --> LIST_TYPE NUM) shift_vars bvi_tmc_shift_vars_v -/
theorem bvi_tmc_shift_vars_v_thm :
    Arrow NUM (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) shift_vars bvi_tmc_shift_vars_v := by replayed

/- HOL4: (NUM --> BVI_TMC_CALL_BLOCK_TYPE --> BVI_TMC_CALL_BLOCK_TYPE) shift_cb bvi_tmc_shift_cb_v -/
theorem bvi_tmc_shift_cb_v_thm :
    Arrow NUM (Arrow BVI_TMC_CALL_BLOCK_TYPE BVI_TMC_CALL_BLOCK_TYPE) shift_cb bvi_tmc_shift_cb_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> BVI_EXP_TYPE --> OPTION_TYPE BVI_EXP_TYPE) rewrite_wrapper bvi_tmc_rewrite_wrapper_v -/
theorem bvi_tmc_rewrite_wrapper_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow BVI_EXP_TYPE (OPTION_TYPE BVI_EXP_TYPE)))) rewrite_wrapper
      bvi_tmc_rewrite_wrapper_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> NUM --> BVI_EXP_TYPE --> BVI_EXP_TYPE) rewrite_worker bvi_tmc_rewrite_worker_v -/
theorem bvi_tmc_rewrite_worker_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (Arrow BVI_EXP_TYPE BVI_EXP_TYPE))))) rewrite_worker
      bvi_tmc_rewrite_worker_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> LIST_TYPE a --> BOOL) pure_op bvi_tmc_pure_op_v -/
theorem bvi_tmc_pure_op_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow CLOSLANG_OP_TYPE (Arrow (LIST_TYPE a) BOOL) pure_op bvi_tmc_pure_op_v := by replayed

/- HOL4: (NUM --> LIST_TYPE BVI_EXP_TYPE --> BOOL) pure_exps bvi_tmc_pure_exps_v -/
theorem bvi_tmc_pure_exps_v_thm :
    Arrow NUM (Arrow (LIST_TYPE BVI_EXP_TYPE) BOOL) pure_exps bvi_tmc_pure_exps_v := by replayed

/- HOL4: (NUM --> BVI_EXP_TYPE --> BOOL) pure_exp bvi_tmc_pure_exp_v -/
theorem bvi_tmc_pure_exp_v_thm : Arrow NUM (Arrow BVI_EXP_TYPE BOOL) pure_exp bvi_tmc_pure_exp_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE NUM --> BVI_EXP_TYPE --> BVI_EXP_TYPE --> BVI_EXP_TYPE) optimise_call
    bvi_tmc_optimise_call_v -/
theorem bvi_tmc_optimise_call_v_thm :
    Arrow NUM (Arrow NUM (Arrow (LIST_TYPE NUM) (Arrow BVI_EXP_TYPE (Arrow BVI_EXP_TYPE BVI_EXP_TYPE)))) optimise_call
      bvi_tmc_optimise_call_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM --> LIST_TYPE NUM --> BVI_EXP_TYPE) mut_cons bvi_tmc_mut_cons_v -/
theorem bvi_tmc_mut_cons_v_thm :
    Arrow NUM (Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) BVI_EXP_TYPE)) mut_cons bvi_tmc_mut_cons_v := by replayed

/- HOL4: (NUM --> BVI_EXP_TYPE --> OPTION_TYPE BVI_EXP_TYPE) inline bvi_tmc_inline_v -/
theorem bvi_tmc_inline_v_thm :
    Arrow NUM (Arrow BVI_EXP_TYPE (OPTION_TYPE BVI_EXP_TYPE)) bvi_tmc.inline bvi_tmc_inline_v := by replayed

/- HOL4: (NUM --> NUM --> BVI_EXP_TYPE --> OPTION_TYPE BVI_EXP_TYPE) float_call bvi_tmc_float_call_v -/
theorem bvi_tmc_float_call_v_thm :
    Arrow NUM (Arrow NUM (Arrow BVI_EXP_TYPE (OPTION_TYPE BVI_EXP_TYPE))) float_call bvi_tmc_float_call_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE BVI_EXP_TYPE --> NUM --> OPTION_TYPE NUM) find_call bvi_tmc_find_call_v -/
theorem bvi_tmc_find_call_v_thm :
    Arrow NUM (Arrow NUM (Arrow (LIST_TYPE BVI_EXP_TYPE) (Arrow NUM (OPTION_TYPE NUM)))) find_call bvi_tmc_find_call_v := by replayed

/- HOL4: (NUM --> BVI_EXP_TYPE) finalise_cons bvi_tmc_finalise_cons_v -/
theorem bvi_tmc_finalise_cons_v_thm : Arrow NUM BVI_EXP_TYPE finalise_cons bvi_tmc_finalise_cons_v := by replayed

/- HOL4: (NUM --> NUM --> BVI_EXP_TYPE --> BVI_EXP_TYPE) fill_hole bvi_tmc_fill_hole_v -/
theorem bvi_tmc_fill_hole_v_thm :
    Arrow NUM (Arrow NUM (Arrow BVI_EXP_TYPE BVI_EXP_TYPE)) fill_hole bvi_tmc_fill_hole_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> OPTION_TYPE NUM) dest_Cons bvi_tmc_dest_cons_v -/
theorem bvi_tmc_dest_cons_v_thm : Arrow CLOSLANG_OP_TYPE (OPTION_TYPE NUM) dest_Cons bvi_tmc_dest_cons_v := by replayed

/- HOL4: (BOOL --> NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))
    compile_prog bvi_tmc_compile_prog_v -/
theorem bvi_tmc_compile_prog_v_thm :
    Arrow BOOL
      (Arrow NUM
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
          (PAIR_TYPE NUM
            (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))))
      bvi_tmc.compile_prog bvi_tmc_compile_prog_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> BVI_EXP_TYPE --> OPTION_TYPE (PAIR_TYPE BVI_EXP_TYPE BVI_EXP_TYPE)) compile_exp
    bvi_tmc_compile_exp_v -/
theorem bvi_tmc_compile_exp_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow BVI_EXP_TYPE (OPTION_TYPE (PAIR_TYPE BVI_EXP_TYPE BVI_EXP_TYPE)))))
      bvi_tmc.compile_exp bvi_tmc_compile_exp_v := by replayed

/- HOL4: (NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))
    compile_each bvi_tmc_compile_each_v -/
theorem bvi_tmc_compile_each_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
        (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))))
      bvi_tmc.compile_each bvi_tmc_compile_each_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM --> BVI_TMC_CALL_BLOCK_TYPE --> LIST_TYPE NUM --> NUM --> BVI_EXP_TYPE) cb_to_bvi_wrapper
    bvi_tmc_cb_to_bvi_wrapper_v -/
theorem bvi_tmc_cb_to_bvi_wrapper_v_thm :
    Arrow NUM (Arrow (LIST_TYPE NUM) (Arrow BVI_TMC_CALL_BLOCK_TYPE (Arrow (LIST_TYPE NUM) (Arrow NUM BVI_EXP_TYPE))))
      cb_to_bvi_wrapper bvi_tmc_cb_to_bvi_wrapper_v := by replayed

/- HOL4: (BVI_TMC_CALL_BLOCK_TYPE --> NUM --> NUM --> NUM --> BVI_EXP_TYPE) cb_to_bvi_worker bvi_tmc_cb_to_bvi_worker_v -/
theorem bvi_tmc_cb_to_bvi_worker_v_thm :
    Arrow BVI_TMC_CALL_BLOCK_TYPE (Arrow NUM (Arrow NUM (Arrow NUM BVI_EXP_TYPE))) cb_to_bvi_worker
      bvi_tmc_cb_to_bvi_worker_v := by replayed

/- HOL4: (BVI_TMC_CALL_BLOCK_TYPE --> NUM --> NUM --> NUM --> BVI_EXP_TYPE) cb_to_bvi_worker_aux bvi_tmc_cb_to_bvi_worker_aux_v -/
theorem bvi_tmc_cb_to_bvi_worker_aux_v_thm :
    Arrow BVI_TMC_CALL_BLOCK_TYPE (Arrow NUM (Arrow NUM (Arrow NUM BVI_EXP_TYPE))) cb_to_bvi_worker_aux
      bvi_tmc_cb_to_bvi_worker_aux_v := by replayed

/- HOL4:  [..]
(b --> NUM --> OPTION_TYPE b --> LIST_TYPE a --> OPTION_TYPE c -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE a) BVI_TMC_CALL_BLOCK_TYPE)) call_to_cb bvi_tmc_call_to_cb_v -/
theorem bvi_tmc_call_to_cb_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) :
    EqualityType b →
      EqualityType c →
        Arrow b
          (Arrow NUM
            (Arrow (OPTION_TYPE b)
              (Arrow (LIST_TYPE a)
                (Arrow (OPTION_TYPE c) (OPTION_TYPE (PAIR_TYPE (LIST_TYPE a) BVI_TMC_CALL_BLOCK_TYPE))))))
          call_to_cb bvi_tmc_call_to_cb_v := by replayed

/- HOL4: (NUM --> NUM --> BVI_EXP_TYPE --> OPTION_TYPE (PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) BVI_TMC_CALL_BLOCK_TYPE)) bvi_to_cb
    bvi_tmc_bvi_to_cb_v -/
theorem bvi_tmc_bvi_to_cb_v_thm :
    Arrow NUM (Arrow NUM (Arrow BVI_EXP_TYPE (OPTION_TYPE (PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) BVI_TMC_CALL_BLOCK_TYPE))))
      bvi_to_cb bvi_tmc_bvi_to_cb_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE BVI_EXP_TYPE -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) (SUM_TYPE (LIST_TYPE NUM) BVI_TMC_CALL_BLOCK_TYPE))) bvi_to_cb_aux
    bvi_tmc_bvi_to_cb_aux_v -/
theorem bvi_tmc_bvi_to_cb_aux_v_thm :
    Arrow NUM
      (Arrow NUM
        (Arrow NUM
          (Arrow (LIST_TYPE BVI_EXP_TYPE)
            (OPTION_TYPE (PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) (SUM_TYPE (LIST_TYPE NUM) BVI_TMC_CALL_BLOCK_TYPE))))))
      bvi_to_cb_aux bvi_tmc_bvi_to_cb_aux_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> BVI_EXP_TYPE -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) (SUM_TYPE (LIST_TYPE NUM) BVI_TMC_CALL_BLOCK_TYPE)))
    bvi_to_cb_aux_sing bvi_tmc_bvi_to_cb_aux_sing_v -/
theorem bvi_tmc_bvi_to_cb_aux_sing_v_thm :
    Arrow NUM
      (Arrow NUM
        (Arrow NUM
          (Arrow BVI_EXP_TYPE
            (OPTION_TYPE (PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) (SUM_TYPE (LIST_TYPE NUM) BVI_TMC_CALL_BLOCK_TYPE))))))
      bvi_to_cb_aux_sing bvi_tmc_bvi_to_cb_aux_sing_v := by replayed

/- HOL4: (NUM --> LIST_TYPE a --> PAIR_TYPE (LIST_TYPE NUM) NUM) bind bvi_tmc_bind_v -/
theorem bvi_tmc_bind_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE a) (PAIR_TYPE (LIST_TYPE NUM) NUM)) bvi_tmc.bind bvi_tmc_bind_v := by replayed

/- HOL4: (BVI_TAILREC_V_TY_TYPE --> LIST_TYPE BVI_TAILREC_V_TY_TYPE --> BVI_EXP_TYPE --> BVI_EXP_TYPE -->
   LIST_TYPE BVI_TAILREC_V_TY_TYPE) update_context bvi_tailrec_update_context_v -/
theorem bvi_tailrec_update_context_v_thm :
    Arrow BVI_TAILREC_V_TY_TYPE
      (Arrow (LIST_TYPE BVI_TAILREC_V_TY_TYPE)
        (Arrow BVI_EXP_TYPE (Arrow BVI_EXP_TYPE (LIST_TYPE BVI_TAILREC_V_TY_TYPE))))
      update_context bvi_tailrec_update_context_v := by replayed

/- HOL4: (BVI_TAILREC_V_TY_TYPE --> OPTION_TYPE NUM --> LIST_TYPE BVI_TAILREC_V_TY_TYPE --> LIST_TYPE BVI_TAILREC_V_TY_TYPE)
    try_update bvi_tailrec_try_update_v -/
theorem bvi_tailrec_try_update_v_thm :
    Arrow BVI_TAILREC_V_TY_TYPE
      (Arrow (OPTION_TYPE NUM) (Arrow (LIST_TYPE BVI_TAILREC_V_TY_TYPE) (LIST_TYPE BVI_TAILREC_V_TY_TYPE))) try_update
      bvi_tailrec_try_update_v := by replayed

/- HOL4: (NUM --> BVI_TAILREC_ASSOC_OP_TYPE --> BVI_EXP_TYPE --> BVI_EXP_TYPE) try_swap bvi_tailrec_try_swap_v -/
theorem bvi_tailrec_try_swap_v_thm :
    Arrow NUM (Arrow BVI_TAILREC_ASSOC_OP_TYPE (Arrow BVI_EXP_TYPE BVI_EXP_TYPE)) try_swap bvi_tailrec_try_swap_v := by replayed

/- HOL4: (BVI_TAILREC_ASSOC_OP_TYPE --> CLOSLANG_OP_TYPE) to_op bvi_tailrec_to_op_v -/
theorem bvi_tailrec_to_op_v_thm : Arrow BVI_TAILREC_ASSOC_OP_TYPE CLOSLANG_OP_TYPE to_op bvi_tailrec_to_op_v := by replayed

/- HOL4: (LIST_TYPE BVI_TAILREC_V_TY_TYPE --> BVI_TAILREC_V_TY_TYPE --> BVI_EXP_TYPE --> BOOL) term_ok bvi_tailrec_term_ok_v -/
theorem bvi_tailrec_term_ok_v_thm :
    Arrow (LIST_TYPE BVI_TAILREC_V_TY_TYPE) (Arrow BVI_TAILREC_V_TY_TYPE (Arrow BVI_EXP_TYPE BOOL)) term_ok
      bvi_tailrec_term_ok_v := by replayed

/- HOL4: (LIST_TYPE BVI_TAILREC_V_TY_TYPE --> BVI_EXP_TYPE --> BOOL) term_ok_int bvi_tailrec_term_ok_int_v -/
theorem bvi_tailrec_term_ok_int_v_thm :
    Arrow (LIST_TYPE BVI_TAILREC_V_TY_TYPE) (Arrow BVI_EXP_TYPE BOOL) term_ok_int bvi_tailrec_term_ok_int_v := by replayed

/- HOL4: (LIST_TYPE BVI_TAILREC_V_TY_TYPE --> BOOL --> BVI_EXP_TYPE --> BOOL) term_ok_any bvi_tailrec_term_ok_any_v -/
theorem bvi_tailrec_term_ok_any_v_thm :
    Arrow (LIST_TYPE BVI_TAILREC_V_TY_TYPE) (Arrow BOOL (Arrow BVI_EXP_TYPE BOOL)) term_ok_any bvi_tailrec_term_ok_any_v := by replayed

/- HOL4: (LIST_TYPE BVI_TAILREC_V_TY_TYPE --> NUM --> LIST_TYPE BVI_EXP_TYPE -->
   LIST_TYPE
     (PAIR_TYPE (LIST_TYPE BVI_TAILREC_V_TY_TYPE)
        (PAIR_TYPE BVI_TAILREC_V_TY_TYPE (PAIR_TYPE BOOL (OPTION_TYPE BVI_TAILREC_ASSOC_OP_TYPE))))) scan_expr
    bvi_tailrec_scan_expr_v -/
theorem bvi_tailrec_scan_expr_v_thm :
    Arrow (LIST_TYPE BVI_TAILREC_V_TY_TYPE)
      (Arrow NUM
        (Arrow (LIST_TYPE BVI_EXP_TYPE)
          (LIST_TYPE
            (PAIR_TYPE (LIST_TYPE BVI_TAILREC_V_TY_TYPE)
              (PAIR_TYPE BVI_TAILREC_V_TY_TYPE (PAIR_TYPE BOOL (OPTION_TYPE BVI_TAILREC_ASSOC_OP_TYPE)))))))
      scan_expr bvi_tailrec_scan_expr_v := by replayed

/- HOL4: (NUM --> NUM --> BVI_TAILREC_ASSOC_OP_TYPE --> NUM --> LIST_TYPE BVI_TAILREC_V_TY_TYPE --> BVI_EXP_TYPE -->
   PAIR_TYPE BOOL BVI_EXP_TYPE) rewrite bvi_tailrec_rewrite_v -/
theorem bvi_tailrec_rewrite_v_thm :
    Arrow NUM
      (Arrow NUM
        (Arrow BVI_TAILREC_ASSOC_OP_TYPE
          (Arrow NUM (Arrow (LIST_TYPE BVI_TAILREC_V_TY_TYPE) (Arrow BVI_EXP_TYPE (PAIR_TYPE BOOL BVI_EXP_TYPE))))))
      rewrite bvi_tailrec_rewrite_v := by replayed

/- HOL4: (NUM --> BVI_TAILREC_ASSOC_OP_TYPE --> NUM --> BVI_EXP_TYPE -->
   OPTION_TYPE (PAIR_TYPE NUM (PAIR_TYPE a (PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) (OPTION_TYPE BVI_EXP_TYPE)))) -->
   BVI_EXP_TYPE) push_call bvi_tailrec_push_call_v -/
theorem bvi_tailrec_push_call_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow BVI_TAILREC_ASSOC_OP_TYPE
        (Arrow NUM
          (Arrow BVI_EXP_TYPE
            (Arrow
              (OPTION_TYPE (PAIR_TYPE NUM (PAIR_TYPE a (PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) (OPTION_TYPE BVI_EXP_TYPE)))))
              BVI_EXP_TYPE))))
      push_call bvi_tailrec_push_call_v := by replayed

/- HOL4: (BVI_TAILREC_ASSOC_OP_TYPE --> BVI_EXP_TYPE --> OPTION_TYPE (PAIR_TYPE BVI_EXP_TYPE BVI_EXP_TYPE)) opbinargs
    bvi_tailrec_opbinargs_v -/
theorem bvi_tailrec_opbinargs_v_thm :
    Arrow BVI_TAILREC_ASSOC_OP_TYPE (Arrow BVI_EXP_TYPE (OPTION_TYPE (PAIR_TYPE BVI_EXP_TYPE BVI_EXP_TYPE))) opbinargs
      bvi_tailrec_opbinargs_v := by replayed

/- HOL4: (BVI_TAILREC_ASSOC_OP_TYPE --> BVI_TAILREC_V_TY_TYPE) op_type bvi_tailrec_op_type_v -/
theorem bvi_tailrec_op_type_v_thm :
    Arrow BVI_TAILREC_ASSOC_OP_TYPE BVI_TAILREC_V_TY_TYPE op_type bvi_tailrec_op_type_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> BVI_TAILREC_V_TY_TYPE) op_ty bvi_tailrec_op_ty_v -/
theorem bvi_tailrec_op_ty_v_thm : Arrow CLOSLANG_OP_TYPE BVI_TAILREC_V_TY_TYPE op_ty bvi_tailrec_op_ty_v := by replayed

/- HOL4: (BVI_TAILREC_ASSOC_OP_TYPE --> BVI_EXP_TYPE --> BOOL) op_eq bvi_tailrec_op_eq_v -/
theorem bvi_tailrec_op_eq_v_thm :
    Arrow BVI_TAILREC_ASSOC_OP_TYPE (Arrow BVI_EXP_TYPE BOOL) op_eq bvi_tailrec_op_eq_v := by replayed

/- HOL4: (NUM --> BVI_EXP_TYPE --> BVI_EXP_TYPE --> BVI_EXP_TYPE) let_wrap bvi_tailrec_let_wrap_v -/
theorem bvi_tailrec_let_wrap_v_thm :
    Arrow NUM (Arrow BVI_EXP_TYPE (Arrow BVI_EXP_TYPE BVI_EXP_TYPE)) let_wrap bvi_tailrec_let_wrap_v := by replayed

/- HOL4: (LIST_TYPE a --> OPTION_TYPE a) LAST1 bvi_tailrec_last1_v -/
theorem bvi_tailrec_last1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (OPTION_TYPE a) LAST1 bvi_tailrec_last1_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> BOOL) is_rel bvi_tailrec_is_rel_v -/
theorem bvi_tailrec_is_rel_v_thm : Arrow CLOSLANG_OP_TYPE BOOL is_rel bvi_tailrec_is_rel_v := by replayed

/- HOL4: (NUM --> BVI_EXP_TYPE --> BOOL) is_rec bvi_tailrec_is_rec_v -/
theorem bvi_tailrec_is_rec_v_thm :
    Arrow NUM (Arrow BVI_EXP_TYPE BOOL) bvi_tailrec.is_rec bvi_tailrec_is_rec_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> BOOL) is_const bvi_tailrec_is_const_v -/
theorem bvi_tailrec_is_const_v_thm : Arrow CLOSLANG_OP_TYPE BOOL is_const bvi_tailrec_is_const_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> BOOL) is_arith bvi_tailrec_is_arith_v -/
theorem bvi_tailrec_is_arith_v_thm : Arrow CLOSLANG_OP_TYPE BOOL is_arith bvi_tailrec_is_arith_v := by replayed

/- HOL4: (BVI_EXP_TYPE --> OPTION_TYPE NUM) index_of bvi_tailrec_index_of_v -/
theorem bvi_tailrec_index_of_v_thm : Arrow BVI_EXP_TYPE (OPTION_TYPE NUM) index_of bvi_tailrec_index_of_v := by replayed

/- HOL4: (BVI_TAILREC_ASSOC_OP_TYPE --> BVI_EXP_TYPE) id_from_op bvi_tailrec_id_from_op_v -/
theorem bvi_tailrec_id_from_op_v_thm :
    Arrow BVI_TAILREC_ASSOC_OP_TYPE BVI_EXP_TYPE id_from_op bvi_tailrec_id_from_op_v := by replayed

/- HOL4: (NUM --> LIST_TYPE BVI_EXP_TYPE --> BOOL) has_rec bvi_tailrec_has_rec_v -/
theorem bvi_tailrec_has_rec_v_thm :
    Arrow NUM (Arrow (LIST_TYPE BVI_EXP_TYPE) BOOL) has_rec bvi_tailrec_has_rec_v := by replayed

/- HOL4: (NUM --> BVI_EXP_TYPE --> BOOL) has_rec1 bvi_tailrec_has_rec1_v -/
theorem bvi_tailrec_has_rec1_v_thm : Arrow NUM (Arrow BVI_EXP_TYPE BOOL) has_rec1 bvi_tailrec_has_rec1_v := by replayed

/- HOL4: (BVI_EXP_TYPE --> OPTION_TYPE (PAIR_TYPE BVI_EXP_TYPE BVI_EXP_TYPE)) get_bin_args bvi_tailrec_get_bin_args_v -/
theorem bvi_tailrec_get_bin_args_v_thm :
    Arrow BVI_EXP_TYPE (OPTION_TYPE (PAIR_TYPE BVI_EXP_TYPE BVI_EXP_TYPE)) get_bin_args bvi_tailrec_get_bin_args_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> BVI_TAILREC_ASSOC_OP_TYPE) from_op bvi_tailrec_from_op_v -/
theorem bvi_tailrec_from_op_v_thm :
    Arrow CLOSLANG_OP_TYPE BVI_TAILREC_ASSOC_OP_TYPE from_op bvi_tailrec_from_op_v := by replayed

/- HOL4: BVI_EXP_TYPE dummy bvi_tailrec_dummy_v -/
theorem bvi_tailrec_dummy_v_thm : BVI_EXP_TYPE dummy bvi_tailrec_dummy_v := by replayed

/- HOL4: (BVI_TAILREC_V_TY_TYPE --> BVI_TAILREC_V_TY_TYPE --> BVI_TAILREC_V_TY_TYPE) decide_ty bvi_tailrec_decide_ty_v -/
theorem bvi_tailrec_decide_ty_v_thm :
    Arrow BVI_TAILREC_V_TY_TYPE (Arrow BVI_TAILREC_V_TY_TYPE BVI_TAILREC_V_TY_TYPE) decide_ty bvi_tailrec_decide_ty_v := by replayed

/- HOL4: (BOOL --> NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))
    compile_prog bvi_tailrec_compile_prog_v -/
theorem bvi_tailrec_compile_prog_v_thm :
    Arrow BOOL
      (Arrow NUM
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
          (PAIR_TYPE NUM
            (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))))
      bvi_tailrec.compile_prog bvi_tailrec_compile_prog_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> BVI_EXP_TYPE --> OPTION_TYPE (PAIR_TYPE BVI_EXP_TYPE BVI_EXP_TYPE)) compile_exp
    bvi_tailrec_compile_exp_v -/
theorem bvi_tailrec_compile_exp_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow BVI_EXP_TYPE (OPTION_TYPE (PAIR_TYPE BVI_EXP_TYPE BVI_EXP_TYPE)))))
      bvi_tailrec.compile_exp bvi_tailrec_compile_exp_v := by replayed

/- HOL4: (NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))
    compile_each bvi_tailrec_compile_each_v -/
theorem bvi_tailrec_compile_each_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
        (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))))
      bvi_tailrec.compile_each bvi_tailrec_compile_each_v := by replayed

/- HOL4: (LIST_TYPE BVI_TAILREC_V_TY_TYPE --> BVI_TAILREC_ASSOC_OP_TYPE --> NUM --> BVI_EXP_TYPE --> OPTION_TYPE BVI_EXP_TYPE)
    check_op bvi_tailrec_check_op_v -/
theorem bvi_tailrec_check_op_v_thm :
    Arrow (LIST_TYPE BVI_TAILREC_V_TY_TYPE)
      (Arrow BVI_TAILREC_ASSOC_OP_TYPE (Arrow NUM (Arrow BVI_EXP_TYPE (OPTION_TYPE BVI_EXP_TYPE)))) check_op
      bvi_tailrec_check_op_v := by replayed

/- HOL4: (NUM --> NUM --> BVI_EXP_TYPE --> OPTION_TYPE BVI_TAILREC_ASSOC_OP_TYPE) check_exp bvi_tailrec_check_exp_v -/
theorem bvi_tailrec_check_exp_v_thm :
    Arrow NUM (Arrow NUM (Arrow BVI_EXP_TYPE (OPTION_TYPE BVI_TAILREC_ASSOC_OP_TYPE))) check_exp bvi_tailrec_check_exp_v := by replayed

/- HOL4: (BVI_EXP_TYPE -->
   OPTION_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) (OPTION_TYPE BVI_EXP_TYPE)))))
    args_from bvi_tailrec_args_from_v -/
theorem bvi_tailrec_args_from_v_thm :
    Arrow BVI_EXP_TYPE
      (OPTION_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE BVI_EXP_TYPE) (OPTION_TYPE BVI_EXP_TYPE)))))
      args_from bvi_tailrec_args_from_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> BVI_TAILREC_V_TY_TYPE) arg_ty bvi_tailrec_arg_ty_v -/
theorem bvi_tailrec_arg_ty_v_thm : Arrow CLOSLANG_OP_TYPE BVI_TAILREC_V_TY_TYPE arg_ty bvi_tailrec_arg_ty_v := by replayed

/- HOL4: (BVI_TAILREC_ASSOC_OP_TYPE --> BVI_EXP_TYPE --> BVI_EXP_TYPE --> BVI_EXP_TYPE) apply_op bvi_tailrec_apply_op_v -/
theorem bvi_tailrec_apply_op_v_thm :
    Arrow BVI_TAILREC_ASSOC_OP_TYPE (Arrow BVI_EXP_TYPE (Arrow BVI_EXP_TYPE BVI_EXP_TYPE)) apply_op bvi_tailrec_apply_op_v := by replayed

/- HOL4: (BVI_EXP_TYPE --> LIST_TYPE a --> NUM) extract bvi_let_extract_v -/
theorem bvi_let_extract_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow BVI_EXP_TYPE (Arrow (LIST_TYPE a) NUM) bvi_let.extract bvi_let_extract_v := by replayed

/- HOL4: (LIST_TYPE BVI_EXP_TYPE --> LIST_TYPE NUM) extract_list bvi_let_extract_list_v -/
theorem bvi_let_extract_list_v_thm :
    Arrow (LIST_TYPE BVI_EXP_TYPE) (LIST_TYPE NUM) bvi_let.extract_list bvi_let_extract_list_v := by replayed

/- HOL4: (BVI_EXP_TYPE --> BVI_EXP_TYPE) delete_var bvi_let_delete_var_v -/
theorem bvi_let_delete_var_v_thm : Arrow BVI_EXP_TYPE BVI_EXP_TYPE bvi_let.delete_var bvi_let_delete_var_v := by replayed

/- HOL4: (LIST_TYPE NUM --> NUM --> LIST_TYPE BVI_EXP_TYPE --> LIST_TYPE BVI_EXP_TYPE) compile bvi_let_compile_v -/
theorem bvi_let_compile_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow NUM (Arrow (LIST_TYPE BVI_EXP_TYPE) (LIST_TYPE BVI_EXP_TYPE))) bvi_let.compile
      bvi_let_compile_v := by replayed

/- HOL4: (BVI_EXP_TYPE --> BVI_EXP_TYPE) compile_exp bvi_let_compile_exp_v -/
theorem bvi_let_compile_exp_v_thm :
    Arrow BVI_EXP_TYPE BVI_EXP_TYPE bvi_let.compile_exp bvi_let_compile_exp_v := by replayed

/- HOL4: (NUM --> NUM --> BVI_EXP_TYPE --> BOOL) wrapper_ok bvi_inline_wrapper_ok_v -/
theorem bvi_inline_wrapper_ok_v_thm :
    Arrow NUM (Arrow NUM (Arrow BVI_EXP_TYPE BOOL)) wrapper_ok bvi_inline_wrapper_ok_v := by replayed

/- HOL4: (LIST_TYPE BVI_EXP_TYPE --> LIST_TYPE BVI_EXP_TYPE) remove_ticks_exps bvi_inline_remove_ticks_exps_v -/
theorem bvi_inline_remove_ticks_exps_v_thm :
    Arrow (LIST_TYPE BVI_EXP_TYPE) (LIST_TYPE BVI_EXP_TYPE) remove_ticks_exps bvi_inline_remove_ticks_exps_v := by replayed

/- HOL4: (BVI_EXP_TYPE --> BVI_EXP_TYPE) remove_ticks_exp bvi_inline_remove_ticks_exp_v -/
theorem bvi_inline_remove_ticks_exp_v_thm :
    Arrow BVI_EXP_TYPE BVI_EXP_TYPE remove_ticks_exp bvi_inline_remove_ticks_exp_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE) --> LIST_TYPE BVI_EXP_TYPE --> LIST_TYPE BVI_EXP_TYPE) inline_exps
    bvi_inline_inline_exps_v -/
theorem bvi_inline_inline_exps_v_thm :
    Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE)) (Arrow (LIST_TYPE BVI_EXP_TYPE) (LIST_TYPE BVI_EXP_TYPE))
      inline_exps bvi_inline_inline_exps_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE) --> BVI_EXP_TYPE --> BVI_EXP_TYPE) inline_exp bvi_inline_inline_exp_v -/
theorem bvi_inline_inline_exp_v_thm :
    Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE)) (Arrow BVI_EXP_TYPE BVI_EXP_TYPE) inline_exp
      bvi_inline_inline_exp_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))) -->
   PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE))
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))))) inline_all bvi_inline_inline_all_v -/
theorem bvi_inline_inline_all_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE))
      (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))))
        (PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE))
          (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))))))
      inline_all bvi_inline_inline_all_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))) -->
   PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE))
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))))) compile_prog bvi_inline_compile_prog_v -/
theorem bvi_inline_compile_prog_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))))
      (PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE))
        (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a)))))
      bvi_inline.compile_prog bvi_inline_compile_prog_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))) -->
   PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE))
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))))) compile_inc bvi_inline_compile_inc_v -/
theorem bvi_inline_compile_inc_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE))
      (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))))
        (PAIR_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE))
          (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))))))
      bvi_inline.compile_inc bvi_inline_compile_inc_v := by replayed

/- HOL4: (NUM --> NUM --> BVI_EXP_TYPE --> BOOL) canonical_wrapper bvi_inline_canonical_wrapper_v -/
theorem bvi_inline_canonical_wrapper_v_thm :
    Arrow NUM (Arrow NUM (Arrow BVI_EXP_TYPE BOOL)) canonical_wrapper bvi_inline_canonical_wrapper_v := by replayed

/- HOL4: (NUM --> BVI_EXP_TYPE --> BVI_EXP_TYPE) bvi_mk_tick bvi_inline_bvi_mk_tick_v -/
theorem bvi_inline_bvi_mk_tick_v_thm :
    Arrow NUM (Arrow BVI_EXP_TYPE BVI_EXP_TYPE) bvi_mk_tick bvi_inline_bvi_mk_tick_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))) from_bvl
    backend_from_bvl_v -/
theorem backend_from_bvl_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BACKEND_CONFIG_TYPE
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
          (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))))
      from_bvl backend_from_bvl_v := by replayed

/- HOL4: NUM true_tag backend_common_true_tag_v -/
theorem backend_common_true_tag_v_thm : NUM true_tag backend_common_true_tag_v := by replayed

/- HOL4: (INT --> BOOL) small_enough_int backend_common_small_enough_int_v -/
theorem backend_common_small_enough_int_v_thm :
    Arrow INT BOOL small_enough_int backend_common_small_enough_int_v := by replayed

/- HOL4: NUM nil_tag backend_common_nil_tag_v -/
theorem backend_common_nil_tag_v_thm : NUM nil_tag backend_common_nil_tag_v := by replayed

/- HOL4: NUM false_tag backend_common_false_tag_v -/
theorem backend_common_false_tag_v_thm : NUM false_tag backend_common_false_tag_v := by replayed

/- HOL4: NUM cons_tag backend_common_cons_tag_v -/
theorem backend_common_cons_tag_v_thm : NUM cons_tag backend_common_cons_tag_v := by replayed

/- HOL4: NUM bvl_to_bvi_namespaces backend_common_bvl_to_bvi_namespaces_v -/
theorem backend_common_bvl_to_bvi_namespaces_v_thm :
    NUM bvl_to_bvi_namespaces backend_common_bvl_to_bvi_namespaces_v := by replayed

/- HOL4: NUM bvl_num_stubs backend_common_bvl_num_stubs_v -/
theorem backend_common_bvl_num_stubs_v_thm : NUM bvl_num_stubs backend_common_bvl_num_stubs_v := by replayed

/- HOL4: (BOOL --> NUM) bool_to_tag backend_common_bool_to_tag_v -/
theorem backend_common_bool_to_tag_v_thm : Arrow BOOL NUM bool_to_tag backend_common_bool_to_tag_v := by replayed

/- HOL4: (d --> LIST_TYPE (PAIR_TYPE a (PAIR_TYPE b c)) --> LIST_TYPE (PAIR_TYPE a (PAIR_TYPE b (PAIR_TYPE c d)))) add_metadata
    backend_common_add_metadata_v -/
theorem backend_common_add_metadata_v_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (d : δ → v → Prop) (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow d (Arrow (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE b c))) (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE b (PAIR_TYPE c d)))))
      add_metadata backend_common_add_metadata_v := by replayed

/- HOL4: (BACKEND_COMMON_ANNOTATION_TYPE --> BACKEND_COMMON_METADATA_TYPE --> BACKEND_COMMON_METADATA_TYPE) add_annotation
    backend_common_add_annotation_v -/
theorem backend_common_add_annotation_v_thm :
    Arrow BACKEND_COMMON_ANNOTATION_TYPE (Arrow BACKEND_COMMON_METADATA_TYPE BACKEND_COMMON_METADATA_TYPE) add_annotation
      backend_common_add_annotation_v := by replayed

end from_bvlProg
