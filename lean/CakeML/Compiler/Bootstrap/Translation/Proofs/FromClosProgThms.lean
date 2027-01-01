import CakeML.Basis.ListProgSaved
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Bvl
import CakeML.Compiler.Backend.BvlJump
import CakeML.Compiler.Backend.ClosAnnotate
import CakeML.Compiler.Backend.ClosCall
import CakeML.Compiler.Backend.ClosFvs
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.ClosLetop
import CakeML.Compiler.Backend.ClosMti
import CakeML.Compiler.Backend.ClosNumber
import CakeML.Compiler.Backend.ClosOp
import CakeML.Compiler.Backend.ClosTicks
import CakeML.Compiler.Backend.ClosToBvl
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
import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg3
import CakeML.Replay.FromClosProofs24
import CakeML.Replay.FromClosProofs25
import CakeML.Replay.FromClosProofs26
import CakeML.Replay.FromClosProofs27
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace from_closProg
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open backend (from_clos)
open backend_common (clos_tag_shift closure_tag empty_metadata metadata mk_cons partial_app_tag tra tuple_tag)
open bvl_jump (Jump JumpList)
open closLang (const const_part op pure pure_op)
open clos_annotate (alt_free annotate const_0 get_var no_overlap shift shifted_env)
open clos_call (GENLIST_Var calls calls_list code_list cond_call_compile_inc insert_each)
open clos_fvs (remove_fvs)
open clos_known (clos_approx clos_gen_noinline contains_closures dec_inline_factor decide_inline gO_destApx get_size_sc get_size_sc_aux globalOpt inliningDecision isGlobal known known_compile_inc known_op known_static_conf merge_tup mk_Ticks option_upd_val_spt option_val_approx_spt reset_inline_factor val_approx)
open clos_letop (dest_op let_op var_list)
open clos_mti (collect_apps collect_args cond_mti_compile_inc intro_multi)
open clos_number (ignore_table renumber_code_locs renumber_code_locs_list)
open clos_op (ConjList MakeBool MakeInt SmartOp SmartOp' cons_op dest_Cons dest_Const dest_Constant dest_ElemAt dest_LenEq dest_Op dest_Op_Consts dest_Op_Nil dest_TagEq dest_TagLenEq dont_lift eq_any eq_direct eq_direct_const eq_direct_constant eq_direct_nil eq_op eq_pure eq_pure_list int_op is_Var lift_exps)
open clos_ticks (remove_ticks)
open clos_to_bvl (add_part add_parts add_parts_list build_aux build_recc_lets chain_exps clos_to_bvl_compile_inc code_for_recc_case code_merge code_sort code_split compile_common compile_const compile_exps compile_op compile_prog extract_name force_thunk_code free_let generate_generic_app generate_partial_app_closure_fn generic_app_fn_location init_code init_globals mk_cl_call mk_const mk_el mk_label num_added_globals num_stubs part_hash partial_app_fn_location partial_app_fn_location_code partial_app_label_table_loc recc_Let recc_Let0 recc_Lets)
open db_vars (db_var_set has_var list_mk_Union vars_to_list)
open explorerProg (BACKEND_COMMON_METADATA_TYPE BACKEND_COMMON_TRA_TYPE BVL_EXP_TYPE CLOSLANG_CONST_PART_TYPE CLOSLANG_CONST_TYPE CLOSLANG_EXP_TYPE CLOSLANG_OP_TYPE)
open from_bvlProg (DB_VARS_DB_VAR_SET_TYPE)
open from_labProg (BACKEND_CONFIG_TYPE CLOS_KNOWN_CONFIG_TYPE CLOS_KNOWN_VAL_APPROX_TYPE CLOS_TO_BVL_CONFIG_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open misc (app_list zlookup)
open ml_translator (Arrow BOOL EqualityType INT LIST_TYPE NUM PAIR_TYPE PRECONDITION UNIT_TYPE WORD)
open semanticPrimitives (v)
open sptree (fromList)
open std_prelude (APP_LIST_TYPE OPTION_TYPE)

/- HOL4: (LIST_TYPE a --> SPTREE_SPT_TYPE a) fromList sptree_fromlist_1_v -/
theorem sptree_fromlist_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (SPTREE_SPT_TYPE a) fromList sptree_fromlist_1_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> NUM --> NUM) zlookup misc_zlookup_v -/
theorem misc_zlookup_v_thm : Arrow (SPTREE_SPT_TYPE NUM) (Arrow NUM NUM) zlookup misc_zlookup_v := by replayed

/- HOL4: ((a --> b --> BOOL) --> LIST_TYPE a --> LIST_TYPE b --> BOOL) LIST_REL list_list_rel_v -/
theorem list_list_rel_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE b) BOOL)) LIST_REL list_list_rel_v := by replayed

/- HOL4: (DB_VARS_DB_VAR_SET_TYPE --> LIST_TYPE NUM) vars_to_list db_vars_vars_to_list_v -/
theorem db_vars_vars_to_list_v_thm :
    Arrow DB_VARS_DB_VAR_SET_TYPE (LIST_TYPE NUM) vars_to_list db_vars_vars_to_list_v := by replayed

/- HOL4: (LIST_TYPE DB_VARS_DB_VAR_SET_TYPE --> DB_VARS_DB_VAR_SET_TYPE) list_mk_Union db_vars_list_mk_union_v -/
theorem db_vars_list_mk_union_v_thm :
    Arrow (LIST_TYPE DB_VARS_DB_VAR_SET_TYPE) DB_VARS_DB_VAR_SET_TYPE list_mk_Union db_vars_list_mk_union_v := by replayed

/- HOL4: (NUM --> DB_VARS_DB_VAR_SET_TYPE --> BOOL) has_var db_vars_has_var_v -/
theorem db_vars_has_var_v_thm : Arrow NUM (Arrow DB_VARS_DB_VAR_SET_TYPE BOOL) has_var db_vars_has_var_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> BOOL) pure closlang_pure_v -/
theorem closlang_pure_v_thm : Arrow CLOSLANG_EXP_TYPE BOOL closLang.pure closlang_pure_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> BOOL) pure_op closlang_pure_op_v -/
theorem closlang_pure_op_v_thm : Arrow CLOSLANG_OP_TYPE BOOL pure_op closlang_pure_op_v := by replayed

/- HOL4:  [.]
(Eq NUM v3 --> Eq (LIST_TYPE NUM) v4 --> Eq NUM v2 --> Eq BVL_EXP_TYPE v5 --> BVL_EXP_TYPE) recc_Lets
    clos_to_bvl_recc_lets_v -/
theorem clos_to_bvl_recc_lets_v_thm (v3 : Nat) (v4 : List Nat) (v2 : Nat) (v5 : bvl.exp) :
    PRECONDITION (clos_to_bvl_recc_lets_side v3 v4 v2 v5) →
      Arrow (ml_translator.Eq NUM v3)
        (Arrow (ml_translator.Eq (LIST_TYPE NUM) v4)
          (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq BVL_EXP_TYPE v5) BVL_EXP_TYPE)))
        recc_Lets clos_to_bvl_recc_lets_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> BVL_EXP_TYPE) recc_Let clos_to_bvl_recc_let_v -/
theorem clos_to_bvl_recc_let_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM BVL_EXP_TYPE)) recc_Let clos_to_bvl_recc_let_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> BVL_EXP_TYPE) recc_Let0 clos_to_bvl_recc_let0_v -/
theorem clos_to_bvl_recc_let0_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM BVL_EXP_TYPE)) recc_Let0 clos_to_bvl_recc_let0_v := by replayed

/- HOL4: NUM partial_app_label_table_loc clos_to_bvl_partial_app_label_table_loc_v -/
theorem clos_to_bvl_partial_app_label_table_loc_v_thm :
    NUM partial_app_label_table_loc clos_to_bvl_partial_app_label_table_loc_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM) partial_app_fn_location clos_to_bvl_partial_app_fn_location_v -/
theorem clos_to_bvl_partial_app_fn_location_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM NUM)) partial_app_fn_location clos_to_bvl_partial_app_fn_location_v := by replayed

/- HOL4: (a --> BVL_EXP_TYPE --> BVL_EXP_TYPE --> BVL_EXP_TYPE) partial_app_fn_location_code
    clos_to_bvl_partial_app_fn_location_code_v -/
theorem clos_to_bvl_partial_app_fn_location_code_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a (Arrow BVL_EXP_TYPE (Arrow BVL_EXP_TYPE BVL_EXP_TYPE)) partial_app_fn_location_code
      clos_to_bvl_partial_app_fn_location_code_v := by replayed

/- HOL4: (CLOSLANG_CONST_PART_TYPE --> NUM) part_hash clos_to_bvl_part_hash_v -/
theorem clos_to_bvl_part_hash_v_thm : Arrow CLOSLANG_CONST_PART_TYPE NUM part_hash clos_to_bvl_part_hash_v := by replayed

/- HOL4: (NUM --> NUM) num_stubs clos_to_bvl_num_stubs_v -/
theorem clos_to_bvl_num_stubs_v_thm : Arrow NUM NUM num_stubs clos_to_bvl_num_stubs_v := by replayed

/- HOL4: NUM num_added_globals clos_to_bvl_num_added_globals_v -/
theorem clos_to_bvl_num_added_globals_v_thm : NUM num_added_globals clos_to_bvl_num_added_globals_v := by replayed

/- HOL4: (NUM --> BVL_EXP_TYPE) mk_label clos_to_bvl_mk_label_v -/
theorem clos_to_bvl_mk_label_v_thm : Arrow NUM BVL_EXP_TYPE mk_label clos_to_bvl_mk_label_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> BVL_EXP_TYPE --> BVL_EXP_TYPE) mk_el clos_to_bvl_mk_el_v -/
theorem clos_to_bvl_mk_el_v_thm :
    Arrow BVL_EXP_TYPE (Arrow BVL_EXP_TYPE BVL_EXP_TYPE) mk_el clos_to_bvl_mk_el_v := by replayed

/- HOL4: (NUM --> BVL_EXP_TYPE) mk_const clos_to_bvl_mk_const_v -/
theorem clos_to_bvl_mk_const_v_thm : Arrow NUM BVL_EXP_TYPE mk_const clos_to_bvl_mk_const_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> LIST_TYPE BVL_EXP_TYPE --> BVL_EXP_TYPE) mk_cl_call clos_to_bvl_mk_cl_call_v -/
theorem clos_to_bvl_mk_cl_call_v_thm :
    Arrow BVL_EXP_TYPE (Arrow (LIST_TYPE BVL_EXP_TYPE) BVL_EXP_TYPE) mk_cl_call clos_to_bvl_mk_cl_call_v := by replayed

/- HOL4: (NUM --> NUM --> BVL_EXP_TYPE) init_globals clos_to_bvl_init_globals_v -/
theorem clos_to_bvl_init_globals_v_thm :
    Arrow NUM (Arrow NUM BVL_EXP_TYPE) init_globals clos_to_bvl_init_globals_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE)) init_code clos_to_bvl_init_code_v -/
theorem clos_to_bvl_init_code_v_thm :
    Arrow NUM (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE)) init_code clos_to_bvl_init_code_v := by replayed

/- HOL4: (a --> a) generic_app_fn_location clos_to_bvl_generic_app_fn_location_v -/
theorem clos_to_bvl_generic_app_fn_location_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a a generic_app_fn_location clos_to_bvl_generic_app_fn_location_v := by replayed

/- HOL4: (NUM --> NUM --> BVL_EXP_TYPE) generate_partial_app_closure_fn clos_to_bvl_generate_partial_app_closure_fn_v -/
theorem clos_to_bvl_generate_partial_app_closure_fn_v_thm :
    Arrow NUM (Arrow NUM BVL_EXP_TYPE) generate_partial_app_closure_fn clos_to_bvl_generate_partial_app_closure_fn_v := by replayed

/- HOL4: (a --> NUM --> BVL_EXP_TYPE) generate_generic_app clos_to_bvl_generate_generic_app_v -/
theorem clos_to_bvl_generate_generic_app_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a (Arrow NUM BVL_EXP_TYPE) generate_generic_app clos_to_bvl_generate_generic_app_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> NUM --> LIST_TYPE BVL_EXP_TYPE) free_let clos_to_bvl_free_let_v -/
theorem clos_to_bvl_free_let_v_thm :
    Arrow BVL_EXP_TYPE (Arrow NUM (LIST_TYPE BVL_EXP_TYPE)) free_let clos_to_bvl_free_let_v := by replayed

/- HOL4: BVL_EXP_TYPE force_thunk_code clos_to_bvl_force_thunk_code_v -/
theorem clos_to_bvl_force_thunk_code_v_thm : BVL_EXP_TYPE force_thunk_code clos_to_bvl_force_thunk_code_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> PAIR_TYPE NUM (LIST_TYPE CLOSLANG_EXP_TYPE)) extract_name clos_to_bvl_extract_name_v -/
theorem clos_to_bvl_extract_name_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (PAIR_TYPE NUM (LIST_TYPE CLOSLANG_EXP_TYPE)) extract_name
      clos_to_bvl_extract_name_v := by replayed

/- HOL4: (CLOS_TO_BVL_CONFIG_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE -->
   PAIR_TYPE CLOS_TO_BVL_CONFIG_TYPE
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))) compile
    clos_to_bvl_compile_v -/
theorem clos_to_bvl_compile_v_thm :
    Arrow CLOS_TO_BVL_CONFIG_TYPE
      (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE)
        (PAIR_TYPE CLOS_TO_BVL_CONFIG_TYPE
          (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))))
      clos_to_bvl.compile clos_to_bvl_compile_v := by replayed

/- HOL4: (NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))) compile_prog
    clos_to_bvl_compile_prog_v -/
theorem clos_to_bvl_compile_prog_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
        (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))
      compile_prog clos_to_bvl_compile_prog_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> CLOSLANG_OP_TYPE) compile_op clos_to_bvl_compile_op_v -/
theorem clos_to_bvl_compile_op_v_thm :
    Arrow CLOSLANG_OP_TYPE CLOSLANG_OP_TYPE compile_op clos_to_bvl_compile_op_v := by replayed

/- HOL4: (NUM -->
   PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))) compile_inc
    clos_to_bvl_compile_inc_v -/
theorem clos_to_bvl_compile_inc_v_thm :
    Arrow NUM
      (Arrow
        (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
          (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))
        (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))
      clos_to_bvl.compile_inc clos_to_bvl_compile_inc_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM BVL_EXP_TYPE)) -->
   PAIR_TYPE (LIST_TYPE BVL_EXP_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM BVL_EXP_TYPE)))) compile_exps
    clos_to_bvl_compile_exps_v -/
theorem clos_to_bvl_compile_exps_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE)
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM BVL_EXP_TYPE)))
          (PAIR_TYPE (LIST_TYPE BVL_EXP_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM BVL_EXP_TYPE))))))
      compile_exps clos_to_bvl_compile_exps_v := by replayed

/- HOL4: (CLOSLANG_CONST_TYPE --> CLOSLANG_OP_TYPE) compile_const clos_to_bvl_compile_const_v -/
theorem clos_to_bvl_compile_const_v_thm :
    Arrow CLOSLANG_CONST_TYPE CLOSLANG_OP_TYPE compile_const clos_to_bvl_compile_const_v := by replayed

/- HOL4: (CLOS_TO_BVL_CONFIG_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE -->
   PAIR_TYPE CLOS_TO_BVL_CONFIG_TYPE
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))
    compile_common clos_to_bvl_compile_common_v -/
theorem clos_to_bvl_compile_common_v_thm :
    Arrow CLOS_TO_BVL_CONFIG_TYPE
      (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE)
        (PAIR_TYPE CLOS_TO_BVL_CONFIG_TYPE
          (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))))
      compile_common clos_to_bvl_compile_common_v := by replayed

/- HOL4: (LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)) code_split
    clos_to_bvl_code_split_v -/
theorem clos_to_bvl_code_split_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)))) code_split
      clos_to_bvl_code_split_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM a) --> LIST_TYPE (PAIR_TYPE NUM a)) code_sort clos_to_bvl_code_sort_v -/
theorem clos_to_bvl_code_sort_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE NUM a)) (LIST_TYPE (PAIR_TYPE NUM a)) code_sort clos_to_bvl_code_sort_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM a) --> LIST_TYPE (PAIR_TYPE NUM a) --> LIST_TYPE (PAIR_TYPE NUM a)) code_merge
    clos_to_bvl_code_merge_v -/
theorem clos_to_bvl_code_merge_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE NUM a)) (Arrow (LIST_TYPE (PAIR_TYPE NUM a)) (LIST_TYPE (PAIR_TYPE NUM a))) code_merge
      clos_to_bvl_code_merge_v := by replayed

/- HOL4: (NUM --> NUM --> BVL_EXP_TYPE --> PAIR_TYPE NUM BVL_EXP_TYPE) code_for_recc_case clos_to_bvl_code_for_recc_case_v -/
theorem clos_to_bvl_code_for_recc_case_v_thm :
    Arrow NUM (Arrow NUM (Arrow BVL_EXP_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))) code_for_recc_case
      clos_to_bvl_code_for_recc_case_v := by replayed

/- HOL4: (CLOS_TO_BVL_CONFIG_TYPE -->
   PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))) -->
   PAIR_TYPE CLOS_TO_BVL_CONFIG_TYPE
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))
    clos_to_bvl_compile_inc clos_to_bvl_clos_to_bvl_compile_inc_v -/
theorem clos_to_bvl_clos_to_bvl_compile_inc_v_thm :
    Arrow CLOS_TO_BVL_CONFIG_TYPE
      (Arrow
        (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
          (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))
        (PAIR_TYPE CLOS_TO_BVL_CONFIG_TYPE
          (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVL_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))))
      clos_to_bvl_compile_inc clos_to_bvl_clos_to_bvl_compile_inc_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CLOSLANG_EXP_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))) chain_exps
    clos_to_bvl_chain_exps_v -/
theorem clos_to_bvl_chain_exps_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE)
        (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))
      chain_exps clos_to_bvl_chain_exps_v := by replayed

/- HOL4:  [.]
(Eq (LIST_TYPE NUM) v5 --> Eq (LIST_TYPE NUM) v6 --> Eq NUM v4 --> Eq NUM v3 --> Eq BVL_EXP_TYPE v2 --> BVL_EXP_TYPE)
    build_recc_lets clos_to_bvl_build_recc_lets_v -/
theorem clos_to_bvl_build_recc_lets_v_thm (v5 : List Nat) (v6 : List Nat) (v4 : Nat) (v3 : Nat) (v2 : bvl.exp) :
    PRECONDITION (clos_to_bvl_build_recc_lets_side v5 v6 v4 v3 v2) →
      Arrow (ml_translator.Eq (LIST_TYPE NUM) v5)
        (Arrow (ml_translator.Eq (LIST_TYPE NUM) v6)
          (Arrow (ml_translator.Eq NUM v4)
            (Arrow (ml_translator.Eq NUM v3) (Arrow (ml_translator.Eq BVL_EXP_TYPE v2) BVL_EXP_TYPE))))
        build_recc_lets clos_to_bvl_build_recc_lets_v := by replayed

/- HOL4: (NUM --> LIST_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE) --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM BVL_EXP_TYPE)) -->
   PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM BVL_EXP_TYPE)))) build_aux clos_to_bvl_build_aux_v -/
theorem clos_to_bvl_build_aux_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM BVL_EXP_TYPE)))
          (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM BVL_EXP_TYPE))))))
      build_aux clos_to_bvl_build_aux_v := by replayed

/- HOL4: (CLOSLANG_CONST_TYPE --> NUM --> SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_CONST_PART_TYPE NUM)) -->
   LIST_TYPE CLOSLANG_CONST_PART_TYPE -->
   PAIR_TYPE NUM
     (PAIR_TYPE NUM
        (PAIR_TYPE (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_CONST_PART_TYPE NUM)))
           (LIST_TYPE CLOSLANG_CONST_PART_TYPE)))) add_parts clos_to_bvl_add_parts_v -/
theorem clos_to_bvl_add_parts_v_thm :
    Arrow CLOSLANG_CONST_TYPE
      (Arrow NUM
        (Arrow (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_CONST_PART_TYPE NUM)))
          (Arrow (LIST_TYPE CLOSLANG_CONST_PART_TYPE)
            (PAIR_TYPE NUM
              (PAIR_TYPE NUM
                (PAIR_TYPE (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_CONST_PART_TYPE NUM)))
                  (LIST_TYPE CLOSLANG_CONST_PART_TYPE)))))))
      add_parts clos_to_bvl_add_parts_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_CONST_TYPE --> NUM --> SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_CONST_PART_TYPE NUM)) -->
   LIST_TYPE CLOSLANG_CONST_PART_TYPE -->
   PAIR_TYPE NUM
     (PAIR_TYPE (LIST_TYPE NUM)
        (PAIR_TYPE (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_CONST_PART_TYPE NUM)))
           (LIST_TYPE CLOSLANG_CONST_PART_TYPE)))) add_parts_list clos_to_bvl_add_parts_list_v -/
theorem clos_to_bvl_add_parts_list_v_thm :
    Arrow (LIST_TYPE CLOSLANG_CONST_TYPE)
      (Arrow NUM
        (Arrow (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_CONST_PART_TYPE NUM)))
          (Arrow (LIST_TYPE CLOSLANG_CONST_PART_TYPE)
            (PAIR_TYPE NUM
              (PAIR_TYPE (LIST_TYPE NUM)
                (PAIR_TYPE (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_CONST_PART_TYPE NUM)))
                  (LIST_TYPE CLOSLANG_CONST_PART_TYPE)))))))
      add_parts_list clos_to_bvl_add_parts_list_v := by replayed

/- HOL4: (NUM --> CLOSLANG_CONST_PART_TYPE --> SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_CONST_PART_TYPE NUM)) -->
   LIST_TYPE CLOSLANG_CONST_PART_TYPE -->
   PAIR_TYPE NUM
     (PAIR_TYPE NUM
        (PAIR_TYPE (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_CONST_PART_TYPE NUM)))
           (LIST_TYPE CLOSLANG_CONST_PART_TYPE)))) add_part clos_to_bvl_add_part_v -/
theorem clos_to_bvl_add_part_v_thm :
    Arrow NUM
      (Arrow CLOSLANG_CONST_PART_TYPE
        (Arrow (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_CONST_PART_TYPE NUM)))
          (Arrow (LIST_TYPE CLOSLANG_CONST_PART_TYPE)
            (PAIR_TYPE NUM
              (PAIR_TYPE NUM
                (PAIR_TYPE (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_CONST_PART_TYPE NUM)))
                  (LIST_TYPE CLOSLANG_CONST_PART_TYPE)))))))
      add_part clos_to_bvl_add_part_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE) remove_ticks clos_ticks_remove_ticks_v -/
theorem clos_ticks_remove_ticks_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE CLOSLANG_EXP_TYPE) remove_ticks clos_ticks_remove_ticks_v := by replayed

/- HOL4: (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a)) compile_inc
    clos_ticks_compile_inc_v -/
theorem clos_ticks_compile_inc_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a))
      clos_ticks.compile_inc clos_ticks_compile_inc_v := by replayed

/- HOL4: (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a)) compile_inc
    clos_ticks_compile_inc_1_v -/
theorem clos_ticks_compile_inc_1_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a))
      clos_ticks.compile_inc clos_ticks_compile_inc_1_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> CLOSLANG_OP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) SmartOp
    clos_op_smartop_v -/
theorem clos_op_smartop_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow CLOSLANG_OP_TYPE (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE)) SmartOp
      clos_op_smartop_v := by replayed

/- HOL4: (a --> CLOSLANG_OP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE --> OPTION_TYPE CLOSLANG_EXP_TYPE) SmartOp' clos_op_smartop'_v -/
theorem clos_op_smartop'_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a (Arrow CLOSLANG_OP_TYPE (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (OPTION_TYPE CLOSLANG_EXP_TYPE))) SmartOp'
      clos_op_smartop'_v := by replayed

/- HOL4: (INT --> CLOSLANG_EXP_TYPE) MakeInt clos_op_makeint_v -/
theorem clos_op_makeint_v_thm : Arrow INT CLOSLANG_EXP_TYPE MakeInt clos_op_makeint_v := by replayed

/- HOL4: (BOOL --> CLOSLANG_EXP_TYPE) MakeBool clos_op_makebool_v -/
theorem clos_op_makebool_v_thm : Arrow BOOL CLOSLANG_EXP_TYPE MakeBool clos_op_makebool_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> NUM --> LIST_TYPE CLOSLANG_EXP_TYPE -->
   PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (PAIR_TYPE NUM (LIST_TYPE CLOSLANG_EXP_TYPE))) lift_exps clos_op_lift_exps_v -/
theorem clos_op_lift_exps_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE)
      (Arrow NUM
        (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE)
          (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (PAIR_TYPE NUM (LIST_TYPE CLOSLANG_EXP_TYPE)))))
      lift_exps clos_op_lift_exps_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> BOOL) is_Var clos_op_is_var_v -/
theorem clos_op_is_var_v_thm : Arrow CLOSLANG_EXP_TYPE BOOL is_Var clos_op_is_var_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> INT --> INT --> OPTION_TYPE CLOSLANG_EXP_TYPE) int_op clos_op_int_op_v -/
theorem clos_op_int_op_v_thm :
    Arrow CLOSLANG_OP_TYPE (Arrow INT (Arrow INT (OPTION_TYPE CLOSLANG_EXP_TYPE))) int_op clos_op_int_op_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) eq_pure clos_op_eq_pure_v -/
theorem clos_op_eq_pure_v_thm :
    Arrow CLOSLANG_EXP_TYPE (Arrow CLOSLANG_EXP_TYPE CLOSLANG_EXP_TYPE) eq_pure clos_op_eq_pure_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE CLOSLANG_EXP_TYPE CLOSLANG_EXP_TYPE) --> APP_LIST_TYPE CLOSLANG_EXP_TYPE) eq_pure_list
    clos_op_eq_pure_list_v -/
theorem clos_op_eq_pure_list_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE CLOSLANG_EXP_TYPE CLOSLANG_EXP_TYPE)) (APP_LIST_TYPE CLOSLANG_EXP_TYPE) eq_pure_list
      clos_op_eq_pure_list_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE --> OPTION_TYPE CLOSLANG_EXP_TYPE) eq_op clos_op_eq_op_v -/
theorem clos_op_eq_op_v_thm :
    Arrow CLOSLANG_EXP_TYPE (Arrow CLOSLANG_EXP_TYPE (OPTION_TYPE CLOSLANG_EXP_TYPE)) eq_op clos_op_eq_op_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE --> OPTION_TYPE CLOSLANG_EXP_TYPE) eq_direct clos_op_eq_direct_v -/
theorem clos_op_eq_direct_v_thm :
    Arrow CLOSLANG_EXP_TYPE (Arrow CLOSLANG_EXP_TYPE (OPTION_TYPE CLOSLANG_EXP_TYPE)) eq_direct clos_op_eq_direct_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE --> OPTION_TYPE CLOSLANG_EXP_TYPE) eq_direct_nil clos_op_eq_direct_nil_v -/
theorem clos_op_eq_direct_nil_v_thm :
    Arrow CLOSLANG_EXP_TYPE (Arrow CLOSLANG_EXP_TYPE (OPTION_TYPE CLOSLANG_EXP_TYPE)) eq_direct_nil
      clos_op_eq_direct_nil_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE --> OPTION_TYPE CLOSLANG_EXP_TYPE) eq_direct_constant
    clos_op_eq_direct_constant_v -/
theorem clos_op_eq_direct_constant_v_thm :
    Arrow CLOSLANG_EXP_TYPE (Arrow CLOSLANG_EXP_TYPE (OPTION_TYPE CLOSLANG_EXP_TYPE)) eq_direct_constant
      clos_op_eq_direct_constant_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE --> OPTION_TYPE CLOSLANG_EXP_TYPE) eq_direct_const clos_op_eq_direct_const_v -/
theorem clos_op_eq_direct_const_v_thm :
    Arrow CLOSLANG_EXP_TYPE (Arrow CLOSLANG_EXP_TYPE (OPTION_TYPE CLOSLANG_EXP_TYPE)) eq_direct_const
      clos_op_eq_direct_const_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE --> OPTION_TYPE CLOSLANG_EXP_TYPE) eq_any clos_op_eq_any_v -/
theorem clos_op_eq_any_v_thm :
    Arrow CLOSLANG_EXP_TYPE (Arrow CLOSLANG_EXP_TYPE (OPTION_TYPE CLOSLANG_EXP_TYPE)) eq_any clos_op_eq_any_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> BOOL) dont_lift clos_op_dont_lift_v -/
theorem clos_op_dont_lift_v_thm : Arrow CLOSLANG_EXP_TYPE BOOL dont_lift clos_op_dont_lift_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> OPTION_TYPE (PAIR_TYPE NUM NUM)) dest_TagLenEq clos_op_dest_tagleneq_v -/
theorem clos_op_dest_tagleneq_v_thm :
    Arrow CLOSLANG_OP_TYPE (OPTION_TYPE (PAIR_TYPE NUM NUM)) dest_TagLenEq clos_op_dest_tagleneq_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> OPTION_TYPE NUM) dest_TagEq clos_op_dest_tageq_v -/
theorem clos_op_dest_tageq_v_thm : Arrow CLOSLANG_OP_TYPE (OPTION_TYPE NUM) dest_TagEq clos_op_dest_tageq_v := by replayed

/- HOL4: ((CLOSLANG_OP_TYPE --> OPTION_TYPE a) --> CLOSLANG_EXP_TYPE -->
   OPTION_TYPE (PAIR_TYPE a (LIST_TYPE CLOSLANG_EXP_TYPE))) dest_Op clos_op_dest_op_v -/
theorem clos_op_dest_op_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow CLOSLANG_OP_TYPE (OPTION_TYPE a))
      (Arrow CLOSLANG_EXP_TYPE (OPTION_TYPE (PAIR_TYPE a (LIST_TYPE CLOSLANG_EXP_TYPE)))) dest_Op clos_op_dest_op_v := by replayed

/- HOL4: ((CLOSLANG_OP_TYPE --> OPTION_TYPE a) --> CLOSLANG_EXP_TYPE --> OPTION_TYPE a) dest_Op_Nil clos_op_dest_op_nil_v -/
theorem clos_op_dest_op_nil_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow CLOSLANG_OP_TYPE (OPTION_TYPE a)) (Arrow CLOSLANG_EXP_TYPE (OPTION_TYPE a)) dest_Op_Nil
      clos_op_dest_op_nil_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE --> OPTION_TYPE (PAIR_TYPE INT INT)) dest_Op_Consts clos_op_dest_op_consts_v -/
theorem clos_op_dest_op_consts_v_thm :
    Arrow CLOSLANG_EXP_TYPE (Arrow CLOSLANG_EXP_TYPE (OPTION_TYPE (PAIR_TYPE INT INT))) dest_Op_Consts
      clos_op_dest_op_consts_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> OPTION_TYPE NUM) dest_LenEq clos_op_dest_leneq_v -/
theorem clos_op_dest_leneq_v_thm : Arrow CLOSLANG_OP_TYPE (OPTION_TYPE NUM) dest_LenEq clos_op_dest_leneq_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> OPTION_TYPE NUM) dest_ElemAt clos_op_dest_elemat_v -/
theorem clos_op_dest_elemat_v_thm :
    Arrow CLOSLANG_OP_TYPE (OPTION_TYPE NUM) dest_ElemAt clos_op_dest_elemat_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> OPTION_TYPE CLOSLANG_CONST_PART_TYPE) dest_Constant clos_op_dest_constant_v -/
theorem clos_op_dest_constant_v_thm :
    Arrow CLOSLANG_OP_TYPE (OPTION_TYPE CLOSLANG_CONST_PART_TYPE) dest_Constant clos_op_dest_constant_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> OPTION_TYPE INT) dest_Const clos_op_dest_const_v -/
theorem clos_op_dest_const_v_thm : Arrow CLOSLANG_OP_TYPE (OPTION_TYPE INT) dest_Const clos_op_dest_const_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> OPTION_TYPE NUM) dest_Cons clos_op_dest_cons_v -/
theorem clos_op_dest_cons_v_thm : Arrow CLOSLANG_OP_TYPE (OPTION_TYPE NUM) dest_Cons clos_op_dest_cons_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> OPTION_TYPE CLOSLANG_EXP_TYPE) cons_op clos_op_cons_op_v -/
theorem clos_op_cons_op_v_thm :
    Arrow CLOSLANG_OP_TYPE (Arrow NUM (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (OPTION_TYPE CLOSLANG_EXP_TYPE))) cons_op
      clos_op_cons_op_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) ConjList clos_op_conjlist_v -/
theorem clos_op_conjlist_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE ConjList clos_op_conjlist_v := by replayed

/- HOL4: (NUM --> CLOSLANG_EXP_TYPE --> PAIR_TYPE NUM CLOSLANG_EXP_TYPE) renumber_code_locs clos_number_renumber_code_locs_v -/
theorem clos_number_renumber_code_locs_v_thm :
    Arrow NUM (Arrow CLOSLANG_EXP_TYPE (PAIR_TYPE NUM CLOSLANG_EXP_TYPE)) renumber_code_locs
      clos_number_renumber_code_locs_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> PAIR_TYPE NUM (LIST_TYPE CLOSLANG_EXP_TYPE)) renumber_code_locs_list
    clos_number_renumber_code_locs_list_v -/
theorem clos_number_renumber_code_locs_list_v_thm :
    Arrow NUM (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (PAIR_TYPE NUM (LIST_TYPE CLOSLANG_EXP_TYPE))) renumber_code_locs_list
      clos_number_renumber_code_locs_list_v := by replayed

/- HOL4: ((d --> e --> PAIR_TYPE a b) --> d --> PAIR_TYPE e c --> PAIR_TYPE a (PAIR_TYPE b c)) ignore_table
    clos_number_ignore_table_v -/
theorem clos_number_ignore_table_v_thm {α β γ δ ε : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] (d : δ → v → Prop) (e : ε → v → Prop) (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow d (Arrow e (PAIR_TYPE a b))) (Arrow d (Arrow (PAIR_TYPE e c) (PAIR_TYPE a (PAIR_TYPE b c)))) ignore_table
      clos_number_ignore_table_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> PAIR_TYPE NUM (LIST_TYPE CLOSLANG_EXP_TYPE)) compile_inc
    clos_number_compile_inc_v -/
theorem clos_number_compile_inc_v_thm :
    Arrow NUM (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (PAIR_TYPE NUM (LIST_TYPE CLOSLANG_EXP_TYPE))) clos_number.compile_inc
      clos_number_compile_inc_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE) intro_multi clos_mti_intro_multi_v -/
theorem clos_mti_intro_multi_v_thm :
    Arrow NUM (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE CLOSLANG_EXP_TYPE)) intro_multi clos_mti_intro_multi_v := by replayed

/- HOL4: (BOOL --> NUM --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a) -->
   PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a)) cond_mti_compile_inc clos_mti_cond_mti_compile_inc_v -/
theorem clos_mti_cond_mti_compile_inc_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow BOOL
      (Arrow NUM
        (Arrow (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a))
          (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a))))
      cond_mti_compile_inc clos_mti_cond_mti_compile_inc_v := by replayed

/- HOL4: (BOOL --> NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE) compile clos_mti_compile_v -/
theorem clos_mti_compile_v_thm :
    Arrow BOOL (Arrow NUM (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE CLOSLANG_EXP_TYPE))) clos_mti.compile
      clos_mti_compile_v := by replayed

/- HOL4: (NUM --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a))
    compile_inc clos_mti_compile_inc_v -/
theorem clos_mti_compile_inc_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow NUM (Arrow (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a)))
      clos_mti.compile_inc clos_mti_compile_inc_v := by replayed

/- HOL4: (NUM --> NUM --> CLOSLANG_EXP_TYPE --> PAIR_TYPE NUM CLOSLANG_EXP_TYPE) collect_args clos_mti_collect_args_v -/
theorem clos_mti_collect_args_v_thm :
    Arrow NUM (Arrow NUM (Arrow CLOSLANG_EXP_TYPE (PAIR_TYPE NUM CLOSLANG_EXP_TYPE))) collect_args clos_mti_collect_args_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE -->
   PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE) collect_apps clos_mti_collect_apps_v -/
theorem clos_mti_collect_apps_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE)
        (Arrow CLOSLANG_EXP_TYPE (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) CLOSLANG_EXP_TYPE)))
      collect_apps clos_mti_collect_apps_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> LIST_TYPE a --> BOOL) var_list clos_letop_var_list_v -/
theorem clos_letop_var_list_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (Arrow (LIST_TYPE a) BOOL)) var_list clos_letop_var_list_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE) let_op clos_letop_let_op_v -/
theorem clos_letop_let_op_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE CLOSLANG_EXP_TYPE) let_op clos_letop_let_op_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> LIST_TYPE a --> OPTION_TYPE CLOSLANG_OP_TYPE) dest_op clos_letop_dest_op_v -/
theorem clos_letop_dest_op_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow CLOSLANG_EXP_TYPE (Arrow (LIST_TYPE a) (OPTION_TYPE CLOSLANG_OP_TYPE)) dest_op clos_letop_dest_op_v := by replayed

/- HOL4: (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a)) compile_inc
    clos_letop_compile_inc_v -/
theorem clos_letop_compile_inc_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a))
      clos_letop.compile_inc clos_letop_compile_inc_v := by replayed

/- HOL4: (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a)) compile_inc
    clos_letop_compile_inc_1_v -/
theorem clos_letop_compile_inc_1_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a))
      clos_letop.compile_inc clos_letop_compile_inc_1_v := by replayed

/- HOL4: (CLOS_KNOWN_CONFIG_TYPE --> CLOS_KNOWN_CONFIG_TYPE) reset_inline_factor clos_known_reset_inline_factor_v -/
theorem clos_known_reset_inline_factor_v_thm :
    Arrow CLOS_KNOWN_CONFIG_TYPE CLOS_KNOWN_CONFIG_TYPE reset_inline_factor clos_known_reset_inline_factor_v := by replayed

/- HOL4: (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE --> SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE) option_val_approx_spt
    clos_known_option_val_approx_spt_v -/
theorem clos_known_option_val_approx_spt_v_thm :
    Arrow (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE) (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE) option_val_approx_spt
      clos_known_option_val_approx_spt_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE --> OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE -->
   OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE) option_upd_val_spt clos_known_option_upd_val_spt_v -/
theorem clos_known_option_upd_val_spt_v_thm :
    Arrow (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE)
      (Arrow (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE) (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE)) option_upd_val_spt
      clos_known_option_upd_val_spt_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> NUM --> NUM --> CLOSLANG_EXP_TYPE --> CLOSLANG_EXP_TYPE) mk_Ticks clos_known_mk_ticks_v -/
theorem clos_known_mk_ticks_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow NUM (Arrow NUM (Arrow CLOSLANG_EXP_TYPE CLOSLANG_EXP_TYPE))) mk_Ticks
      clos_known_mk_ticks_v := by replayed

/- HOL4: (CLOS_KNOWN_VAL_APPROX_TYPE --> CLOS_KNOWN_VAL_APPROX_TYPE --> CLOS_KNOWN_VAL_APPROX_TYPE) merge clos_known_merge_v -/
theorem clos_known_merge_v_thm :
    Arrow CLOS_KNOWN_VAL_APPROX_TYPE (Arrow CLOS_KNOWN_VAL_APPROX_TYPE CLOS_KNOWN_VAL_APPROX_TYPE) clos_known.merge
      clos_known_merge_v := by replayed

/- HOL4: (PAIR_TYPE CLOS_KNOWN_VAL_APPROX_TYPE CLOS_KNOWN_VAL_APPROX_TYPE --> CLOS_KNOWN_VAL_APPROX_TYPE) merge_tup
    clos_known_merge_tup_v -/
theorem clos_known_merge_tup_v_thm :
    Arrow (PAIR_TYPE CLOS_KNOWN_VAL_APPROX_TYPE CLOS_KNOWN_VAL_APPROX_TYPE) CLOS_KNOWN_VAL_APPROX_TYPE merge_tup
      clos_known_merge_tup_v := by replayed

/- HOL4: (CLOS_KNOWN_CONFIG_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE --> LIST_TYPE CLOS_KNOWN_VAL_APPROX_TYPE -->
   SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_EXP_TYPE CLOS_KNOWN_VAL_APPROX_TYPE))
     (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE)) known clos_known_known_v -/
theorem clos_known_known_v_thm :
    Arrow CLOS_KNOWN_CONFIG_TYPE
      (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE)
        (Arrow (LIST_TYPE CLOS_KNOWN_VAL_APPROX_TYPE)
          (Arrow (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE)
            (PAIR_TYPE (LIST_TYPE (PAIR_TYPE CLOSLANG_EXP_TYPE CLOS_KNOWN_VAL_APPROX_TYPE))
              (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE)))))
      known clos_known_known_v := by replayed

/- HOL4: (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE --> OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE) known_static_conf
    clos_known_known_static_conf_v -/
theorem clos_known_known_static_conf_v_thm :
    Arrow (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE) (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE) known_static_conf
      clos_known_known_static_conf_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> LIST_TYPE CLOS_KNOWN_VAL_APPROX_TYPE --> SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE -->
   PAIR_TYPE CLOS_KNOWN_VAL_APPROX_TYPE (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE)) known_op clos_known_known_op_v -/
theorem clos_known_known_op_v_thm :
    Arrow CLOSLANG_OP_TYPE
      (Arrow (LIST_TYPE CLOS_KNOWN_VAL_APPROX_TYPE)
        (Arrow (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE)
          (PAIR_TYPE CLOS_KNOWN_VAL_APPROX_TYPE (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE))))
      known_op clos_known_known_op_v := by replayed

/- HOL4: (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE --> SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE -->
   PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a) -->
   PAIR_TYPE (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a)))
    known_compile_inc clos_known_known_compile_inc_v -/
theorem clos_known_known_compile_inc_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE)
      (Arrow (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE)
        (Arrow (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a))
          (PAIR_TYPE (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE)
            (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a)))))
      known_compile_inc clos_known_known_compile_inc_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> BOOL) isGlobal clos_known_isglobal_v -/
theorem clos_known_isglobal_v_thm : Arrow CLOSLANG_OP_TYPE BOOL isGlobal clos_known_isglobal_v := by replayed

/- HOL4: (CLOS_KNOWN_VAL_APPROX_TYPE --> CLOS_KNOWN_GLOBALOPT_TYPE) gO_destApx clos_known_go_destapx_v -/
theorem clos_known_go_destapx_v_thm :
    Arrow CLOS_KNOWN_VAL_APPROX_TYPE CLOS_KNOWN_GLOBALOPT_TYPE gO_destApx clos_known_go_destapx_v := by replayed

/- HOL4: (NUM --> CLOSLANG_EXP_TYPE --> OPTION_TYPE NUM) get_size_sc clos_known_get_size_sc_v -/
theorem clos_known_get_size_sc_v_thm :
    Arrow NUM (Arrow CLOSLANG_EXP_TYPE (OPTION_TYPE NUM)) get_size_sc clos_known_get_size_sc_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> NUM) get_size_sc_aux clos_known_get_size_sc_aux_v -/
theorem clos_known_get_size_sc_aux_v_thm :
    Arrow NUM (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) NUM) get_size_sc_aux clos_known_get_size_sc_aux_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) DB_VARS_DB_VAR_SET_TYPE) free
    clos_known_free_v -/
theorem clos_known_free_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) DB_VARS_DB_VAR_SET_TYPE) clos_known.free
      clos_known_free_v := by replayed

/- HOL4:  [.]
(CLOS_KNOWN_CONFIG_TYPE --> CLOS_KNOWN_VAL_APPROX_TYPE --> OPTION_TYPE a --> NUM --> CLOS_KNOWN_INLININGDECISION_TYPE)
    decide_inline clos_known_decide_inline_v -/
theorem clos_known_decide_inline_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
      Arrow CLOS_KNOWN_CONFIG_TYPE
        (Arrow CLOS_KNOWN_VAL_APPROX_TYPE (Arrow (OPTION_TYPE a) (Arrow NUM CLOS_KNOWN_INLININGDECISION_TYPE)))
        decide_inline clos_known_decide_inline_v := by replayed

/- HOL4: (CLOS_KNOWN_CONFIG_TYPE --> CLOS_KNOWN_CONFIG_TYPE) dec_inline_factor clos_known_dec_inline_factor_v -/
theorem clos_known_dec_inline_factor_v_thm :
    Arrow CLOS_KNOWN_CONFIG_TYPE CLOS_KNOWN_CONFIG_TYPE dec_inline_factor clos_known_dec_inline_factor_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> BOOL) contains_closures clos_known_contains_closures_v -/
theorem clos_known_contains_closures_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) BOOL contains_closures clos_known_contains_closures_v := by replayed

/- HOL4: (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE -->
   PAIR_TYPE (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE) (LIST_TYPE CLOSLANG_EXP_TYPE)) compile clos_known_compile_v -/
theorem clos_known_compile_v_thm :
    Arrow (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE)
      (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (PAIR_TYPE (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE) (LIST_TYPE CLOSLANG_EXP_TYPE)))
      clos_known.compile clos_known_compile_v := by replayed

/- HOL4: (CLOS_KNOWN_CONFIG_TYPE --> SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE -->
   PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) a -->
   PAIR_TYPE (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) a)) compile_inc
    clos_known_compile_inc_v -/
theorem clos_known_compile_inc_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow CLOS_KNOWN_CONFIG_TYPE
      (Arrow (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE)
        (Arrow (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) a)
          (PAIR_TYPE (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) a))))
      clos_known.compile_inc clos_known_compile_inc_v := by replayed

/- HOL4: (CLOSLANG_EXP_TYPE --> BOOL) closed clos_known_closed_v -/
theorem clos_known_closed_v_thm : Arrow CLOSLANG_EXP_TYPE BOOL clos_known.closed clos_known_closed_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE (PAIR_TYPE NUM a) --> LIST_TYPE CLOS_KNOWN_VAL_APPROX_TYPE) clos_gen_noinline
    clos_known_clos_gen_noinline_v -/
theorem clos_known_clos_gen_noinline_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow NUM (Arrow (LIST_TYPE (PAIR_TYPE NUM a)) (LIST_TYPE CLOS_KNOWN_VAL_APPROX_TYPE))) clos_gen_noinline
      clos_known_clos_gen_noinline_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> CLOSLANG_EXP_TYPE --> CLOS_KNOWN_VAL_APPROX_TYPE) clos_approx clos_known_clos_approx_v -/
theorem clos_known_clos_approx_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow CLOSLANG_EXP_TYPE CLOS_KNOWN_VAL_APPROX_TYPE))) clos_approx
      clos_known_clos_approx_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CLOSLANG_EXP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE) remove_fvs clos_fvs_remove_fvs_v -/
theorem clos_fvs_remove_fvs_v_thm :
    Arrow NUM (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE CLOSLANG_EXP_TYPE)) remove_fvs clos_fvs_remove_fvs_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE) compile clos_fvs_compile_v -/
theorem clos_fvs_compile_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE CLOSLANG_EXP_TYPE) clos_fvs.compile clos_fvs_compile_v := by replayed

/- HOL4: (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a)) compile_inc
    clos_fvs_compile_inc_v -/
theorem clos_fvs_compile_inc_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a))
      clos_fvs.compile_inc clos_fvs_compile_inc_v := by replayed

/- HOL4: (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a)) compile_inc
    clos_fvs_compile_inc_1_v -/
theorem clos_fvs_compile_inc_1_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) b) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE a))
      clos_fvs.compile_inc clos_fvs_compile_inc_1_v := by replayed

/- HOL4: (NUM --> NUM --> PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) a --> PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) a) insert_each
    clos_call_insert_each_v -/
theorem clos_call_insert_each_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow NUM (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) a) (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) a)))
      insert_each clos_call_insert_each_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> NUM --> NUM --> LIST_TYPE CLOSLANG_EXP_TYPE) GENLIST_Var clos_call_genlist_var_v -/
theorem clos_call_genlist_var_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow NUM (Arrow NUM (LIST_TYPE CLOSLANG_EXP_TYPE))) GENLIST_Var
      clos_call_genlist_var_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) DB_VARS_DB_VAR_SET_TYPE) free
    clos_call_free_v -/
theorem clos_call_free_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) DB_VARS_DB_VAR_SET_TYPE) clos_call.free
      clos_call_free_v := by replayed

/- HOL4: (BOOL --> SPTREE_SPT_TYPE UNIT_TYPE -->
   PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))) -->
   PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)
     (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
        (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))))
    cond_call_compile_inc clos_call_cond_call_compile_inc_v -/
theorem clos_call_cond_call_compile_inc_v_thm :
    Arrow BOOL
      (Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
        (Arrow
          (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
            (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))
          (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)
            (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
              (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))))))
      cond_call_compile_inc clos_call_cond_call_compile_inc_v := by replayed

/- HOL4: (BOOL --> LIST_TYPE CLOSLANG_EXP_TYPE -->
   PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
     (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE))))) compile
    clos_call_compile_v -/
theorem clos_call_compile_v_thm :
    Arrow BOOL
      (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE)
        (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
          (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE))))))
      clos_call.compile clos_call_compile_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE UNIT_TYPE --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) a -->
   PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)
     (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
        (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))))
    compile_inc clos_call_compile_inc_v -/
theorem clos_call_compile_inc_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
      (Arrow (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) a)
        (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)
          (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
            (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE BACKEND_COMMON_METADATA_TYPE)))))))
      clos_call.compile_inc clos_call_compile_inc_v := by replayed

/- HOL4: (NUM --> LIST_TYPE (PAIR_TYPE b c) --> PAIR_TYPE a (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE b c))) -->
   PAIR_TYPE a (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE b c)))) code_list clos_call_code_list_v -/
theorem clos_call_code_list_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) :
    Arrow NUM
      (Arrow (LIST_TYPE (PAIR_TYPE b c))
        (Arrow (PAIR_TYPE a (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE b c))))
          (PAIR_TYPE a (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE b c))))))
      code_list clos_call_code_list_v := by replayed

/- HOL4:  [.] (Eq CLOSLANG_EXP_TYPE v1 --> BOOL) closed clos_call_closed_v -/
theorem clos_call_closed_v_thm (v1 : closLang.exp) :
    PRECONDITION (clos_call_closed_side v1) →
      Arrow (ml_translator.Eq CLOSLANG_EXP_TYPE v1) BOOL clos_call.closed clos_call_closed_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE -->
   PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE))) -->
   PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
     (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE))))) calls
    clos_call_calls_v -/
theorem clos_call_calls_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE)
      (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE))))
        (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE)
          (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE))))))
      calls clos_call_calls_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> NUM --> NUM --> LIST_TYPE (PAIR_TYPE NUM a) -->
   LIST_TYPE (PAIR_TYPE NUM CLOSLANG_EXP_TYPE)) calls_list clos_call_calls_list_v -/
theorem clos_call_calls_list_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow BACKEND_COMMON_TRA_TYPE
      (Arrow NUM (Arrow NUM (Arrow (LIST_TYPE (PAIR_TYPE NUM a)) (LIST_TYPE (PAIR_TYPE NUM CLOSLANG_EXP_TYPE)))))
      calls_list clos_call_calls_list_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM --> SPTREE_SPT_TYPE NUM) shifted_env clos_annotate_shifted_env_v -/
theorem clos_annotate_shifted_env_v_thm :
    Arrow NUM (Arrow (LIST_TYPE NUM) (SPTREE_SPT_TYPE NUM)) shifted_env clos_annotate_shifted_env_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> NUM --> NUM --> SPTREE_SPT_TYPE NUM --> LIST_TYPE CLOSLANG_EXP_TYPE) shift
    clos_annotate_shift_v -/
theorem clos_annotate_shift_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE)
      (Arrow NUM (Arrow NUM (Arrow (SPTREE_SPT_TYPE NUM) (LIST_TYPE CLOSLANG_EXP_TYPE)))) shift clos_annotate_shift_v := by replayed

/- HOL4: (NUM --> DB_VARS_DB_VAR_SET_TYPE --> BOOL) no_overlap clos_annotate_no_overlap_v -/
theorem clos_annotate_no_overlap_v_thm :
    Arrow NUM (Arrow DB_VARS_DB_VAR_SET_TYPE BOOL) no_overlap clos_annotate_no_overlap_v := by replayed

/- HOL4: (a --> NUM --> SPTREE_SPT_TYPE NUM --> NUM --> NUM) get_var clos_annotate_get_var_v -/
theorem clos_annotate_get_var_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a (Arrow NUM (Arrow (SPTREE_SPT_TYPE NUM) (Arrow NUM NUM))) get_var clos_annotate_get_var_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> CLOSLANG_EXP_TYPE) const_0 clos_annotate_const_0_v -/
theorem clos_annotate_const_0_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE CLOSLANG_EXP_TYPE const_0 clos_annotate_const_0_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE b))) -->
   LIST_TYPE (PAIR_TYPE a (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE b)))) compile clos_annotate_compile_v -/
theorem clos_annotate_compile_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE b))))
      (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE b)))) clos_annotate.compile
      clos_annotate_compile_v := by replayed

/- HOL4: (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE b)))) -->
   PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE b)))))
    compile_inc clos_annotate_compile_inc_v -/
theorem clos_annotate_compile_inc_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow
      (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE b)))))
      (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE NUM (PAIR_TYPE CLOSLANG_EXP_TYPE b)))))
      clos_annotate.compile_inc clos_annotate_compile_inc_v := by replayed

/- HOL4:  [.]
(Eq NUM v1 --> Eq (LIST_TYPE CLOSLANG_EXP_TYPE) v2 --> LIST_TYPE CLOSLANG_EXP_TYPE) annotate clos_annotate_annotate_v -/
theorem clos_annotate_annotate_v_thm (v1 : Nat) (v2 : List closLang.exp) :
    PRECONDITION (clos_annotate_annotate_side v1 v2) →
      Arrow (ml_translator.Eq NUM v1)
        (Arrow (ml_translator.Eq (LIST_TYPE CLOSLANG_EXP_TYPE) v2) (LIST_TYPE CLOSLANG_EXP_TYPE)) annotate
        clos_annotate_annotate_v := by replayed

/- HOL4: (LIST_TYPE CLOSLANG_EXP_TYPE --> PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) DB_VARS_DB_VAR_SET_TYPE) alt_free
    clos_annotate_alt_free_v -/
theorem clos_annotate_alt_free_v_thm :
    Arrow (LIST_TYPE CLOSLANG_EXP_TYPE) (PAIR_TYPE (LIST_TYPE CLOSLANG_EXP_TYPE) DB_VARS_DB_VAR_SET_TYPE) alt_free
      clos_annotate_alt_free_v := by replayed

/- HOL4: (NUM --> LIST_TYPE BVL_EXP_TYPE --> BVL_EXP_TYPE) JumpList bvl_jump_jumplist_v -/
theorem bvl_jump_jumplist_v_thm :
    Arrow NUM (Arrow (LIST_TYPE BVL_EXP_TYPE) BVL_EXP_TYPE) JumpList bvl_jump_jumplist_v := by replayed

/- HOL4: (BVL_EXP_TYPE --> LIST_TYPE BVL_EXP_TYPE --> BVL_EXP_TYPE) Jump bvl_jump_jump_v -/
theorem bvl_jump_jump_v_thm :
    Arrow BVL_EXP_TYPE (Arrow (LIST_TYPE BVL_EXP_TYPE) BVL_EXP_TYPE) Jump bvl_jump_jump_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE --> LIST_TYPE CLOSLANG_EXP_TYPE -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))) from_clos
    backend_from_clos_v -/
theorem backend_from_clos_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BACKEND_CONFIG_TYPE
        (Arrow (LIST_TYPE CLOSLANG_EXP_TYPE)
          (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))))
      from_clos backend_from_clos_v := by replayed

/- HOL4: NUM tuple_tag backend_common_tuple_tag_v -/
theorem backend_common_tuple_tag_v_thm : NUM tuple_tag backend_common_tuple_tag_v := by replayed

/- HOL4: NUM partial_app_tag backend_common_partial_app_tag_v -/
theorem backend_common_partial_app_tag_v_thm : NUM partial_app_tag backend_common_partial_app_tag_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> NUM --> BACKEND_COMMON_TRA_TYPE) $§ backend_common_mk_cons_v -/
theorem backend_common_mk_cons_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow NUM BACKEND_COMMON_TRA_TYPE) mk_cons backend_common_mk_cons_v := by replayed

/- HOL4: BACKEND_COMMON_METADATA_TYPE empty_metadata backend_common_empty_metadata_v -/
theorem backend_common_empty_metadata_v_thm :
    BACKEND_COMMON_METADATA_TYPE empty_metadata backend_common_empty_metadata_v := by replayed

/- HOL4: NUM closure_tag backend_common_closure_tag_v -/
theorem backend_common_closure_tag_v_thm : NUM closure_tag backend_common_closure_tag_v := by replayed

/- HOL4: (NUM --> NUM) clos_tag_shift backend_common_clos_tag_shift_v -/
theorem backend_common_clos_tag_shift_v_thm : Arrow NUM NUM clos_tag_shift backend_common_clos_tag_shift_v := by replayed

end from_closProg
