import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.MapProg
import CakeML.Basis.MapProgSaved
import CakeML.Basis.Pure.Mlmap
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.FlatPattern
import CakeML.Compiler.Backend.FlatTicks
import CakeML.Compiler.Backend.PatternMatching.PatternCommon
import CakeML.Compiler.Backend.PatternMatching.PatternComp
import CakeML.Compiler.Backend.PatternMatching.PatternExh
import CakeML.Compiler.Backend.PatternMatching.PatternSemantics
import CakeML.Compiler.Backend.SourceDce
import CakeML.Compiler.Backend.SourceEvalInit
import CakeML.Compiler.Backend.SourceLet
import CakeML.Compiler.Backend.SourceLiftConsts
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Backend.SourceToSource
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Misc.Misc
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
import CakeML.Prelude.InferenceSizes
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
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg5
import CakeML.Replay.FromCakeProofs28
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace from_cakeProg
open HOL
open AstProg (DEC_TYPE EXP_TYPE ID_TYPE OP_TYPE PAT_TYPE)
open MapProg (FMAP_TYPE MAP_TYPE)
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open ast (dec every_exp)
open backend (from_source)
open backend_common (bind_tag orphan_trace tra)
open explorerProg (BACKEND_COMMON_TRA_TYPE FLATLANG_EXP_TYPE FLATLANG_OP_TYPE FLATLANG_PAT_TYPE)
open flatLang (SmartIf bool_id)
open flat_pattern (compile_match compile_pat_bindings compile_pat_rhs compile_pats dec_name_to_num decode_dtree decode_guard decode_pos decode_test enc_num_to_name enc_num_to_name_aux encode_pat max_dec_name naive_pattern_match naive_pattern_matches op_sets_globals simp_guard sum_string_ords)
open flat_ticks (remove_ticks_decs remove_ticks_exp remove_ticks_exps remove_ticks_funs remove_ticks_pes)
open from_labProg (BACKEND_CONFIG_TYPE FLAT_PATTERN_CONFIG_TYPE NAMESPACE_NAMESPACE_TYPE SOURCE_TO_FLAT_CONFIG_TYPE SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE SOURCE_TO_FLAT_GLOB_INFO_TYPE SOURCE_TO_FLAT_NEXT_INDICES_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open misc (app_list)
open ml_translator (Arrow BOOL CHAR EqualityType INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE WORD)
open mlmap (map)
open mlstring (fast_compare mlstring)
open pattern_common (position)
open pattern_comp (comp get_pos insert_Any is_Any is_Or_row is_True is_const_row mk_Conj mk_Disj mk_If move_const_up pat_to_guard pats_to_code pats_to_guard take_until_Any)
open pattern_exh (add_head anys col_ctors ctor ctor_arity ctor_inter ctor_keep ctor_nub ctors_of default_mat default_row exh_matrix exh_mats exh_rows expand expand_list mk_conses mk_prods mk_refs mk_rows or_rows spec_mat spec_mats spec_row tag_ctors)
open pattern_semantics (dGuard dTest dTree)
open semanticPrimitives (v)
open source_dce (add_name alloc_app alloc_op can_remove dce_dec dce_decs dec_binds delete_name delete_names dest_int_lit empty_names free_vars free_vars_dec free_vars_funs free_vars_list free_vars_pes has_Denv_dec has_Denv_decs insert_mod is_Open is_used long_names lookup_mod no_Open open_free_dec open_free_decs prune_dec prune_pat prune_pat_list pure_exp pure_exp_list pure_exp_pes pure_op strip_mod total_pat total_pat_list union_longs union_names upd_alist update_names)
open source_eval_init (eval_body eval_fail inc_compile_decs init_body prelude rename rename_id)
open source_let (dest_Let dest_Letrec lift_let lift_lets)
open source_lift_consts (allow_lift annotate_exp annotate_exps annotate_funs annotate_pes bind_all bump bump_all bump_pat bump_pats choose_name choose_names delete_all emit_dec emit_value is_Fun is_lit_shift is_shift_call is_shift_name is_trivial is_word64_lit lift_exp lift_exps lift_funs lift_mode lift_pes lift_tree lower_exp make_local make_name rename_var str_empty tree_exp tree_fvs tree_value)
open source_to_flat (alloc_defs alloc_env_ref alloc_tags alloc_tags1 astOp_to_flatOp compile_flat compile_funs compile_pes compile_prog compile_var dest_call dest_inline dest_prim_call empty_env env_id_tuple environment environment_generation_store environment_store exp_info extend_env glob_alloc glob_info inc_compile_prog inline_app inline_op join_all_names join_all_names_aux lift_env lookup_env_id lookup_inc make_varls next_indices om_tra open_compile_env pat_tups simple_dlet store_env_id str_sep tick_n type_group_id_type var_name)
open std_prelude (APP_LIST_TYPE OPTION_TYPE)

/- HOL4: (LIST_TYPE DEC_TYPE --> LIST_TYPE DEC_TYPE) inc_compile source_to_source_inc_compile_v -/
theorem source_to_source_inc_compile_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) (LIST_TYPE DEC_TYPE) source_to_source.inc_compile source_to_source_inc_compile_v := by replayed

/- HOL4: (LIST_TYPE DEC_TYPE --> LIST_TYPE DEC_TYPE) compile source_to_source_compile_v -/
theorem source_to_source_compile_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) (LIST_TYPE DEC_TYPE) source_to_source.compile source_to_source_compile_v := by replayed

/- HOL4: (OPTION_TYPE (PAIR_TYPE a (OPTION_TYPE (PAIR_TYPE b c))) --> OPTION_TYPE (PAIR_TYPE a (OPTION_TYPE b)))
    type_group_id_type source_to_flat_type_group_id_type_v -/
theorem source_to_flat_type_group_id_type_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (OPTION_TYPE (PAIR_TYPE a (OPTION_TYPE (PAIR_TYPE b c)))) (OPTION_TYPE (PAIR_TYPE a (OPTION_TYPE b)))
      type_group_id_type source_to_flat_type_group_id_type_v := by replayed

/- HOL4: (NUM --> FLATLANG_EXP_TYPE --> FLATLANG_EXP_TYPE) tick_n source_to_flat_tick_n_v -/
theorem source_to_flat_tick_n_v_thm :
    Arrow NUM (Arrow FLATLANG_EXP_TYPE FLATLANG_EXP_TYPE) tick_n source_to_flat_tick_n_v := by replayed

/- HOL4: STRING_TYPE str_sep source_to_flat_str_sep_v -/
theorem source_to_flat_str_sep_v_thm : STRING_TYPE str_sep source_to_flat_str_sep_v := by replayed

/- HOL4: (NUM --> NUM --> FLATLANG_EXP_TYPE) store_env_id source_to_flat_store_env_id_v -/
theorem source_to_flat_store_env_id_v_thm :
    Arrow NUM (Arrow NUM FLATLANG_EXP_TYPE) store_env_id source_to_flat_store_env_id_v := by replayed

/- HOL4: (PAT_TYPE --> EXP_TYPE --> OPTION_TYPE (PAIR_TYPE STRING_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))) simple_dlet
    source_to_flat_simple_dlet_v -/
theorem source_to_flat_simple_dlet_v_thm :
    Arrow PAT_TYPE (Arrow EXP_TYPE (OPTION_TYPE (PAIR_TYPE STRING_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)))) simple_dlet
      source_to_flat_simple_dlet_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE --> NUM) environment_generation_store_next
    source_to_flat_recordtypeenvironment_generation_storeseldefnext_v -/
theorem source_to_flat_recordtypeenvironment_generation_storeseldefnext_v_thm :
    Arrow SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE NUM environment_generation_store.next
      source_to_flat_recordtypeenvironment_generation_storeseldefnext_v := by replayed

/- HOL4: ((NUM --> NUM) --> SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE -->
   SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE) next_fupd
    source_to_flat_recordtypeenvironment_generation_storeseldefnext_fupd_v -/
theorem source_to_flat_recordtypeenvironment_generation_storeseldefnext_fupd_v_thm :
    Arrow (Arrow NUM NUM)
      (Arrow SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE)
      (fun x x_1 => { x_1 with next := x (environment_generation_store.next x_1) })
      source_to_flat_recordtypeenvironment_generation_storeseldefnext_fupd_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE --> NUM) environment_generation_store_generation
    source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_v -/
theorem source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_v_thm :
    Arrow SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE NUM environment_generation_store.generation
      source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_v := by replayed

/- HOL4: ((NUM --> NUM) --> SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE -->
   SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE) generation_fupd
    source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_fupd_v -/
theorem source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_fupd_v_thm :
    Arrow (Arrow NUM NUM)
      (Arrow SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE)
      (fun x x_1 => { x_1 with generation := x (environment_generation_store.generation x_1) })
      source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_fupd_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE --> SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE)
    environment_generation_store_envs source_to_flat_recordtypeenvironment_generation_storeseldefenvs_v -/
theorem source_to_flat_recordtypeenvironment_generation_storeseldefenvs_v_thm :
    Arrow SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE (SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE)
      environment_generation_store.envs source_to_flat_recordtypeenvironment_generation_storeseldefenvs_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE) -->
   SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE) envs_fupd
    source_to_flat_recordtypeenvironment_generation_storeseldefenvs_fupd_v -/
theorem source_to_flat_recordtypeenvironment_generation_storeseldefenvs_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE) (SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE))
      (Arrow SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE)
      (fun x x_1 => { x_1 with envs := x (environment_generation_store.envs x_1) })
      source_to_flat_recordtypeenvironment_generation_storeseldefenvs_fupd_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> LIST_TYPE STRING_TYPE --> LIST_TYPE (PAIR_TYPE STRING_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE))
    pat_tups source_to_flat_pat_tups_v -/
theorem source_to_flat_pat_tups_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE
      (Arrow (LIST_TYPE STRING_TYPE) (LIST_TYPE (PAIR_TYPE STRING_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE))) pat_tups
      source_to_flat_pat_tups_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> OPTION_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE)
    open_compile_env source_to_flat_open_compile_env_v -/
theorem source_to_flat_open_compile_env_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE (OPTION_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE))
      open_compile_env source_to_flat_open_compile_env_v := by replayed

/- HOL4: BACKEND_COMMON_TRA_TYPE om_tra source_to_flat_om_tra_v -/
theorem source_to_flat_om_tra_v_thm : BACKEND_COMMON_TRA_TYPE om_tra source_to_flat_om_tra_v := by replayed

/- HOL4: (NUM --> BACKEND_COMMON_TRA_TYPE --> NUM --> LIST_TYPE STRING_TYPE --> FLATLANG_EXP_TYPE) make_varls
    source_to_flat_make_varls_v -/
theorem source_to_flat_make_varls_v_thm :
    Arrow NUM (Arrow BACKEND_COMMON_TRA_TYPE (Arrow NUM (Arrow (LIST_TYPE STRING_TYPE) FLATLANG_EXP_TYPE))) make_varls
      source_to_flat_make_varls_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE NUM --> PAIR_TYPE NUM (SPTREE_SPT_TYPE NUM)) lookup_inc source_to_flat_lookup_inc_v -/
theorem source_to_flat_lookup_inc_v_thm :
    Arrow NUM (Arrow (SPTREE_SPT_TYPE NUM) (PAIR_TYPE NUM (SPTREE_SPT_TYPE NUM))) lookup_inc source_to_flat_lookup_inc_v := by replayed

/- HOL4: (PAIR_TYPE NUM NUM --> SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE) lookup_env_id
    source_to_flat_lookup_env_id_v -/
theorem source_to_flat_lookup_env_id_v_thm :
    Arrow (PAIR_TYPE NUM NUM) (Arrow SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE) lookup_env_id
      source_to_flat_lookup_env_id_v := by replayed

/- HOL4: (STRING_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE) lift_env
    source_to_flat_lift_env_v -/
theorem source_to_flat_lift_env_v_thm :
    Arrow STRING_TYPE (Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE) lift_env
      source_to_flat_lift_env_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> STRING_TYPE) join_all_names source_to_flat_join_all_names_v -/
theorem source_to_flat_join_all_names_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) STRING_TYPE join_all_names source_to_flat_join_all_names_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> LIST_TYPE STRING_TYPE --> LIST_TYPE STRING_TYPE) join_all_names_aux
    source_to_flat_join_all_names_aux_v -/
theorem source_to_flat_join_all_names_aux_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow (LIST_TYPE STRING_TYPE) (LIST_TYPE STRING_TYPE)) join_all_names_aux
      source_to_flat_join_all_names_aux_v := by replayed

/- HOL4: (OP_TYPE --> BOOL) inline_op source_to_flat_inline_op_v -/
theorem source_to_flat_inline_op_v_thm : Arrow OP_TYPE BOOL inline_op source_to_flat_inline_op_v := by replayed

/- HOL4: (OP_TYPE --> NUM --> LIST_TYPE FLATLANG_EXP_TYPE --> FLATLANG_EXP_TYPE) inline_app source_to_flat_inline_app_v -/
theorem source_to_flat_inline_app_v_thm :
    Arrow OP_TYPE (Arrow NUM (Arrow (LIST_TYPE FLATLANG_EXP_TYPE) FLATLANG_EXP_TYPE)) inline_app
      source_to_flat_inline_app_v := by replayed

/- HOL4: (PAIR_TYPE NUM NUM --> SOURCE_TO_FLAT_CONFIG_TYPE --> LIST_TYPE DEC_TYPE -->
   PAIR_TYPE SOURCE_TO_FLAT_CONFIG_TYPE (LIST_TYPE FLATLANG_EXP_TYPE)) inc_compile source_to_flat_inc_compile_v -/
theorem source_to_flat_inc_compile_v_thm :
    Arrow (PAIR_TYPE NUM NUM)
      (Arrow SOURCE_TO_FLAT_CONFIG_TYPE
        (Arrow (LIST_TYPE DEC_TYPE) (PAIR_TYPE SOURCE_TO_FLAT_CONFIG_TYPE (LIST_TYPE FLATLANG_EXP_TYPE))))
      source_to_flat.inc_compile source_to_flat_inc_compile_v := by replayed

/- HOL4: (PAIR_TYPE NUM NUM --> SOURCE_TO_FLAT_CONFIG_TYPE --> LIST_TYPE DEC_TYPE -->
   PAIR_TYPE SOURCE_TO_FLAT_CONFIG_TYPE (LIST_TYPE FLATLANG_EXP_TYPE)) inc_compile_prog
    source_to_flat_inc_compile_prog_v -/
theorem source_to_flat_inc_compile_prog_v_thm :
    Arrow (PAIR_TYPE NUM NUM)
      (Arrow SOURCE_TO_FLAT_CONFIG_TYPE
        (Arrow (LIST_TYPE DEC_TYPE) (PAIR_TYPE SOURCE_TO_FLAT_CONFIG_TYPE (LIST_TYPE FLATLANG_EXP_TYPE))))
      inc_compile_prog source_to_flat_inc_compile_prog_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_NEXT_INDICES_TYPE --> SOURCE_TO_FLAT_CONFIG_TYPE --> FLATLANG_EXP_TYPE) glob_alloc
    source_to_flat_glob_alloc_v -/
theorem source_to_flat_glob_alloc_v_thm :
    Arrow SOURCE_TO_FLAT_NEXT_INDICES_TYPE (Arrow SOURCE_TO_FLAT_CONFIG_TYPE FLATLANG_EXP_TYPE) glob_alloc
      source_to_flat_glob_alloc_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE) extend_env
    source_to_flat_extend_env_v -/
theorem source_to_flat_extend_env_v_thm :
    Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE (Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE)
      extend_env source_to_flat_extend_env_v := by replayed

/- HOL4: (EXP_TYPE --> SOURCE_TO_FLAT_GLOB_INFO_TYPE) exp_info source_to_flat_exp_info_v -/
theorem source_to_flat_exp_info_v_thm :
    Arrow EXP_TYPE SOURCE_TO_FLAT_GLOB_INFO_TYPE exp_info source_to_flat_exp_info_v := by replayed

/- HOL4: (NUM --> NUM --> FLATLANG_EXP_TYPE) env_id_tuple source_to_flat_env_id_tuple_v -/
theorem source_to_flat_env_id_tuple_v_thm :
    Arrow NUM (Arrow NUM FLATLANG_EXP_TYPE) env_id_tuple source_to_flat_env_id_tuple_v := by replayed

/- HOL4: SOURCE_TO_FLAT_ENVIRONMENT_TYPE empty_env source_to_flat_empty_env_v -/
theorem source_to_flat_empty_env_v_thm :
    SOURCE_TO_FLAT_ENVIRONMENT_TYPE empty_env source_to_flat_empty_env_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> NUM --> EXP_TYPE --> OPTION_TYPE (PAIR_TYPE OP_TYPE NUM)) dest_prim_call
    source_to_flat_dest_prim_call_v -/
theorem source_to_flat_dest_prim_call_v_thm :
    Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE (Arrow NUM (Arrow EXP_TYPE (OPTION_TYPE (PAIR_TYPE OP_TYPE NUM))))
      dest_prim_call source_to_flat_dest_prim_call_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> OP_TYPE --> LIST_TYPE EXP_TYPE --> OPTION_TYPE (PAIR_TYPE OP_TYPE NUM))
    dest_inline source_to_flat_dest_inline_v -/
theorem source_to_flat_dest_inline_v_thm :
    Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE
      (Arrow OP_TYPE (Arrow (LIST_TYPE EXP_TYPE) (OPTION_TYPE (PAIR_TYPE OP_TYPE NUM)))) dest_inline
      source_to_flat_dest_inline_v := by replayed

/- HOL4: (FLATLANG_EXP_TYPE --> OPTION_TYPE (PAIR_TYPE FLATLANG_EXP_TYPE FLATLANG_EXP_TYPE)) dest_call
    source_to_flat_dest_call_v -/
theorem source_to_flat_dest_call_v_thm :
    Arrow FLATLANG_EXP_TYPE (OPTION_TYPE (PAIR_TYPE FLATLANG_EXP_TYPE FLATLANG_EXP_TYPE)) dest_call
      source_to_flat_dest_call_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> SOURCE_TO_FLAT_VAR_NAME_TYPE --> FLATLANG_EXP_TYPE) compile_var
    source_to_flat_compile_var_v -/
theorem source_to_flat_compile_var_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow SOURCE_TO_FLAT_VAR_NAME_TYPE FLATLANG_EXP_TYPE) compile_var
      source_to_flat_compile_var_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_CONFIG_TYPE --> LIST_TYPE DEC_TYPE -->
   PAIR_TYPE SOURCE_TO_FLAT_CONFIG_TYPE (LIST_TYPE FLATLANG_EXP_TYPE)) compile source_to_flat_compile_v -/
theorem source_to_flat_compile_v_thm :
    Arrow SOURCE_TO_FLAT_CONFIG_TYPE
      (Arrow (LIST_TYPE DEC_TYPE) (PAIR_TYPE SOURCE_TO_FLAT_CONFIG_TYPE (LIST_TYPE FLATLANG_EXP_TYPE)))
      source_to_flat.compile source_to_flat_compile_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_CONFIG_TYPE --> LIST_TYPE DEC_TYPE -->
   PAIR_TYPE SOURCE_TO_FLAT_CONFIG_TYPE (LIST_TYPE FLATLANG_EXP_TYPE)) compile_prog source_to_flat_compile_prog_v -/
theorem source_to_flat_compile_prog_v_thm :
    Arrow SOURCE_TO_FLAT_CONFIG_TYPE
      (Arrow (LIST_TYPE DEC_TYPE) (PAIR_TYPE SOURCE_TO_FLAT_CONFIG_TYPE (LIST_TYPE FLATLANG_EXP_TYPE))) compile_prog
      source_to_flat_compile_prog_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE) -->
   LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE)) compile_pes source_to_flat_compile_pes_v -/
theorem source_to_flat_compile_pes_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE
        (Arrow (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE)) (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE))))
      compile_pes source_to_flat_compile_pes_v := by replayed

/- HOL4: (SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> PAT_TYPE --> FLATLANG_PAT_TYPE) compile_pat source_to_flat_compile_pat_v -/
theorem source_to_flat_compile_pat_v_thm :
    Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE (Arrow PAT_TYPE FLATLANG_PAT_TYPE) source_to_flat.compile_pat
      source_to_flat_compile_pat_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE FLATLANG_EXP_TYPE))) compile_funs
    source_to_flat_compile_funs_v -/
theorem source_to_flat_compile_funs_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE
        (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)))
          (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE FLATLANG_EXP_TYPE)))))
      compile_funs source_to_flat_compile_funs_v := by replayed

/- HOL4: (FLAT_PATTERN_CONFIG_TYPE --> LIST_TYPE FLATLANG_EXP_TYPE --> LIST_TYPE FLATLANG_EXP_TYPE) compile_flat
    source_to_flat_compile_flat_v -/
theorem source_to_flat_compile_flat_v_thm :
    Arrow FLAT_PATTERN_CONFIG_TYPE (Arrow (LIST_TYPE FLATLANG_EXP_TYPE) (LIST_TYPE FLATLANG_EXP_TYPE)) compile_flat
      source_to_flat_compile_flat_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> LIST_TYPE EXP_TYPE --> LIST_TYPE FLATLANG_EXP_TYPE)
    compile_exps source_to_flat_compile_exps_v -/
theorem source_to_flat_compile_exps_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE (Arrow (LIST_TYPE EXP_TYPE) (LIST_TYPE FLATLANG_EXP_TYPE)))
      source_to_flat.compile_exps source_to_flat_compile_exps_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE --> EXP_TYPE --> FLATLANG_EXP_TYPE) compile_exp
    source_to_flat_compile_exp_v -/
theorem source_to_flat_compile_exp_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE (Arrow EXP_TYPE FLATLANG_EXP_TYPE))
      source_to_flat.compile_exp source_to_flat_compile_exp_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> NUM --> SOURCE_TO_FLAT_NEXT_INDICES_TYPE --> SOURCE_TO_FLAT_ENVIRONMENT_TYPE -->
   SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE --> LIST_TYPE DEC_TYPE -->
   PAIR_TYPE NUM
     (PAIR_TYPE SOURCE_TO_FLAT_NEXT_INDICES_TYPE
        (PAIR_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE
           (PAIR_TYPE SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE (LIST_TYPE FLATLANG_EXP_TYPE))))) compile_decs
    source_to_flat_compile_decs_v -/
theorem source_to_flat_compile_decs_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow NUM
        (Arrow SOURCE_TO_FLAT_NEXT_INDICES_TYPE
          (Arrow SOURCE_TO_FLAT_ENVIRONMENT_TYPE
            (Arrow SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE
              (Arrow (LIST_TYPE DEC_TYPE)
                (PAIR_TYPE NUM
                  (PAIR_TYPE SOURCE_TO_FLAT_NEXT_INDICES_TYPE
                    (PAIR_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE
                      (PAIR_TYPE SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE (LIST_TYPE FLATLANG_EXP_TYPE))))))))))
      source_to_flat.compile_decs source_to_flat_compile_decs_v := by replayed

/- HOL4: (OP_TYPE --> FLATLANG_OP_TYPE) astOp_to_flatOp source_to_flat_astop_to_flatop_v -/
theorem source_to_flat_astop_to_flatop_v_thm :
    Arrow OP_TYPE FLATLANG_OP_TYPE astOp_to_flatOp source_to_flat_astop_to_flatop_v := by replayed

/- HOL4: (c --> LIST_TYPE (PAIR_TYPE b (LIST_TYPE d)) -->
   PAIR_TYPE (NAMESPACE_NAMESPACE_TYPE a b (PAIR_TYPE NUM (OPTION_TYPE (PAIR_TYPE c (LIST_TYPE (PAIR_TYPE NUM NUM))))))
     (SPTREE_SPT_TYPE NUM)) alloc_tags source_to_flat_alloc_tags_v -/
theorem source_to_flat_alloc_tags_v_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (c : γ → v → Prop) (b : β → v → Prop) (d : δ → v → Prop) (a : α → v → Prop) :
    Arrow c
      (Arrow (LIST_TYPE (PAIR_TYPE b (LIST_TYPE d)))
        (PAIR_TYPE
          (NAMESPACE_NAMESPACE_TYPE a b (PAIR_TYPE NUM (OPTION_TYPE (PAIR_TYPE c (LIST_TYPE (PAIR_TYPE NUM NUM))))))
          (SPTREE_SPT_TYPE NUM)))
      alloc_tags source_to_flat_alloc_tags_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE b (LIST_TYPE c)) -->
   PAIR_TYPE (NAMESPACE_NAMESPACE_TYPE a b NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (LIST_TYPE (PAIR_TYPE NUM NUM))))
    alloc_tags1 source_to_flat_alloc_tags1_v -/
theorem source_to_flat_alloc_tags1_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE b (LIST_TYPE c)))
      (PAIR_TYPE (NAMESPACE_NAMESPACE_TYPE a b NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (LIST_TYPE (PAIR_TYPE NUM NUM))))
      alloc_tags1 source_to_flat_alloc_tags1_v := by replayed

/- HOL4: FLATLANG_EXP_TYPE alloc_env_ref source_to_flat_alloc_env_ref_v -/
theorem source_to_flat_alloc_env_ref_v_thm : FLATLANG_EXP_TYPE alloc_env_ref source_to_flat_alloc_env_ref_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE a --> LIST_TYPE (PAIR_TYPE a SOURCE_TO_FLAT_VAR_NAME_TYPE)) alloc_defs
    source_to_flat_alloc_defs_v -/
theorem source_to_flat_alloc_defs_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE (PAIR_TYPE a SOURCE_TO_FLAT_VAR_NAME_TYPE)))) alloc_defs
      source_to_flat_alloc_defs_v := by replayed

/- HOL4: (SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE --> BOOL) tree_value source_lift_consts_tree_value_v -/
theorem source_lift_consts_tree_value_v_thm :
    Arrow SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE BOOL tree_value source_lift_consts_tree_value_v := by replayed

/- HOL4: (SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE --> FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) tree_fvs
    source_lift_consts_tree_fvs_v -/
theorem source_lift_consts_tree_fvs_v_thm :
    Arrow SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) tree_fvs
      source_lift_consts_tree_fvs_v := by replayed

/- HOL4: (SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE --> EXP_TYPE) tree_exp source_lift_consts_tree_exp_v -/
theorem source_lift_consts_tree_exp_v_thm :
    Arrow SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE EXP_TYPE tree_exp source_lift_consts_tree_exp_v := by replayed

/- HOL4: FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE str_empty source_lift_consts_str_empty_v -/
theorem source_lift_consts_str_empty_v_thm :
    FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE str_empty source_lift_consts_str_empty_v := by replayed

/- HOL4: (FMAP_TYPE fast_compare STRING_TYPE STRING_TYPE --> ID_TYPE STRING_TYPE STRING_TYPE -->
   ID_TYPE STRING_TYPE STRING_TYPE) rename_var source_lift_consts_rename_var_v -/
theorem source_lift_consts_rename_var_v_thm :
    Arrow (FMAP_TYPE fast_compare STRING_TYPE STRING_TYPE)
      (Arrow (ID_TYPE STRING_TYPE STRING_TYPE) (ID_TYPE STRING_TYPE STRING_TYPE)) rename_var
      source_lift_consts_rename_var_v := by replayed

/- HOL4: (NUM --> STRING_TYPE) make_name source_lift_consts_make_name_v -/
theorem source_lift_consts_make_name_v_thm : Arrow NUM STRING_TYPE make_name source_lift_consts_make_name_v := by replayed

/- HOL4: (LIST_TYPE DEC_TYPE --> DEC_TYPE --> DEC_TYPE) make_local source_lift_consts_make_local_v -/
theorem source_lift_consts_make_local_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) (Arrow DEC_TYPE DEC_TYPE) make_local source_lift_consts_make_local_v := by replayed

/- HOL4: (SOURCE_LIFT_CONSTS_LIFT_MODE_TYPE --> FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE -->
   FMAP_TYPE fast_compare STRING_TYPE STRING_TYPE -->
   PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)) -->
   SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE -->
   PAIR_TYPE EXP_TYPE (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))
    lower_exp source_lift_consts_lower_exp_v -/
theorem source_lift_consts_lower_exp_v_thm :
    Arrow SOURCE_LIFT_CONSTS_LIFT_MODE_TYPE
      (Arrow (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)
        (Arrow (FMAP_TYPE fast_compare STRING_TYPE STRING_TYPE)
          (Arrow (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))
            (Arrow SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE
              (PAIR_TYPE EXP_TYPE
                (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))))))
      lower_exp source_lift_consts_lower_exp_v := by replayed

/- HOL4: (SOURCE_LIFT_CONSTS_LIFT_MODE_TYPE --> FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE -->
   FMAP_TYPE fast_compare STRING_TYPE STRING_TYPE -->
   PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)) -->
   LIST_TYPE PAT_TYPE --> LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE))
     (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))) lift_pes
    source_lift_consts_lift_pes_v -/
theorem source_lift_consts_lift_pes_v_thm :
    Arrow SOURCE_LIFT_CONSTS_LIFT_MODE_TYPE
      (Arrow (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)
        (Arrow (FMAP_TYPE fast_compare STRING_TYPE STRING_TYPE)
          (Arrow (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))
            (Arrow (LIST_TYPE PAT_TYPE)
              (Arrow (LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE)
                (PAIR_TYPE (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE))
                  (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))))))))
      lift_pes source_lift_consts_lift_pes_v := by replayed

/- HOL4: (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE --> FMAP_TYPE fast_compare STRING_TYPE STRING_TYPE -->
   PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)) -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE STRING_TYPE) --> LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)))
     (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))) lift_funs
    source_lift_consts_lift_funs_v -/
theorem source_lift_consts_lift_funs_v_thm :
    Arrow (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)
      (Arrow (FMAP_TYPE fast_compare STRING_TYPE STRING_TYPE)
        (Arrow (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))
          (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE STRING_TYPE))
            (Arrow (LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE)
              (PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)))
                (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))))))
      lift_funs source_lift_consts_lift_funs_v := by replayed

/- HOL4: (SOURCE_LIFT_CONSTS_LIFT_MODE_TYPE --> FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE -->
   FMAP_TYPE fast_compare STRING_TYPE STRING_TYPE -->
   PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)) -->
   LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE -->
   PAIR_TYPE (LIST_TYPE EXP_TYPE)
     (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))) lift_exps
    source_lift_consts_lift_exps_v -/
theorem source_lift_consts_lift_exps_v_thm :
    Arrow SOURCE_LIFT_CONSTS_LIFT_MODE_TYPE
      (Arrow (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)
        (Arrow (FMAP_TYPE fast_compare STRING_TYPE STRING_TYPE)
          (Arrow (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))
            (Arrow (LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE)
              (PAIR_TYPE (LIST_TYPE EXP_TYPE)
                (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))))))
      lift_exps source_lift_consts_lift_exps_v := by replayed

/- HOL4: (SOURCE_LIFT_CONSTS_LIFT_MODE_TYPE --> FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE -->
   FMAP_TYPE fast_compare STRING_TYPE STRING_TYPE -->
   PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)) -->
   SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE -->
   PAIR_TYPE EXP_TYPE (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))
    lift_exp source_lift_consts_lift_exp_v -/
theorem source_lift_consts_lift_exp_v_thm :
    Arrow SOURCE_LIFT_CONSTS_LIFT_MODE_TYPE
      (Arrow (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)
        (Arrow (FMAP_TYPE fast_compare STRING_TYPE STRING_TYPE)
          (Arrow (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))
            (Arrow SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE
              (PAIR_TYPE EXP_TYPE
                (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))))))
      lift_exp source_lift_consts_lift_exp_v := by replayed

/- HOL4: (EXP_TYPE --> BOOL) is_word64_lit source_lift_consts_is_word64_lit_v -/
theorem source_lift_consts_is_word64_lit_v_thm :
    Arrow EXP_TYPE BOOL is_word64_lit source_lift_consts_is_word64_lit_v := by replayed

/- HOL4: (EXP_TYPE --> BOOL) is_trivial source_lift_consts_is_trivial_v -/
theorem source_lift_consts_is_trivial_v_thm : Arrow EXP_TYPE BOOL is_trivial source_lift_consts_is_trivial_v := by replayed

/- HOL4: (ID_TYPE STRING_TYPE STRING_TYPE --> BOOL) is_shift_name source_lift_consts_is_shift_name_v -/
theorem source_lift_consts_is_shift_name_v_thm :
    Arrow (ID_TYPE STRING_TYPE STRING_TYPE) BOOL is_shift_name source_lift_consts_is_shift_name_v := by replayed

/- HOL4: (EXP_TYPE --> BOOL) is_shift_call source_lift_consts_is_shift_call_v -/
theorem source_lift_consts_is_shift_call_v_thm :
    Arrow EXP_TYPE BOOL is_shift_call source_lift_consts_is_shift_call_v := by replayed

/- HOL4: (OP_TYPE --> LIST_TYPE EXP_TYPE --> BOOL) is_lit_shift source_lift_consts_is_lit_shift_v -/
theorem source_lift_consts_is_lit_shift_v_thm :
    Arrow OP_TYPE (Arrow (LIST_TYPE EXP_TYPE) BOOL) is_lit_shift source_lift_consts_is_lit_shift_v := by replayed

/- HOL4: (EXP_TYPE --> BOOL) is_Fun source_lift_consts_is_fun_v -/
theorem source_lift_consts_is_fun_v_thm : Arrow EXP_TYPE BOOL is_Fun source_lift_consts_is_fun_v := by replayed

/- HOL4: (EXP_TYPE --> PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)) -->
   PAIR_TYPE EXP_TYPE (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))
    emit_value source_lift_consts_emit_value_v -/
theorem source_lift_consts_emit_value_v_thm :
    Arrow EXP_TYPE
      (Arrow (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))
        (PAIR_TYPE EXP_TYPE
          (PAIR_TYPE NUM (PAIR_TYPE (LIST_TYPE DEC_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))))
      emit_value source_lift_consts_emit_value_v := by replayed

/- HOL4: (b --> PAIR_TYPE a (PAIR_TYPE (LIST_TYPE b) c) --> PAIR_TYPE a (PAIR_TYPE (LIST_TYPE b) c)) emit_dec
    source_lift_consts_emit_dec_v -/
theorem source_lift_consts_emit_dec_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : β → v → Prop) (a : α → v → Prop) (c : γ → v → Prop) :
    Arrow b (Arrow (PAIR_TYPE a (PAIR_TYPE (LIST_TYPE b) c)) (PAIR_TYPE a (PAIR_TYPE (LIST_TYPE b) c))) emit_dec
      source_lift_consts_emit_dec_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> FMAP_TYPE fast_compare STRING_TYPE a --> FMAP_TYPE fast_compare STRING_TYPE a) delete_all
    source_lift_consts_delete_all_v -/
theorem source_lift_consts_delete_all_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow (FMAP_TYPE fast_compare STRING_TYPE a) (FMAP_TYPE fast_compare STRING_TYPE a))
      delete_all source_lift_consts_delete_all_v := by replayed

/- HOL4: (LIST_TYPE DEC_TYPE --> LIST_TYPE DEC_TYPE) compile_decs source_lift_consts_compile_decs_v -/
theorem source_lift_consts_compile_decs_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) (LIST_TYPE DEC_TYPE) source_lift_consts.compile_decs source_lift_consts_compile_decs_v := by replayed

/- HOL4: (DEC_TYPE --> DEC_TYPE) compile_dec source_lift_consts_compile_dec_v -/
theorem source_lift_consts_compile_dec_v_thm :
    Arrow DEC_TYPE DEC_TYPE source_lift_consts.compile_dec source_lift_consts_compile_dec_v := by replayed

/- HOL4: (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE --> LIST_TYPE STRING_TYPE -->
   PAIR_TYPE NUM (PAIR_TYPE a (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)) -->
   PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE NUM (PAIR_TYPE a (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))
    choose_names source_lift_consts_choose_names_v -/
theorem source_lift_consts_choose_names_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)
      (Arrow (LIST_TYPE STRING_TYPE)
        (Arrow (PAIR_TYPE NUM (PAIR_TYPE a (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))
          (PAIR_TYPE (LIST_TYPE STRING_TYPE)
            (PAIR_TYPE NUM (PAIR_TYPE a (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))))
      choose_names source_lift_consts_choose_names_v := by replayed

/- HOL4: (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE --> STRING_TYPE -->
   PAIR_TYPE NUM (PAIR_TYPE a (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)) -->
   PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM (PAIR_TYPE a (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))) choose_name
    source_lift_consts_choose_name_v -/
theorem source_lift_consts_choose_name_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)
      (Arrow STRING_TYPE
        (Arrow (PAIR_TYPE NUM (PAIR_TYPE a (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))
          (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM (PAIR_TYPE a (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))))
      choose_name source_lift_consts_choose_name_v := by replayed

/- HOL4: (STRING_TYPE --> NUM --> NUM) bump source_lift_consts_bump_v -/
theorem source_lift_consts_bump_v_thm : Arrow STRING_TYPE (Arrow NUM NUM) bump source_lift_consts_bump_v := by replayed

/- HOL4: (NUM --> LIST_TYPE PAT_TYPE --> NUM) bump_pats source_lift_consts_bump_pats_v -/
theorem source_lift_consts_bump_pats_v_thm :
    Arrow NUM (Arrow (LIST_TYPE PAT_TYPE) NUM) bump_pats source_lift_consts_bump_pats_v := by replayed

/- HOL4: (NUM --> PAT_TYPE --> NUM) bump_pat source_lift_consts_bump_pat_v -/
theorem source_lift_consts_bump_pat_v_thm :
    Arrow NUM (Arrow PAT_TYPE NUM) bump_pat source_lift_consts_bump_pat_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> NUM --> NUM) bump_all source_lift_consts_bump_all_v -/
theorem source_lift_consts_bump_all_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow NUM NUM) bump_all source_lift_consts_bump_all_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE -->
   FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) bind_all source_lift_consts_bind_all_v -/
theorem source_lift_consts_bind_all_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)) bind_all
      source_lift_consts_bind_all_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE) -->
   PAIR_TYPE (LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE)
     (PAIR_TYPE NUM (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))) annotate_pes source_lift_consts_annotate_pes_v -/
theorem source_lift_consts_annotate_pes_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE))
        (PAIR_TYPE (LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE)
          (PAIR_TYPE NUM (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))
      annotate_pes source_lift_consts_annotate_pes_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) -->
   PAIR_TYPE (LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE)
     (PAIR_TYPE NUM (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))) annotate_funs source_lift_consts_annotate_funs_v -/
theorem source_lift_consts_annotate_funs_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)))
        (PAIR_TYPE (LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE)
          (PAIR_TYPE NUM (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))
      annotate_funs source_lift_consts_annotate_funs_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> LIST_TYPE EXP_TYPE -->
   PAIR_TYPE (LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE)
     (PAIR_TYPE NUM (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))) annotate_exps source_lift_consts_annotate_exps_v -/
theorem source_lift_consts_annotate_exps_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (LIST_TYPE EXP_TYPE)
        (PAIR_TYPE (LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE)
          (PAIR_TYPE NUM (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))
      annotate_exps source_lift_consts_annotate_exps_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> EXP_TYPE -->
   PAIR_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE (PAIR_TYPE NUM (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE)))
    annotate_exp source_lift_consts_annotate_exp_v -/
theorem source_lift_consts_annotate_exp_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow EXP_TYPE
        (PAIR_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE (PAIR_TYPE NUM (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE))))
      annotate_exp source_lift_consts_annotate_exp_v := by replayed

/- HOL4: (OP_TYPE --> LIST_TYPE EXP_TYPE --> BOOL) allow_lift source_lift_consts_allow_lift_v -/
theorem source_lift_consts_allow_lift_v_thm :
    Arrow OP_TYPE (Arrow (LIST_TYPE EXP_TYPE) BOOL) allow_lift source_lift_consts_allow_lift_v := by replayed

/- HOL4: (LIST_TYPE DEC_TYPE --> DEC_TYPE --> OPTION_TYPE (PAIR_TYPE (LIST_TYPE DEC_TYPE) DEC_TYPE)) lift_lets
    source_let_lift_lets_v -/
theorem source_let_lift_lets_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) (Arrow DEC_TYPE (OPTION_TYPE (PAIR_TYPE (LIST_TYPE DEC_TYPE) DEC_TYPE))) lift_lets
      source_let_lift_lets_v := by replayed

/- HOL4: (DEC_TYPE --> OPTION_TYPE (PAIR_TYPE DEC_TYPE DEC_TYPE)) lift_let source_let_lift_let_v -/
theorem source_let_lift_let_v_thm :
    Arrow DEC_TYPE (OPTION_TYPE (PAIR_TYPE DEC_TYPE DEC_TYPE)) lift_let source_let_lift_let_v := by replayed

/- HOL4: (EXP_TYPE --> OPTION_TYPE (PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE))) EXP_TYPE))
    dest_Letrec source_let_dest_letrec_v -/
theorem source_let_dest_letrec_v_thm :
    Arrow EXP_TYPE (OPTION_TYPE (PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE))) EXP_TYPE))
      dest_Letrec source_let_dest_letrec_v := by replayed

/- HOL4: (EXP_TYPE --> OPTION_TYPE (PAIR_TYPE (OPTION_TYPE STRING_TYPE) (PAIR_TYPE EXP_TYPE EXP_TYPE))) dest_Let
    source_let_dest_let_v -/
theorem source_let_dest_let_v_thm :
    Arrow EXP_TYPE (OPTION_TYPE (PAIR_TYPE (OPTION_TYPE STRING_TYPE) (PAIR_TYPE EXP_TYPE EXP_TYPE))) dest_Let
      source_let_dest_let_v := by replayed

/- HOL4: (LIST_TYPE DEC_TYPE --> LIST_TYPE DEC_TYPE) compile_decs source_let_compile_decs_v -/
theorem source_let_compile_decs_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) (LIST_TYPE DEC_TYPE) source_let.compile_decs source_let_compile_decs_v := by replayed

/- HOL4: (STRING_TYPE --> STRING_TYPE) rename source_eval_init_rename_v -/
theorem source_eval_init_rename_v_thm : Arrow STRING_TYPE STRING_TYPE rename source_eval_init_rename_v := by replayed

/- HOL4: (ID_TYPE a STRING_TYPE --> ID_TYPE a STRING_TYPE) rename_id source_eval_init_rename_id_v -/
theorem source_eval_init_rename_id_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (ID_TYPE a STRING_TYPE) (ID_TYPE a STRING_TYPE) rename_id source_eval_init_rename_id_v := by replayed

/- HOL4: DEC_TYPE prelude source_eval_init_prelude_v -/
theorem source_eval_init_prelude_v_thm : DEC_TYPE prelude source_eval_init_prelude_v := by replayed

/- HOL4: EXP_TYPE init_body source_eval_init_init_body_v -/
theorem source_eval_init_init_body_v_thm : EXP_TYPE init_body source_eval_init_init_body_v := by replayed

/- HOL4: (LIST_TYPE DEC_TYPE --> LIST_TYPE DEC_TYPE) inc_compile_decs source_eval_init_inc_compile_decs_v -/
theorem source_eval_init_inc_compile_decs_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) (LIST_TYPE DEC_TYPE) inc_compile_decs source_eval_init_inc_compile_decs_v := by replayed

/- HOL4: EXP_TYPE eval_fail source_eval_init_eval_fail_v -/
theorem source_eval_init_eval_fail_v_thm : EXP_TYPE eval_fail source_eval_init_eval_fail_v := by replayed

/- HOL4: EXP_TYPE eval_body source_eval_init_eval_body_v -/
theorem source_eval_init_eval_body_v_thm : EXP_TYPE eval_body source_eval_init_eval_body_v := by replayed

/- HOL4: (PAT_TYPE --> PAT_TYPE) compile_pat source_eval_init_compile_pat_v -/
theorem source_eval_init_compile_pat_v_thm :
    Arrow PAT_TYPE PAT_TYPE source_eval_init.compile_pat source_eval_init_compile_pat_v := by replayed

/- HOL4: (EXP_TYPE --> EXP_TYPE) compile_exp source_eval_init_compile_exp_v -/
theorem source_eval_init_compile_exp_v_thm :
    Arrow EXP_TYPE EXP_TYPE source_eval_init.compile_exp source_eval_init_compile_exp_v := by replayed

/- HOL4: (LIST_TYPE DEC_TYPE --> LIST_TYPE DEC_TYPE) compile_decs source_eval_init_compile_decs_v -/
theorem source_eval_init_compile_decs_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) (LIST_TYPE DEC_TYPE) source_eval_init.compile_decs source_eval_init_compile_decs_v := by replayed

/- HOL4: (DEC_TYPE --> DEC_TYPE) compile_dec source_eval_init_compile_dec_v -/
theorem source_eval_init_compile_dec_v_thm :
    Arrow DEC_TYPE DEC_TYPE source_eval_init.compile_dec source_eval_init_compile_dec_v := by replayed

/- HOL4: (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE --> DEC_TYPE -->
   PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) update_names
    source_dce_update_names_v -/
theorem source_dce_update_names_v_thm :
    Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
      (Arrow DEC_TYPE (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)) update_names
      source_dce_update_names_v := by replayed

/- HOL4:  [.] (LIST_TYPE (PAIR_TYPE a b) --> a --> b --> LIST_TYPE (PAIR_TYPE a b)) upd_alist source_dce_upd_alist_v -/
theorem source_dce_upd_alist_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    EqualityType a →
      Arrow (LIST_TYPE (PAIR_TYPE a b)) (Arrow a (Arrow b (LIST_TYPE (PAIR_TYPE a b)))) upd_alist source_dce_upd_alist_v := by replayed

/- HOL4: (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE -->
   PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE -->
   PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) union_names
    source_dce_union_names_v -/
theorem source_dce_union_names_v_thm :
    Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
      (Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
        (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE))
      union_names source_dce_union_names_v := by replayed

/- HOL4: (SOURCE_DCE_LONG_NAMES_TYPE --> SOURCE_DCE_LONG_NAMES_TYPE --> SOURCE_DCE_LONG_NAMES_TYPE) union_longs
    source_dce_union_longs_v -/
theorem source_dce_union_longs_v_thm :
    Arrow SOURCE_DCE_LONG_NAMES_TYPE (Arrow SOURCE_DCE_LONG_NAMES_TYPE SOURCE_DCE_LONG_NAMES_TYPE) union_longs
      source_dce_union_longs_v := by replayed

/- HOL4: (PAT_TYPE --> BOOL) total_pat source_dce_total_pat_v -/
theorem source_dce_total_pat_v_thm : Arrow PAT_TYPE BOOL total_pat source_dce_total_pat_v := by replayed

/- HOL4: (LIST_TYPE PAT_TYPE --> BOOL) total_pat_list source_dce_total_pat_list_v -/
theorem source_dce_total_pat_list_v_thm :
    Arrow (LIST_TYPE PAT_TYPE) BOOL total_pat_list source_dce_total_pat_list_v := by replayed

/- HOL4: (STRING_TYPE --> PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE -->
   PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) strip_mod source_dce_strip_mod_v -/
theorem source_dce_strip_mod_v_thm :
    Arrow STRING_TYPE
      (Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
        (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE))
      strip_mod source_dce_strip_mod_v := by replayed

/- HOL4: (OP_TYPE --> BOOL) pure_op source_dce_pure_op_v -/
theorem source_dce_pure_op_v_thm : Arrow OP_TYPE BOOL pure_op source_dce_pure_op_v := by replayed

/- HOL4: (EXP_TYPE --> BOOL) pure_exp source_dce_pure_exp_v -/
theorem source_dce_pure_exp_v_thm : Arrow EXP_TYPE BOOL pure_exp source_dce_pure_exp_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE) --> BOOL) pure_exp_pes source_dce_pure_exp_pes_v -/
theorem source_dce_pure_exp_pes_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE)) BOOL pure_exp_pes source_dce_pure_exp_pes_v := by replayed

/- HOL4: (LIST_TYPE EXP_TYPE --> BOOL) pure_exp_list source_dce_pure_exp_list_v -/
theorem source_dce_pure_exp_list_v_thm :
    Arrow (LIST_TYPE EXP_TYPE) BOOL pure_exp_list source_dce_pure_exp_list_v := by replayed

/- HOL4: (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE --> PAT_TYPE --> PAT_TYPE)
    prune_pat source_dce_prune_pat_v -/
theorem source_dce_prune_pat_v_thm :
    Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) (Arrow PAT_TYPE PAT_TYPE)
      prune_pat source_dce_prune_pat_v := by replayed

/- HOL4: (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE --> LIST_TYPE PAT_TYPE -->
   LIST_TYPE PAT_TYPE) prune_pat_list source_dce_prune_pat_list_v -/
theorem source_dce_prune_pat_list_v_thm :
    Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
      (Arrow (LIST_TYPE PAT_TYPE) (LIST_TYPE PAT_TYPE)) prune_pat_list source_dce_prune_pat_list_v := by replayed

/- HOL4: (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE --> DEC_TYPE --> DEC_TYPE)
    prune_dec source_dce_prune_dec_v -/
theorem source_dce_prune_dec_v_thm :
    Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) (Arrow DEC_TYPE DEC_TYPE)
      prune_dec source_dce_prune_dec_v := by replayed

/- HOL4: (LIST_TYPE DEC_TYPE --> BOOL) open_free_decs source_dce_open_free_decs_v -/
theorem source_dce_open_free_decs_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) BOOL open_free_decs source_dce_open_free_decs_v := by replayed

/- HOL4: (DEC_TYPE --> BOOL) open_free_dec source_dce_open_free_dec_v -/
theorem source_dce_open_free_dec_v_thm : Arrow DEC_TYPE BOOL open_free_dec source_dce_open_free_dec_v := by replayed

/- HOL4: (EXP_TYPE --> BOOL) no_Open source_dce_no_open_v -/
theorem source_dce_no_open_v_thm : Arrow EXP_TYPE BOOL no_Open source_dce_no_open_v := by replayed

/- HOL4: (SOURCE_DCE_LONG_NAMES_TYPE --> STRING_TYPE -->
   PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) lookup_mod
    source_dce_lookup_mod_v -/
theorem source_dce_lookup_mod_v_thm :
    Arrow SOURCE_DCE_LONG_NAMES_TYPE
      (Arrow STRING_TYPE (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)) lookup_mod
      source_dce_lookup_mod_v := by replayed

/- HOL4: (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE --> STRING_TYPE --> BOOL) is_used
    source_dce_is_used_v -/
theorem source_dce_is_used_v_thm :
    Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) (Arrow STRING_TYPE BOOL)
      is_used source_dce_is_used_v := by replayed

/- HOL4: (EXP_TYPE --> BOOL) is_Open source_dce_is_open_v -/
theorem source_dce_is_open_v_thm : Arrow EXP_TYPE BOOL is_Open source_dce_is_open_v := by replayed

/- HOL4: (SOURCE_DCE_LONG_NAMES_TYPE --> STRING_TYPE -->
   PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE --> SOURCE_DCE_LONG_NAMES_TYPE)
    insert_mod source_dce_insert_mod_v -/
theorem source_dce_insert_mod_v_thm :
    Arrow SOURCE_DCE_LONG_NAMES_TYPE
      (Arrow STRING_TYPE
        (Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
          SOURCE_DCE_LONG_NAMES_TYPE))
      insert_mod source_dce_insert_mod_v := by replayed

/- HOL4: (LIST_TYPE DEC_TYPE --> BOOL) has_Denv_decs source_dce_has_denv_decs_v -/
theorem source_dce_has_denv_decs_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) BOOL has_Denv_decs source_dce_has_denv_decs_v := by replayed

/- HOL4: (DEC_TYPE --> BOOL) has_Denv_dec source_dce_has_denv_dec_v -/
theorem source_dce_has_denv_dec_v_thm : Arrow DEC_TYPE BOOL has_Denv_dec source_dce_has_denv_dec_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE -->
   EXP_TYPE --> PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) free_vars
    source_dce_free_vars_v -/
theorem source_dce_free_vars_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
        (Arrow EXP_TYPE (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)))
      free_vars source_dce_free_vars_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE -->
   LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE) -->
   PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) free_vars_pes
    source_dce_free_vars_pes_v -/
theorem source_dce_free_vars_pes_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
        (Arrow (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE))
          (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)))
      free_vars_pes source_dce_free_vars_pes_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE -->
   LIST_TYPE EXP_TYPE --> PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
    free_vars_list source_dce_free_vars_list_v -/
theorem source_dce_free_vars_list_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
        (Arrow (LIST_TYPE EXP_TYPE)
          (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)))
      free_vars_list source_dce_free_vars_list_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) -->
   PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) free_vars_funs
    source_dce_free_vars_funs_v -/
theorem source_dce_free_vars_funs_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
        (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)))
          (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)))
      free_vars_funs source_dce_free_vars_funs_v := by replayed

/- HOL4: (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE --> DEC_TYPE -->
   PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) free_vars_dec
    source_dce_free_vars_dec_v -/
theorem source_dce_free_vars_dec_v_thm :
    Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
      (Arrow DEC_TYPE (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)) free_vars_dec
      source_dce_free_vars_dec_v := by replayed

/- HOL4: PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE empty_names
    source_dce_empty_names_v -/
theorem source_dce_empty_names_v_thm :
    PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE empty_names
      source_dce_empty_names_v := by replayed

/- HOL4: (EXP_TYPE --> OPTION_TYPE INT) dest_int_lit source_dce_dest_int_lit_v -/
theorem source_dce_dest_int_lit_v_thm :
    Arrow EXP_TYPE (OPTION_TYPE INT) dest_int_lit source_dce_dest_int_lit_v := by replayed

/- HOL4: (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE --> LIST_TYPE STRING_TYPE -->
   PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) delete_names
    source_dce_delete_names_v -/
theorem source_dce_delete_names_v_thm :
    Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
      (Arrow (LIST_TYPE STRING_TYPE)
        (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE))
      delete_names source_dce_delete_names_v := by replayed

/- HOL4: (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE --> STRING_TYPE -->
   PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) delete_name
    source_dce_delete_name_v -/
theorem source_dce_delete_name_v_thm :
    Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
      (Arrow STRING_TYPE (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE))
      delete_name source_dce_delete_name_v := by replayed

/- HOL4: (DEC_TYPE --> LIST_TYPE STRING_TYPE) dec_binds source_dce_dec_binds_v -/
theorem source_dce_dec_binds_v_thm : Arrow DEC_TYPE (LIST_TYPE STRING_TYPE) dec_binds source_dce_dec_binds_v := by replayed

/- HOL4: (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE --> LIST_TYPE DEC_TYPE -->
   PAIR_TYPE (APP_LIST_TYPE DEC_TYPE)
     (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)) dce_decs
    source_dce_dce_decs_v -/
theorem source_dce_dce_decs_v_thm :
    Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
      (Arrow (LIST_TYPE DEC_TYPE)
        (PAIR_TYPE (APP_LIST_TYPE DEC_TYPE)
          (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)))
      dce_decs source_dce_dce_decs_v := by replayed

/- HOL4: (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE --> DEC_TYPE -->
   PAIR_TYPE (APP_LIST_TYPE DEC_TYPE)
     (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)) dce_dec source_dce_dce_dec_v -/
theorem source_dce_dce_dec_v_thm :
    Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
      (Arrow DEC_TYPE
        (PAIR_TYPE (APP_LIST_TYPE DEC_TYPE)
          (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)))
      dce_dec source_dce_dce_dec_v := by replayed

/- HOL4: (LIST_TYPE DEC_TYPE --> LIST_TYPE DEC_TYPE) compile_decs source_dce_compile_decs_v -/
theorem source_dce_compile_decs_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) (LIST_TYPE DEC_TYPE) source_dce.compile_decs source_dce_compile_decs_v := by replayed

/- HOL4: (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE --> DEC_TYPE --> BOOL) can_remove
    source_dce_can_remove_v -/
theorem source_dce_can_remove_v_thm :
    Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) (Arrow DEC_TYPE BOOL)
      can_remove source_dce_can_remove_v := by replayed

/- HOL4: (OP_TYPE --> BOOL) alloc_op source_dce_alloc_op_v -/
theorem source_dce_alloc_op_v_thm : Arrow OP_TYPE BOOL alloc_op source_dce_alloc_op_v := by replayed

/- HOL4: (OP_TYPE --> LIST_TYPE EXP_TYPE --> BOOL) alloc_app source_dce_alloc_app_v -/
theorem source_dce_alloc_app_v_thm :
    Arrow OP_TYPE (Arrow (LIST_TYPE EXP_TYPE) BOOL) alloc_app source_dce_alloc_app_v := by replayed

/- HOL4: (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE -->
   ID_TYPE STRING_TYPE STRING_TYPE -->
   PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE) add_name source_dce_add_name_v -/
theorem source_dce_add_name_v_thm :
    Arrow (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE)
      (Arrow (ID_TYPE STRING_TYPE STRING_TYPE)
        (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE))
      add_name source_dce_add_name_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM NUM) --> LIST_TYPE PATTERN_EXH_CTOR_TYPE) tag_ctors pattern_exh_tag_ctors_v -/
theorem pattern_exh_tag_ctors_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM NUM)) (LIST_TYPE PATTERN_EXH_CTOR_TYPE) tag_ctors pattern_exh_tag_ctors_v := by replayed

/- HOL4: (PATTERN_EXH_CTOR_TYPE --> LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE --> LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE))
    spec_row pattern_exh_spec_row_v -/
theorem pattern_exh_spec_row_v_thm :
    Arrow PATTERN_EXH_CTOR_TYPE
      (Arrow (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE))) spec_row
      pattern_exh_spec_row_v := by replayed

/- HOL4: (LIST_TYPE PATTERN_EXH_CTOR_TYPE --> LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) -->
   LIST_TYPE (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE))) spec_mats pattern_exh_spec_mats_v -/
theorem pattern_exh_spec_mats_v_thm :
    Arrow (LIST_TYPE PATTERN_EXH_CTOR_TYPE)
      (Arrow (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE))
        (LIST_TYPE (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE))))
      spec_mats pattern_exh_spec_mats_v := by replayed

/- HOL4: (PATTERN_EXH_CTOR_TYPE --> LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) -->
   LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) spec_mat pattern_exh_spec_mat_v -/
theorem pattern_exh_spec_mat_v_thm :
    Arrow PATTERN_EXH_CTOR_TYPE
      (Arrow (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)))
      spec_mat pattern_exh_spec_mat_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a) --> LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) or_rows
    pattern_exh_or_rows_v -/
theorem pattern_exh_or_rows_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a)) (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) or_rows
      pattern_exh_or_rows_v := by replayed

/- HOL4: (LIST_TYPE a --> LIST_TYPE (LIST_TYPE a)) mk_rows pattern_exh_mk_rows_v -/
theorem pattern_exh_mk_rows_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (LIST_TYPE (LIST_TYPE a)) mk_rows pattern_exh_mk_rows_v := by replayed

/- HOL4: (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE --> LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) mk_refs pattern_exh_mk_refs_v -/
theorem pattern_exh_mk_refs_v_thm :
    Arrow (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) mk_refs pattern_exh_mk_refs_v := by replayed

/- HOL4: (LIST_TYPE a --> LIST_TYPE (LIST_TYPE a) --> LIST_TYPE (LIST_TYPE a)) mk_prods pattern_exh_mk_prods_v -/
theorem pattern_exh_mk_prods_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE (LIST_TYPE a)) (LIST_TYPE (LIST_TYPE a))) mk_prods pattern_exh_mk_prods_v := by replayed

/- HOL4: (OPTION_TYPE (PAIR_TYPE NUM (OPTION_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)))) -->
   LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) --> LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) mk_conses
    pattern_exh_mk_conses_v -/
theorem pattern_exh_mk_conses_v_thm :
    Arrow (OPTION_TYPE (PAIR_TYPE NUM (OPTION_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)))))
      (Arrow (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) mk_conses
      pattern_exh_mk_conses_v := by replayed

/- HOL4: (PATTERN_SEMANTICS_PAT_TYPE --> LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) expand pattern_exh_expand_v -/
theorem pattern_exh_expand_v_thm :
    Arrow PATTERN_SEMANTICS_PAT_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) expand pattern_exh_expand_v := by replayed

/- HOL4: (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE --> LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) expand_list
    pattern_exh_expand_list_v -/
theorem pattern_exh_expand_list_v_thm :
    Arrow (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) expand_list
      pattern_exh_expand_list_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a) --> BOOL) exh_rows pattern_exh_exh_rows_v -/
theorem pattern_exh_exh_rows_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a)) BOOL exh_rows pattern_exh_exh_rows_v := by replayed

end from_cakeProg
