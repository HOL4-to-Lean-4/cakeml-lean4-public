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

/- HOL4: (LIST_TYPE (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) --> BOOL) exh_mats pattern_exh_exh_mats_v -/
theorem pattern_exh_exh_mats_v_thm :
    Arrow (LIST_TYPE (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE))) BOOL exh_mats pattern_exh_exh_mats_v := by replayed

/- HOL4: (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) --> BOOL) exh_matrix pattern_exh_exh_matrix_v -/
theorem pattern_exh_exh_matrix_v_thm :
    Arrow (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) BOOL exh_matrix pattern_exh_exh_matrix_v := by replayed

/- HOL4: (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE --> LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) default_row
    pattern_exh_default_row_v -/
theorem pattern_exh_default_row_v_thm :
    Arrow (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) default_row
      pattern_exh_default_row_v := by replayed

/- HOL4: (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) --> LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) default_mat
    pattern_exh_default_mat_v -/
theorem pattern_exh_default_mat_v_thm :
    Arrow (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE))
      default_mat pattern_exh_default_mat_v := by replayed

/- HOL4: (PATTERN_SEMANTICS_PAT_TYPE --> OPTION_TYPE (LIST_TYPE PATTERN_EXH_CTOR_TYPE)) ctors_of pattern_exh_ctors_of_v -/
theorem pattern_exh_ctors_of_v_thm :
    Arrow PATTERN_SEMANTICS_PAT_TYPE (OPTION_TYPE (LIST_TYPE PATTERN_EXH_CTOR_TYPE)) ctors_of pattern_exh_ctors_of_v := by replayed

/- HOL4:  [.] (LIST_TYPE a --> LIST_TYPE a) ctor_nub pattern_exh_ctor_nub_v -/
theorem pattern_exh_ctor_nub_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a → Arrow (LIST_TYPE a) (LIST_TYPE a) ctor_nub pattern_exh_ctor_nub_v := by replayed

/- HOL4:  [.] (LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a) ctor_keep pattern_exh_ctor_keep_v -/
theorem pattern_exh_ctor_keep_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a → Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) ctor_keep pattern_exh_ctor_keep_v := by replayed

/- HOL4:  [.]
(OPTION_TYPE (LIST_TYPE a) --> OPTION_TYPE (LIST_TYPE a) --> OPTION_TYPE (LIST_TYPE a)) ctor_inter
    pattern_exh_ctor_inter_v -/
theorem pattern_exh_ctor_inter_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
      Arrow (OPTION_TYPE (LIST_TYPE a)) (Arrow (OPTION_TYPE (LIST_TYPE a)) (OPTION_TYPE (LIST_TYPE a))) ctor_inter
        pattern_exh_ctor_inter_v := by replayed

/- HOL4: (PATTERN_EXH_CTOR_TYPE --> NUM) ctor_arity pattern_exh_ctor_arity_v -/
theorem pattern_exh_ctor_arity_v_thm : Arrow PATTERN_EXH_CTOR_TYPE NUM ctor_arity pattern_exh_ctor_arity_v := by replayed

/- HOL4: (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) --> OPTION_TYPE (LIST_TYPE PATTERN_EXH_CTOR_TYPE)) col_ctors
    pattern_exh_col_ctors_v -/
theorem pattern_exh_col_ctors_v_thm :
    Arrow (LIST_TYPE (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE)) (OPTION_TYPE (LIST_TYPE PATTERN_EXH_CTOR_TYPE)) col_ctors
      pattern_exh_col_ctors_v := by replayed

/- HOL4: (NUM --> LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) anys pattern_exh_anys_v -/
theorem pattern_exh_anys_v_thm : Arrow NUM (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) anys pattern_exh_anys_v := by replayed

/- HOL4: (a --> LIST_TYPE (LIST_TYPE a) --> LIST_TYPE (LIST_TYPE a)) add_head pattern_exh_add_head_v -/
theorem pattern_exh_add_head_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a (Arrow (LIST_TYPE (LIST_TYPE a)) (LIST_TYPE (LIST_TYPE a))) add_head pattern_exh_add_head_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a) --> LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a))
    take_until_Any pattern_comp_take_until_any_v -/
theorem pattern_comp_take_until_any_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a)) (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a))
      take_until_Any pattern_comp_take_until_any_v := by replayed

/- HOL4: (LIST_TYPE NUM --> NUM --> LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE --> PATTERN_SEMANTICS_DGUARD_TYPE) pats_to_guard
    pattern_comp_pats_to_guard_v -/
theorem pattern_comp_pats_to_guard_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow NUM (Arrow (LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE) PATTERN_SEMANTICS_DGUARD_TYPE))
      pats_to_guard pattern_comp_pats_to_guard_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE NUM) --> PATTERN_SEMANTICS_DTREE_TYPE) pats_to_code
    pattern_comp_pats_to_code_v -/
theorem pattern_comp_pats_to_code_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE NUM)) PATTERN_SEMANTICS_DTREE_TYPE pats_to_code
      pattern_comp_pats_to_code_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PATTERN_SEMANTICS_PAT_TYPE --> PATTERN_SEMANTICS_DGUARD_TYPE) pat_to_guard
    pattern_comp_pat_to_guard_v -/
theorem pattern_comp_pat_to_guard_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow PATTERN_SEMANTICS_PAT_TYPE PATTERN_SEMANTICS_DGUARD_TYPE) pat_to_guard
      pattern_comp_pat_to_guard_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a) --> LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a))
    move_const_up pattern_comp_move_const_up_v -/
theorem pattern_comp_move_const_up_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a)) (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a))
      move_const_up pattern_comp_move_const_up_v := by replayed

/- HOL4: (PATTERN_SEMANTICS_DGUARD_TYPE --> PATTERN_SEMANTICS_DTREE_TYPE --> PATTERN_SEMANTICS_DTREE_TYPE -->
   PATTERN_SEMANTICS_DTREE_TYPE) mk_If pattern_comp_mk_if_v -/
theorem pattern_comp_mk_if_v_thm :
    Arrow PATTERN_SEMANTICS_DGUARD_TYPE
      (Arrow PATTERN_SEMANTICS_DTREE_TYPE (Arrow PATTERN_SEMANTICS_DTREE_TYPE PATTERN_SEMANTICS_DTREE_TYPE)) mk_If
      pattern_comp_mk_if_v := by replayed

/- HOL4: (PATTERN_SEMANTICS_DGUARD_TYPE --> PATTERN_SEMANTICS_DGUARD_TYPE --> PATTERN_SEMANTICS_DGUARD_TYPE) mk_Disj
    pattern_comp_mk_disj_v -/
theorem pattern_comp_mk_disj_v_thm :
    Arrow PATTERN_SEMANTICS_DGUARD_TYPE (Arrow PATTERN_SEMANTICS_DGUARD_TYPE PATTERN_SEMANTICS_DGUARD_TYPE) mk_Disj
      pattern_comp_mk_disj_v := by replayed

/- HOL4: (PATTERN_SEMANTICS_DGUARD_TYPE --> PATTERN_SEMANTICS_DGUARD_TYPE --> PATTERN_SEMANTICS_DGUARD_TYPE) mk_Conj
    pattern_comp_mk_conj_v -/
theorem pattern_comp_mk_conj_v_thm :
    Arrow PATTERN_SEMANTICS_DGUARD_TYPE (Arrow PATTERN_SEMANTICS_DGUARD_TYPE PATTERN_SEMANTICS_DGUARD_TYPE) mk_Conj
      pattern_comp_mk_conj_v := by replayed

/- HOL4: (PATTERN_SEMANTICS_DGUARD_TYPE --> BOOL) is_True pattern_comp_is_true_v -/
theorem pattern_comp_is_true_v_thm : Arrow PATTERN_SEMANTICS_DGUARD_TYPE BOOL is_True pattern_comp_is_true_v := by replayed

/- HOL4: (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a --> BOOL) is_Or_row pattern_comp_is_or_row_v -/
theorem pattern_comp_is_or_row_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a) BOOL is_Or_row pattern_comp_is_or_row_v := by replayed

/- HOL4: (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a --> BOOL) is_const_row pattern_comp_is_const_row_v -/
theorem pattern_comp_is_const_row_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a) BOOL is_const_row pattern_comp_is_const_row_v := by replayed

/- HOL4: (PATTERN_SEMANTICS_PAT_TYPE --> BOOL) is_Any pattern_comp_is_any_v -/
theorem pattern_comp_is_any_v_thm : Arrow PATTERN_SEMANTICS_PAT_TYPE BOOL is_Any pattern_comp_is_any_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a) --> LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a)) insert_Any
    pattern_comp_insert_any_v -/
theorem pattern_comp_insert_any_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a)) (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE a))
      insert_Any pattern_comp_insert_any_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PATTERN_COMMON_POSITION_TYPE) get_pos pattern_comp_get_pos_v -/
theorem pattern_comp_get_pos_v_thm :
    Arrow (LIST_TYPE NUM) PATTERN_COMMON_POSITION_TYPE get_pos pattern_comp_get_pos_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE NUM) --> PATTERN_SEMANTICS_DTREE_TYPE) comp pattern_comp_comp_v -/
theorem pattern_comp_comp_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE PATTERN_SEMANTICS_PAT_TYPE NUM)) PATTERN_SEMANTICS_DTREE_TYPE comp pattern_comp_comp_v := by replayed

/- HOL4: (b --> c --> NAMESPACE_NAMESPACE_TYPE a b c) nsSing namespace_nssing_v -/
theorem namespace_nssing_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) :
    Arrow b (Arrow c (NAMESPACE_NAMESPACE_TYPE a b c)) «namespace».nsSing namespace_nssing_v := by replayed

/- HOL4:  [.]
(LIST_TYPE m --> NAMESPACE_NAMESPACE_TYPE m n v --> OPTION_TYPE (NAMESPACE_NAMESPACE_TYPE m n v)) nsOpen
    namespace_nsopen_v -/
theorem namespace_nsopen_v_thm {mT nT vT : Type} [Nonempty mT] [Nonempty nT] [Nonempty vT] (m : mT → v → Prop) (n : nT → v → Prop) (v : vT → semanticPrimitives.v → Prop) :
    EqualityType m →
      Arrow (LIST_TYPE m) (Arrow (NAMESPACE_NAMESPACE_TYPE m n v) (OPTION_TYPE (NAMESPACE_NAMESPACE_TYPE m n v)))
        «namespace».nsOpen namespace_nsopen_v := by replayed

/- HOL4: ((v --> w) --> NAMESPACE_NAMESPACE_TYPE m n v --> NAMESPACE_NAMESPACE_TYPE m n w) nsMap namespace_nsmap_v -/
theorem namespace_nsmap_v_thm {mT nT vT wT : Type} [Nonempty mT] [Nonempty nT] [Nonempty vT] [Nonempty wT] (v : vT → semanticPrimitives.v → Prop) (w : wT → semanticPrimitives.v → Prop) (m : mT → semanticPrimitives.v → Prop) (n : nT → semanticPrimitives.v → Prop) :
    Arrow (Arrow v w) (Arrow (NAMESPACE_NAMESPACE_TYPE m n v) (NAMESPACE_NAMESPACE_TYPE m n w)) «namespace».nsMap
      namespace_nsmap_v := by replayed

/- HOL4:  [.]
(NAMESPACE_NAMESPACE_TYPE m n v --> LIST_TYPE m --> OPTION_TYPE (NAMESPACE_NAMESPACE_TYPE m n v)) nsLookupMod
    namespace_nslookupmod_v -/
theorem namespace_nslookupmod_v_thm {mT nT vT : Type} [Nonempty mT] [Nonempty nT] [Nonempty vT] (m : mT → v → Prop) (n : nT → v → Prop) (v : vT → semanticPrimitives.v → Prop) :
    EqualityType m →
      Arrow (NAMESPACE_NAMESPACE_TYPE m n v) (Arrow (LIST_TYPE m) (OPTION_TYPE (NAMESPACE_NAMESPACE_TYPE m n v)))
        «namespace».nsLookupMod namespace_nslookupmod_v := by replayed

/- HOL4:  [..] (NAMESPACE_NAMESPACE_TYPE m n v --> ID_TYPE m n --> OPTION_TYPE v) nsLookup namespace_nslookup_v -/
theorem namespace_nslookup_v_thm {mT nT vT : Type} [Nonempty mT] [Nonempty nT] [Nonempty vT] (m : mT → v → Prop) (n : nT → v → Prop) (v : vT → semanticPrimitives.v → Prop) :
    EqualityType m →
      EqualityType n →
        Arrow (NAMESPACE_NAMESPACE_TYPE m n v) (Arrow (ID_TYPE m n) (OPTION_TYPE v)) «namespace».nsLookup
          namespace_nslookup_v := by replayed

/- HOL4: (a --> NAMESPACE_NAMESPACE_TYPE a b c --> NAMESPACE_NAMESPACE_TYPE a b c) nsLift namespace_nslift_v -/
theorem namespace_nslift_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow a (Arrow (NAMESPACE_NAMESPACE_TYPE a b c) (NAMESPACE_NAMESPACE_TYPE a b c)) «namespace».nsLift
      namespace_nslift_v := by replayed

/- HOL4: NAMESPACE_NAMESPACE_TYPE a b c nsEmpty namespace_nsempty_v -/
theorem namespace_nsempty_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    NAMESPACE_NAMESPACE_TYPE a b c «namespace».nsEmpty namespace_nsempty_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE b c) --> NAMESPACE_NAMESPACE_TYPE a b c --> NAMESPACE_NAMESPACE_TYPE a b c) nsBindList
    namespace_nsbindlist_v -/
theorem namespace_nsbindlist_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE b c)) (Arrow (NAMESPACE_NAMESPACE_TYPE a b c) (NAMESPACE_NAMESPACE_TYPE a b c))
      «namespace».nsBindList namespace_nsbindlist_v := by replayed

/- HOL4: (b --> c --> NAMESPACE_NAMESPACE_TYPE a b c --> NAMESPACE_NAMESPACE_TYPE a b c) nsBind namespace_nsbind_v -/
theorem namespace_nsbind_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) :
    Arrow b (Arrow c (Arrow (NAMESPACE_NAMESPACE_TYPE a b c) (NAMESPACE_NAMESPACE_TYPE a b c))) «namespace».nsBind
      namespace_nsbind_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE a b c --> NAMESPACE_NAMESPACE_TYPE a b c --> NAMESPACE_NAMESPACE_TYPE a b c) nsAppend
    namespace_nsappend_v -/
theorem namespace_nsappend_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (NAMESPACE_NAMESPACE_TYPE a b c) (Arrow (NAMESPACE_NAMESPACE_TYPE a b c) (NAMESPACE_NAMESPACE_TYPE a b c))
      «namespace».nsAppend namespace_nsappend_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE b c) --> NAMESPACE_NAMESPACE_TYPE a b c) alist_to_ns namespace_alist_to_ns_v -/
theorem namespace_alist_to_ns_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE b c)) (NAMESPACE_NAMESPACE_TYPE a b c) «namespace».alist_to_ns namespace_alist_to_ns_v := by replayed

/- HOL4: (INT --> NUM --> INT) $** integer_int_exp_v -/
theorem integer_int_exp_v_thm : Arrow INT (Arrow NUM INT) int_exp integer_int_exp_v := by replayed

/- HOL4: (MAP_TYPE a b --> MAP_TYPE a c --> BOOL) mlmap_disjoint from_cakeprog_mlmap_disjoint_v -/
theorem from_cakeprog_mlmap_disjoint_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a c) BOOL) mlmap_disjoint from_cakeprog_mlmap_disjoint_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> FLATLANG_EXP_TYPE --> FLATLANG_EXP_TYPE --> FLATLANG_EXP_TYPE --> FLATLANG_EXP_TYPE)
    SmartIf flatlang_smartif_v -/
theorem flatlang_smartif_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE
      (Arrow FLATLANG_EXP_TYPE (Arrow FLATLANG_EXP_TYPE (Arrow FLATLANG_EXP_TYPE FLATLANG_EXP_TYPE))) SmartIf
      flatlang_smartif_v := by replayed

/- HOL4: (LIST_TYPE FLATLANG_PAT_TYPE --> LIST_TYPE STRING_TYPE) pats_bindings flatlang_pats_bindings_v -/
theorem flatlang_pats_bindings_v_thm :
    Arrow (LIST_TYPE FLATLANG_PAT_TYPE) (LIST_TYPE STRING_TYPE) flatLang.pats_bindings flatlang_pats_bindings_v := by replayed

/- HOL4: (FLATLANG_PAT_TYPE --> LIST_TYPE STRING_TYPE) pat_bindings flatlang_pat_bindings_v -/
theorem flatlang_pat_bindings_v_thm :
    Arrow FLATLANG_PAT_TYPE (LIST_TYPE STRING_TYPE) flatLang.pat_bindings flatlang_pat_bindings_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> BOOL --> FLATLANG_EXP_TYPE) Bool flatlang_bool_v -/
theorem flatlang_bool_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow BOOL FLATLANG_EXP_TYPE) flatLang.Bool flatlang_bool_v := by replayed

/- HOL4: NUM bool_id flatlang_bool_id_v -/
theorem flatlang_bool_id_v_thm : NUM bool_id flatlang_bool_id_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE) -->
   LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE)) remove_ticks_pes flat_ticks_remove_ticks_pes_v -/
theorem flat_ticks_remove_ticks_pes_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE))
      (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE)) remove_ticks_pes flat_ticks_remove_ticks_pes_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE FLATLANG_EXP_TYPE)) -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE FLATLANG_EXP_TYPE))) remove_ticks_funs
    flat_ticks_remove_ticks_funs_v -/
theorem flat_ticks_remove_ticks_funs_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE FLATLANG_EXP_TYPE)))
      (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE FLATLANG_EXP_TYPE))) remove_ticks_funs
      flat_ticks_remove_ticks_funs_v := by replayed

/- HOL4: (LIST_TYPE FLATLANG_EXP_TYPE --> LIST_TYPE FLATLANG_EXP_TYPE) remove_ticks_exps flat_ticks_remove_ticks_exps_v -/
theorem flat_ticks_remove_ticks_exps_v_thm :
    Arrow (LIST_TYPE FLATLANG_EXP_TYPE) (LIST_TYPE FLATLANG_EXP_TYPE) remove_ticks_exps flat_ticks_remove_ticks_exps_v := by replayed

/- HOL4: (FLATLANG_EXP_TYPE --> FLATLANG_EXP_TYPE) remove_ticks_exp flat_ticks_remove_ticks_exp_v -/
theorem flat_ticks_remove_ticks_exp_v_thm :
    Arrow FLATLANG_EXP_TYPE FLATLANG_EXP_TYPE remove_ticks_exp flat_ticks_remove_ticks_exp_v := by replayed

/- HOL4: (LIST_TYPE FLATLANG_EXP_TYPE --> LIST_TYPE FLATLANG_EXP_TYPE) remove_ticks_decs flat_ticks_remove_ticks_decs_v -/
theorem flat_ticks_remove_ticks_decs_v_thm :
    Arrow (LIST_TYPE FLATLANG_EXP_TYPE) (LIST_TYPE FLATLANG_EXP_TYPE) remove_ticks_decs flat_ticks_remove_ticks_decs_v := by replayed

/- HOL4: (NUM --> STRING_TYPE --> NUM) sum_string_ords flat_pattern_sum_string_ords_v -/
theorem flat_pattern_sum_string_ords_v_thm :
    Arrow NUM (Arrow STRING_TYPE NUM) sum_string_ords flat_pattern_sum_string_ords_v := by replayed

/- HOL4: (PATTERN_SEMANTICS_DGUARD_TYPE --> PATTERN_SEMANTICS_DGUARD_TYPE) simp_guard flat_pattern_simp_guard_v -/
theorem flat_pattern_simp_guard_v_thm :
    Arrow PATTERN_SEMANTICS_DGUARD_TYPE PATTERN_SEMANTICS_DGUARD_TYPE simp_guard flat_pattern_simp_guard_v := by replayed

/- HOL4: (FLATLANG_OP_TYPE --> BOOL) op_sets_globals flat_pattern_op_sets_globals_v -/
theorem flat_pattern_op_sets_globals_v_thm :
    Arrow FLATLANG_OP_TYPE BOOL op_sets_globals flat_pattern_op_sets_globals_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> FLATLANG_EXP_TYPE --> LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE) -->
   FLATLANG_EXP_TYPE --> FLATLANG_EXP_TYPE) naive_pattern_matches flat_pattern_naive_pattern_matches_v -/
theorem flat_pattern_naive_pattern_matches_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE
      (Arrow FLATLANG_EXP_TYPE
        (Arrow (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE)) (Arrow FLATLANG_EXP_TYPE FLATLANG_EXP_TYPE)))
      naive_pattern_matches flat_pattern_naive_pattern_matches_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE) --> FLATLANG_EXP_TYPE)
    naive_pattern_match flat_pattern_naive_pattern_match_v -/
theorem flat_pattern_naive_pattern_match_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE)) FLATLANG_EXP_TYPE)
      naive_pattern_match flat_pattern_naive_pattern_match_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> NUM) max_dec_name flat_pattern_max_dec_name_v -/
theorem flat_pattern_max_dec_name_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) NUM max_dec_name flat_pattern_max_dec_name_v := by replayed

/- HOL4: (FLATLANG_PAT_TYPE --> PATTERN_SEMANTICS_PAT_TYPE) encode_pat flat_pattern_encode_pat_v -/
theorem flat_pattern_encode_pat_v_thm :
    Arrow FLATLANG_PAT_TYPE PATTERN_SEMANTICS_PAT_TYPE encode_pat flat_pattern_encode_pat_v := by replayed

/- HOL4: (NUM --> STRING_TYPE) enc_num_to_name flat_pattern_enc_num_to_name_v -/
theorem flat_pattern_enc_num_to_name_v_thm :
    Arrow NUM STRING_TYPE enc_num_to_name flat_pattern_enc_num_to_name_v := by replayed

/- HOL4: (NUM --> LIST_TYPE CHAR --> LIST_TYPE CHAR) enc_num_to_name_aux flat_pattern_enc_num_to_name_aux_v -/
theorem flat_pattern_enc_num_to_name_aux_v_thm :
    Arrow NUM (Arrow (LIST_TYPE CHAR) (LIST_TYPE CHAR)) enc_num_to_name_aux flat_pattern_enc_num_to_name_aux_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> PATTERN_SEMANTICS_DTEST_TYPE --> FLATLANG_EXP_TYPE --> FLATLANG_EXP_TYPE) decode_test
    flat_pattern_decode_test_v -/
theorem flat_pattern_decode_test_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow PATTERN_SEMANTICS_DTEST_TYPE (Arrow FLATLANG_EXP_TYPE FLATLANG_EXP_TYPE))
      decode_test flat_pattern_decode_test_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> FLATLANG_EXP_TYPE --> PATTERN_COMMON_POSITION_TYPE --> FLATLANG_EXP_TYPE) decode_pos
    flat_pattern_decode_pos_v -/
theorem flat_pattern_decode_pos_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow FLATLANG_EXP_TYPE (Arrow PATTERN_COMMON_POSITION_TYPE FLATLANG_EXP_TYPE))
      decode_pos flat_pattern_decode_pos_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> FLATLANG_EXP_TYPE --> PATTERN_SEMANTICS_DGUARD_TYPE --> FLATLANG_EXP_TYPE) decode_guard
    flat_pattern_decode_guard_v -/
theorem flat_pattern_decode_guard_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE (Arrow FLATLANG_EXP_TYPE (Arrow PATTERN_SEMANTICS_DGUARD_TYPE FLATLANG_EXP_TYPE))
      decode_guard flat_pattern_decode_guard_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> SPTREE_SPT_TYPE FLATLANG_EXP_TYPE --> FLATLANG_EXP_TYPE --> FLATLANG_EXP_TYPE -->
   PATTERN_SEMANTICS_DTREE_TYPE --> FLATLANG_EXP_TYPE) decode_dtree flat_pattern_decode_dtree_v -/
theorem flat_pattern_decode_dtree_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE
      (Arrow (SPTREE_SPT_TYPE FLATLANG_EXP_TYPE)
        (Arrow FLATLANG_EXP_TYPE (Arrow FLATLANG_EXP_TYPE (Arrow PATTERN_SEMANTICS_DTREE_TYPE FLATLANG_EXP_TYPE))))
      decode_dtree flat_pattern_decode_dtree_v := by replayed

/- HOL4: (STRING_TYPE --> NUM) dec_name_to_num flat_pattern_dec_name_to_num_v -/
theorem flat_pattern_dec_name_to_num_v_thm :
    Arrow STRING_TYPE NUM dec_name_to_num flat_pattern_dec_name_to_num_v := by replayed

/- HOL4: (FLAT_PATTERN_CONFIG_TYPE --> BOOL --> BACKEND_COMMON_TRA_TYPE --> NUM --> FLATLANG_EXP_TYPE --> FLATLANG_EXP_TYPE -->
   LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE) --> FLATLANG_EXP_TYPE) compile_pats
    flat_pattern_compile_pats_v -/
theorem flat_pattern_compile_pats_v_thm :
    Arrow FLAT_PATTERN_CONFIG_TYPE
      (Arrow BOOL
        (Arrow BACKEND_COMMON_TRA_TYPE
          (Arrow NUM
            (Arrow FLATLANG_EXP_TYPE
              (Arrow FLATLANG_EXP_TYPE
                (Arrow (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE)) FLATLANG_EXP_TYPE))))))
      compile_pats flat_pattern_compile_pats_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> NUM --> FLATLANG_EXP_TYPE --> PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE -->
   FLATLANG_EXP_TYPE) compile_pat_rhs flat_pattern_compile_pat_rhs_v -/
theorem flat_pattern_compile_pat_rhs_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE
      (Arrow NUM (Arrow FLATLANG_EXP_TYPE (Arrow (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE) FLATLANG_EXP_TYPE)))
      compile_pat_rhs flat_pattern_compile_pat_rhs_v := by replayed

/- HOL4: (BACKEND_COMMON_TRA_TYPE --> NUM --> LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE (PAIR_TYPE NUM FLATLANG_EXP_TYPE)) -->
   FLATLANG_EXP_TYPE --> PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) FLATLANG_EXP_TYPE) compile_pat_bindings
    flat_pattern_compile_pat_bindings_v -/
theorem flat_pattern_compile_pat_bindings_v_thm :
    Arrow BACKEND_COMMON_TRA_TYPE
      (Arrow NUM
        (Arrow (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE (PAIR_TYPE NUM FLATLANG_EXP_TYPE)))
          (Arrow FLATLANG_EXP_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) FLATLANG_EXP_TYPE))))
      compile_pat_bindings flat_pattern_compile_pat_bindings_v := by replayed

/- HOL4: (FLAT_PATTERN_CONFIG_TYPE --> LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE) -->
   PAIR_TYPE NUM (PAIR_TYPE BOOL (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE)))) compile_match
    flat_pattern_compile_match_v -/
theorem flat_pattern_compile_match_v_thm :
    Arrow FLAT_PATTERN_CONFIG_TYPE
      (Arrow (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE))
        (PAIR_TYPE NUM (PAIR_TYPE BOOL (LIST_TYPE (PAIR_TYPE FLATLANG_PAT_TYPE FLATLANG_EXP_TYPE)))))
      compile_match flat_pattern_compile_match_v := by replayed

/- HOL4: (FLAT_PATTERN_CONFIG_TYPE --> LIST_TYPE FLATLANG_EXP_TYPE -->
   PAIR_TYPE NUM (PAIR_TYPE BOOL (LIST_TYPE FLATLANG_EXP_TYPE))) compile_exps flat_pattern_compile_exps_v -/
theorem flat_pattern_compile_exps_v_thm :
    Arrow FLAT_PATTERN_CONFIG_TYPE
      (Arrow (LIST_TYPE FLATLANG_EXP_TYPE) (PAIR_TYPE NUM (PAIR_TYPE BOOL (LIST_TYPE FLATLANG_EXP_TYPE))))
      flat_pattern.compile_exps flat_pattern_compile_exps_v := by replayed

/- HOL4: (FLAT_PATTERN_CONFIG_TYPE --> FLATLANG_EXP_TYPE --> PAIR_TYPE NUM (PAIR_TYPE BOOL FLATLANG_EXP_TYPE)) compile_exp
    flat_pattern_compile_exp_v -/
theorem flat_pattern_compile_exp_v_thm :
    Arrow FLAT_PATTERN_CONFIG_TYPE (Arrow FLATLANG_EXP_TYPE (PAIR_TYPE NUM (PAIR_TYPE BOOL FLATLANG_EXP_TYPE)))
      flat_pattern.compile_exp flat_pattern_compile_exp_v := by replayed

/- HOL4: (FLAT_PATTERN_CONFIG_TYPE --> FLATLANG_EXP_TYPE --> FLATLANG_EXP_TYPE) compile_dec flat_pattern_compile_dec_v -/
theorem flat_pattern_compile_dec_v_thm :
    Arrow FLAT_PATTERN_CONFIG_TYPE (Arrow FLATLANG_EXP_TYPE FLATLANG_EXP_TYPE) flat_pattern.compile_dec
      flat_pattern_compile_dec_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE --> LIST_TYPE DEC_TYPE -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))) from_source
    backend_from_source_v -/
theorem backend_from_source_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BACKEND_CONFIG_TYPE
        (Arrow (LIST_TYPE DEC_TYPE)
          (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))))
      from_source backend_from_source_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE --> LIST_TYPE DEC_TYPE -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))) compile backend_compile_v -/
theorem backend_compile_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BACKEND_CONFIG_TYPE
        (Arrow (LIST_TYPE DEC_TYPE)
          (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))))
      backend.compile backend_compile_v := by replayed

/- HOL4: BACKEND_COMMON_TRA_TYPE orphan_trace backend_common_orphan_trace_v -/
theorem backend_common_orphan_trace_v_thm :
    BACKEND_COMMON_TRA_TYPE orphan_trace backend_common_orphan_trace_v := by replayed

/- HOL4: NUM bind_tag backend_common_bind_tag_v -/
theorem backend_common_bind_tag_v_thm : NUM bind_tag backend_common_bind_tag_v := by replayed

/- HOL4: (LIST_TYPE PAT_TYPE --> LIST_TYPE STRING_TYPE) pats_bindings ast_pats_bindings_v -/
theorem ast_pats_bindings_v_thm :
    Arrow (LIST_TYPE PAT_TYPE) (LIST_TYPE STRING_TYPE) ast.pats_bindings ast_pats_bindings_v := by replayed

/- HOL4: (PAT_TYPE --> LIST_TYPE STRING_TYPE) pat_bindings ast_pat_bindings_v -/
theorem ast_pat_bindings_v_thm : Arrow PAT_TYPE (LIST_TYPE STRING_TYPE) ast.pat_bindings ast_pat_bindings_v := by replayed

/- HOL4: ((EXP_TYPE --> BOOL) --> EXP_TYPE --> BOOL) every_exp ast_every_exp_v -/
theorem ast_every_exp_v_thm : Arrow (Arrow EXP_TYPE BOOL) (Arrow EXP_TYPE BOOL) every_exp ast_every_exp_v := by replayed

end from_cakeProg
