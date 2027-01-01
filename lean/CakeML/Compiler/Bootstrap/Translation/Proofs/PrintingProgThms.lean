import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Inference.InferT
import CakeML.Compiler.Printing.AddPrintVals
import CakeML.Compiler.Printing.PrintTweaks
import CakeML.Compiler.Printing.TypeDecToPP
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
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
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.Ast
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.TypeSystem
import CakeML.Translator.MlTranslator
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.PrintingProg
import CakeML.Replay.PrintingProofs9
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace printingProg
open HOL
open AstProg (AST_T_TYPE DEC_TYPE EXP_TYPE ID_TYPE LOCS_TYPE PAT_TYPE)
open addPrintVals (FIND_tn_current add_type_name get_tn_ok inf_t_to_ast_t_mono inf_t_to_ast_t_mono_map inf_t_to_s inf_type_to_string inf_type_to_string_list nsContents nssContents print_of_val_opts strip_tapp_fun t_info_id tn_current type_con_name type_names update_type_names val_prints)
open ast (Apps ast_t dec exp locs pat)
open from_labProg (ML_MONADBASE_EXC_TYPE NAMESPACE_NAMESPACE_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open infer (inf_env infer_st)
open inferProg (INFER_INFER_ST_TYPE INFER_INF_ENV_TYPE INFER_T_INFER_T_TYPE TYPESYSTEM_T_TYPE)
open infer_t (infer_t)
open ml_monadBase (exc)
open ml_translator (Arrow BOOL LIST_TYPE NUM PAIR_TYPE PRECONDITION STRING_TYPE)
open mlstring (mlstring)
open printTweaks (add_err_message add_print_features add_print_from_opts add_print_then_read add_prints_from_opts print_failure_message read_next_dec)
open semanticPrimitives (v)
open std_prelude (OPTION_TYPE)
open typeDecToPP (add_pp_decs con_x_i_pat id_to_str mk_list_exp mk_pp_tabbrev mk_pp_type mk_pps_for_type mod_pp pp_of_ast_t pp_of_ast_ts pp_prefix pppre pps_for_dec x_i_list_f_apps)
open typeSystem (t)

/- HOL4: (LIST_TYPE EXP_TYPE --> EXP_TYPE) x_i_list_f_apps typedectopp_x_i_list_f_apps_v -/
theorem typedectopp_x_i_list_f_apps_v_thm :
    Arrow (LIST_TYPE EXP_TYPE) EXP_TYPE x_i_list_f_apps typedectopp_x_i_list_f_apps_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) --> DEC_TYPE -->
   LIST_TYPE DEC_TYPE) pps_for_dec typedectopp_pps_for_dec_v -/
theorem typedectopp_pps_for_dec_v_thm :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)))
      (Arrow DEC_TYPE (LIST_TYPE DEC_TYPE)) pps_for_dec typedectopp_pps_for_dec_v := by replayed

/- HOL4: (STRING_TYPE --> STRING_TYPE) pppre typedectopp_pppre_v -/
theorem typedectopp_pppre_v_thm : Arrow STRING_TYPE STRING_TYPE pppre typedectopp_pppre_v := by replayed

/- HOL4: (ID_TYPE a STRING_TYPE --> ID_TYPE a STRING_TYPE) pp_prefix typedectopp_pp_prefix_v -/
theorem typedectopp_pp_prefix_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (ID_TYPE a STRING_TYPE) (ID_TYPE a STRING_TYPE) pp_prefix typedectopp_pp_prefix_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) -->
   LIST_TYPE AST_T_TYPE --> LIST_TYPE EXP_TYPE) pp_of_ast_ts typedectopp_pp_of_ast_ts_v -/
theorem typedectopp_pp_of_ast_ts_v_thm :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)))
      (Arrow (LIST_TYPE AST_T_TYPE) (LIST_TYPE EXP_TYPE)) pp_of_ast_ts typedectopp_pp_of_ast_ts_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) --> AST_T_TYPE -->
   EXP_TYPE) pp_of_ast_t typedectopp_pp_of_ast_t_v -/
theorem typedectopp_pp_of_ast_t_v_thm :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)))
      (Arrow AST_T_TYPE EXP_TYPE) pp_of_ast_t typedectopp_pp_of_ast_t_v := by replayed

/- HOL4: (ID_TYPE STRING_TYPE a --> ID_TYPE STRING_TYPE a) mod_pp typedectopp_mod_pp_v -/
theorem typedectopp_mod_pp_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (ID_TYPE STRING_TYPE a) (ID_TYPE STRING_TYPE a) mod_pp typedectopp_mod_pp_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) -->
   PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE)))) -->
   PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) mk_pps_for_type typedectopp_mk_pps_for_type_v -/
theorem typedectopp_mk_pps_for_type_v_thm :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)))
      (Arrow
        (PAIR_TYPE (LIST_TYPE STRING_TYPE)
          (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE)))))
        (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)))
      mk_pps_for_type typedectopp_mk_pps_for_type_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) -->
   LIST_TYPE
     (PAIR_TYPE (LIST_TYPE STRING_TYPE)
        (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))))) --> DEC_TYPE) mk_pp_type
    typedectopp_mk_pp_type_v -/
theorem typedectopp_mk_pp_type_v_thm :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)))
      (Arrow
        (LIST_TYPE
          (PAIR_TYPE (LIST_TYPE STRING_TYPE)
            (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))))))
        DEC_TYPE)
      mk_pp_type typedectopp_mk_pp_type_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) -->
   LIST_TYPE STRING_TYPE --> STRING_TYPE --> AST_T_TYPE --> DEC_TYPE) mk_pp_tabbrev typedectopp_mk_pp_tabbrev_v -/
theorem typedectopp_mk_pp_tabbrev_v_thm :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)))
      (Arrow (LIST_TYPE STRING_TYPE) (Arrow STRING_TYPE (Arrow AST_T_TYPE DEC_TYPE))) mk_pp_tabbrev
      typedectopp_mk_pp_tabbrev_v := by replayed

/- HOL4: (LIST_TYPE EXP_TYPE --> EXP_TYPE) mk_list_exp typedectopp_mk_list_exp_v -/
theorem typedectopp_mk_list_exp_v_thm :
    Arrow (LIST_TYPE EXP_TYPE) EXP_TYPE mk_list_exp typedectopp_mk_list_exp_v := by replayed

/- HOL4: (ID_TYPE STRING_TYPE STRING_TYPE --> STRING_TYPE) id_to_str typedectopp_id_to_str_v -/
theorem typedectopp_id_to_str_v_thm :
    Arrow (ID_TYPE STRING_TYPE STRING_TYPE) STRING_TYPE id_to_str typedectopp_id_to_str_v := by replayed

/- HOL4: (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE) --> NUM --> PAT_TYPE) con_x_i_pat typedectopp_con_x_i_pat_v -/
theorem typedectopp_con_x_i_pat_v_thm :
    Arrow (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) (Arrow NUM PAT_TYPE) con_x_i_pat typedectopp_con_x_i_pat_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) -->
   LIST_TYPE DEC_TYPE --> LIST_TYPE DEC_TYPE) add_pp_decs typedectopp_add_pp_decs_v -/
theorem typedectopp_add_pp_decs_v_thm :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)))
      (Arrow (LIST_TYPE DEC_TYPE) (LIST_TYPE DEC_TYPE)) add_pp_decs typedectopp_add_pp_decs_v := by replayed

/- HOL4: LIST_TYPE DEC_TYPE read_next_dec printtweaks_read_next_dec_v -/
theorem printtweaks_read_next_dec_v_thm : LIST_TYPE DEC_TYPE read_next_dec printtweaks_read_next_dec_v := by replayed

/- HOL4: (STRING_TYPE --> DEC_TYPE) print_failure_message printtweaks_print_failure_message_v -/
theorem printtweaks_print_failure_message_v_thm :
    Arrow STRING_TYPE DEC_TYPE print_failure_message printtweaks_print_failure_message_v := by replayed

/- HOL4: [.]
⊢ (Eq (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE))) v5 -->
   Eq (PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE)) v6 -->
   PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE)) add_prints_from_opts
    printtweaks_add_prints_from_opts_v -/
theorem printtweaks_add_prints_from_opts_v_thm (v5 : List (mlstring × List dec)) (v6 : List dec × inf_env × infer_st) :
    PRECONDITION (printtweaks_add_prints_from_opts_side v5 v6) →
      Arrow (ml_translator.Eq (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE))) v5)
        (Arrow (ml_translator.Eq (PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE)) v6)
          (PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE)))
        add_prints_from_opts printtweaks_add_prints_from_opts_v := by replayed

/- HOL4: (PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM) --> LIST_TYPE DEC_TYPE -->
   ML_MONADBASE_EXC_TYPE
     (PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM)))
     (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) add_print_then_read printtweaks_add_print_then_read_v -/
theorem printtweaks_add_print_then_read_v_thm :
    Arrow (PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM))
      (Arrow (LIST_TYPE DEC_TYPE)
        (ML_MONADBASE_EXC_TYPE
          (PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM)))
          (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)))
      add_print_then_read printtweaks_add_print_then_read_v := by replayed

/- HOL4: [.]
⊢ (Eq STRING_TYPE v17 --> Eq (LIST_TYPE DEC_TYPE) v19 -->
   Eq (PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE)) v18 -->
   PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE)) add_print_from_opts
    printtweaks_add_print_from_opts_v -/
theorem printtweaks_add_print_from_opts_v_thm (v17 : mlstring) (v19 : List dec) (v18 : List dec × inf_env × infer_st) :
    PRECONDITION (printtweaks_add_print_from_opts_side v17 v19 v18) →
      Arrow (ml_translator.Eq STRING_TYPE v17)
        (Arrow (ml_translator.Eq (LIST_TYPE DEC_TYPE) v19)
          (Arrow
            (ml_translator.Eq (PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE)) v18)
            (PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE))))
        add_print_from_opts printtweaks_add_print_from_opts_v := by replayed

/- HOL4: (PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM) --> LIST_TYPE DEC_TYPE -->
   ML_MONADBASE_EXC_TYPE
     (PAIR_TYPE (LIST_TYPE DEC_TYPE)
        (PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE)))
     (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) add_print_features printtweaks_add_print_features_v -/
theorem printtweaks_add_print_features_v_thm :
    Arrow (PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM))
      (Arrow (LIST_TYPE DEC_TYPE)
        (ML_MONADBASE_EXC_TYPE
          (PAIR_TYPE (LIST_TYPE DEC_TYPE)
            (PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE)))
          (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)))
      add_print_features printtweaks_add_print_features_v := by replayed

/- HOL4: [.]
⊢ (Eq STRING_TYPE v9 --> Eq (LIST_TYPE DEC_TYPE) v11 --> Eq (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE) v10 -->
   PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE)) add_err_message
    printtweaks_add_err_message_v -/
theorem printtweaks_add_err_message_v_thm (v9 : mlstring) (v11 : List dec) (v10 : inf_env × infer_st) :
    PRECONDITION (printtweaks_add_err_message_side v9 v11 v10) →
      Arrow (ml_translator.Eq STRING_TYPE v9)
        (Arrow (ml_translator.Eq (LIST_TYPE DEC_TYPE) v11)
          (Arrow (ml_translator.Eq (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE) v10)
            (PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE INFER_INF_ENV_TYPE INFER_INFER_ST_TYPE))))
        add_err_message printtweaks_add_err_message_v := by replayed

/- HOL4: (NUM --> (a --> BOOL) --> LIST_TYPE a --> OPTION_TYPE (PAIR_TYPE NUM a)) INDEX_FIND list_index_find_1_v -/
theorem list_index_find_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (OPTION_TYPE (PAIR_TYPE NUM a)))) INDEX_FIND list_index_find_1_v := by replayed

/- HOL4: (EXP_TYPE --> LIST_TYPE EXP_TYPE --> EXP_TYPE) Apps ast_apps_v -/
theorem ast_apps_v_thm : Arrow EXP_TYPE (Arrow (LIST_TYPE EXP_TYPE) EXP_TYPE) Apps ast_apps_v := by replayed

/- HOL4: (ADDPRINTVALS_TYPE_NAMES_TYPE --> INFER_INF_ENV_TYPE --> INFER_INF_ENV_TYPE -->
   PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE))) ADDPRINTVALS_TYPE_NAMES_TYPE) val_prints
    addprintvals_val_prints_v -/
theorem addprintvals_val_prints_v_thm :
    Arrow ADDPRINTVALS_TYPE_NAMES_TYPE
      (Arrow INFER_INF_ENV_TYPE
        (Arrow INFER_INF_ENV_TYPE
          (PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE))) ADDPRINTVALS_TYPE_NAMES_TYPE)))
      val_prints addprintvals_val_prints_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE --> ADDPRINTVALS_TYPE_NAMES_TYPE --> ADDPRINTVALS_TYPE_NAMES_TYPE) update_type_names
    addprintvals_update_type_names_v -/
theorem addprintvals_update_type_names_v_thm :
    Arrow INFER_INF_ENV_TYPE (Arrow ADDPRINTVALS_TYPE_NAMES_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE) update_type_names
      addprintvals_update_type_names_v := by replayed

/- HOL4: (ADDPRINTVALS_TYPE_NAMES_TYPE --> NUM --> STRING_TYPE) type_con_name addprintvals_type_con_name_v -/
theorem addprintvals_type_con_name_v_thm :
    Arrow ADDPRINTVALS_TYPE_NAMES_TYPE (Arrow NUM STRING_TYPE) type_con_name addprintvals_type_con_name_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE --> NUM --> ID_TYPE STRING_TYPE STRING_TYPE --> BOOL) tn_current addprintvals_tn_current_v -/
theorem addprintvals_tn_current_v_thm :
    Arrow INFER_INF_ENV_TYPE (Arrow NUM (Arrow (ID_TYPE STRING_TYPE STRING_TYPE) BOOL)) tn_current
      addprintvals_tn_current_v := by replayed

/- HOL4: (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE --> OPTION_TYPE NUM) t_info_id addprintvals_t_info_id_v -/
theorem addprintvals_t_info_id_v_thm :
    Arrow (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) (OPTION_TYPE NUM) t_info_id addprintvals_t_info_id_v := by replayed

/- HOL4: (INFER_T_INFER_T_TYPE --> PAIR_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) INFER_T_INFER_T_TYPE) strip_tapp_fun
    addprintvals_strip_tapp_fun_v -/
theorem addprintvals_strip_tapp_fun_v_thm :
    Arrow INFER_T_INFER_T_TYPE (PAIR_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) INFER_T_INFER_T_TYPE) strip_tapp_fun
      addprintvals_strip_tapp_fun_v := by replayed

/- HOL4: (ADDPRINTVALS_TYPE_NAMES_TYPE -->
   NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))) type_names_pp_fixes
    addprintvals_recordtypetype_namesseldefpp_fixes_v -/
theorem addprintvals_recordtypetype_namesseldefpp_fixes_v_thm :
    Arrow ADDPRINTVALS_TYPE_NAMES_TYPE
      (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)))
      type_names.pp_fixes addprintvals_recordtypetype_namesseldefpp_fixes_v := by replayed

/- HOL4: ((NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) -->
    NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))) -->
   ADDPRINTVALS_TYPE_NAMES_TYPE --> ADDPRINTVALS_TYPE_NAMES_TYPE) pp_fixes_fupd
    addprintvals_recordtypetype_namesseldefpp_fixes_fupd_v -/
theorem addprintvals_recordtypetype_namesseldefpp_fixes_fupd_v_thm :
    Arrow
      (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)))
        (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))))
      (Arrow ADDPRINTVALS_TYPE_NAMES_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE)
      (fun x x_1 => { x_1 with pp_fixes := x (type_names.pp_fixes x_1) })
      addprintvals_recordtypetype_namesseldefpp_fixes_fupd_v := by replayed

/- HOL4: (ADDPRINTVALS_TYPE_NAMES_TYPE --> SPTREE_SPT_TYPE (LIST_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))) type_names_id_map
    addprintvals_recordtypetype_namesseldefid_map_v -/
theorem addprintvals_recordtypetype_namesseldefid_map_v_thm :
    Arrow ADDPRINTVALS_TYPE_NAMES_TYPE (SPTREE_SPT_TYPE (LIST_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))) type_names.id_map
      addprintvals_recordtypetype_namesseldefid_map_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE (LIST_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) -->
    SPTREE_SPT_TYPE (LIST_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))) --> ADDPRINTVALS_TYPE_NAMES_TYPE -->
   ADDPRINTVALS_TYPE_NAMES_TYPE) id_map_fupd addprintvals_recordtypetype_namesseldefid_map_fupd_v -/
theorem addprintvals_recordtypetype_namesseldefid_map_fupd_v_thm :
    Arrow
      (Arrow (SPTREE_SPT_TYPE (LIST_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)))
        (SPTREE_SPT_TYPE (LIST_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))))
      (Arrow ADDPRINTVALS_TYPE_NAMES_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE)
      (fun x x_1 => { x_1 with id_map := x (type_names.id_map x_1) }) addprintvals_recordtypetype_namesseldefid_map_fupd_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE --> ADDPRINTVALS_TYPE_NAMES_TYPE -->
   PAIR_TYPE (ID_TYPE STRING_TYPE STRING_TYPE) INFER_T_INFER_T_TYPE --> PAIR_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE))
    print_of_val_opts addprintvals_print_of_val_opts_v -/
theorem addprintvals_print_of_val_opts_v_thm :
    Arrow INFER_INF_ENV_TYPE
      (Arrow ADDPRINTVALS_TYPE_NAMES_TYPE
        (Arrow (PAIR_TYPE (ID_TYPE STRING_TYPE STRING_TYPE) INFER_T_INFER_T_TYPE)
          (PAIR_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE))))
      print_of_val_opts addprintvals_print_of_val_opts_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE a (NAMESPACE_NAMESPACE_TYPE a b c)) --> LIST_TYPE (PAIR_TYPE (ID_TYPE a b) c)) nssContents
    addprintvals_nsscontents_v -/
theorem addprintvals_nsscontents_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE a (NAMESPACE_NAMESPACE_TYPE a b c))) (LIST_TYPE (PAIR_TYPE (ID_TYPE a b) c)) nssContents
      addprintvals_nsscontents_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE a b c --> LIST_TYPE (PAIR_TYPE (ID_TYPE a b) c)) nsContents addprintvals_nscontents_v -/
theorem addprintvals_nscontents_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (NAMESPACE_NAMESPACE_TYPE a b c) (LIST_TYPE (PAIR_TYPE (ID_TYPE a b) c)) nsContents addprintvals_nscontents_v := by replayed

/- HOL4: (ADDPRINTVALS_TYPE_NAMES_TYPE --> INFER_T_INFER_T_TYPE --> PAIR_TYPE STRING_TYPE NUM) inf_type_to_string
    addprintvals_inf_type_to_string_v -/
theorem addprintvals_inf_type_to_string_v_thm :
    Arrow ADDPRINTVALS_TYPE_NAMES_TYPE (Arrow INFER_T_INFER_T_TYPE (PAIR_TYPE STRING_TYPE NUM)) inf_type_to_string
      addprintvals_inf_type_to_string_v := by replayed

/- HOL4: (ADDPRINTVALS_TYPE_NAMES_TYPE --> LIST_TYPE INFER_T_INFER_T_TYPE --> LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
    inf_type_to_string_list addprintvals_inf_type_to_string_list_v -/
theorem addprintvals_inf_type_to_string_list_v_thm :
    Arrow ADDPRINTVALS_TYPE_NAMES_TYPE (Arrow (LIST_TYPE INFER_T_INFER_T_TYPE) (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)))
      inf_type_to_string_list addprintvals_inf_type_to_string_list_v := by replayed

/- HOL4: (ADDPRINTVALS_TYPE_NAMES_TYPE --> INFER_T_INFER_T_TYPE --> STRING_TYPE) inf_t_to_s addprintvals_inf_t_to_s_v -/
theorem addprintvals_inf_t_to_s_v_thm :
    Arrow ADDPRINTVALS_TYPE_NAMES_TYPE (Arrow INFER_T_INFER_T_TYPE STRING_TYPE) inf_t_to_s addprintvals_inf_t_to_s_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE --> ADDPRINTVALS_TYPE_NAMES_TYPE --> INFER_T_INFER_T_TYPE --> OPTION_TYPE AST_T_TYPE)
    inf_t_to_ast_t_mono addprintvals_inf_t_to_ast_t_mono_v -/
theorem addprintvals_inf_t_to_ast_t_mono_v_thm :
    Arrow INFER_INF_ENV_TYPE (Arrow ADDPRINTVALS_TYPE_NAMES_TYPE (Arrow INFER_T_INFER_T_TYPE (OPTION_TYPE AST_T_TYPE)))
      inf_t_to_ast_t_mono addprintvals_inf_t_to_ast_t_mono_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE --> ADDPRINTVALS_TYPE_NAMES_TYPE --> LIST_TYPE INFER_T_INFER_T_TYPE -->
   OPTION_TYPE (LIST_TYPE AST_T_TYPE)) inf_t_to_ast_t_mono_map addprintvals_inf_t_to_ast_t_mono_map_v -/
theorem addprintvals_inf_t_to_ast_t_mono_map_v_thm :
    Arrow INFER_INF_ENV_TYPE
      (Arrow ADDPRINTVALS_TYPE_NAMES_TYPE (Arrow (LIST_TYPE INFER_T_INFER_T_TYPE) (OPTION_TYPE (LIST_TYPE AST_T_TYPE))))
      inf_t_to_ast_t_mono_map addprintvals_inf_t_to_ast_t_mono_map_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE --> ADDPRINTVALS_TYPE_NAMES_TYPE --> NUM --> OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))
    get_tn_ok addprintvals_get_tn_ok_v -/
theorem addprintvals_get_tn_ok_v_thm :
    Arrow INFER_INF_ENV_TYPE
      (Arrow ADDPRINTVALS_TYPE_NAMES_TYPE (Arrow NUM (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)))) get_tn_ok
      addprintvals_get_tn_ok_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE --> NUM --> LIST_TYPE (ID_TYPE STRING_TYPE STRING_TYPE) -->
   OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) FIND_tn_current addprintvals_find_tn_current_v -/
theorem addprintvals_find_tn_current_v_thm :
    Arrow INFER_INF_ENV_TYPE
      (Arrow NUM (Arrow (LIST_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))))
      FIND_tn_current addprintvals_find_tn_current_v := by replayed

/- HOL4: (a --> NUM --> SPTREE_SPT_TYPE (LIST_TYPE a) --> SPTREE_SPT_TYPE (LIST_TYPE a)) add_type_name
    addprintvals_add_type_name_v -/
theorem addprintvals_add_type_name_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a (Arrow NUM (Arrow (SPTREE_SPT_TYPE (LIST_TYPE a)) (SPTREE_SPT_TYPE (LIST_TYPE a)))) add_type_name
      addprintvals_add_type_name_v := by replayed

end printingProg
