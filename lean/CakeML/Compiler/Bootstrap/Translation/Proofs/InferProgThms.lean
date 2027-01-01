import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.MapProg
import CakeML.Basis.MapProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Inference.InferT
import CakeML.Compiler.Inference.Unify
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
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.TypeSystem
import CakeML.Translator.MlTranslator
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg6
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg7
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg8
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg9
import CakeML.Replay.InferProofs19
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace inferProg
open HOL
open AstProg (ARITH_TYPE AST_T_TYPE DEC_TYPE EXP_TYPE ID_TYPE LOCS_TYPE OP_TYPE PAT_TYPE PRIM_TYPE_TYPE SHAPE_ASSERT_TYPE TEST_TYPE)
open MapProg (FMAP_TYPE)
open ast (arith ast_t dec exp locs op pat prim_type shape_assert test)
open from_labProg (ML_MONADBASE_EXC_TYPE NAMESPACE_NAMESPACE_TYPE)
open infer (add_constraint add_constraints alist_nub apply_subst apply_subst_list check_ctor_types check_ctors check_dups check_type_definition constrain_op extend_dec_ienv fresh_uvar generalise generalise_list get_next_uvar ienv_con_arity inf_env inf_env_to_types_string infer_d infer_deBruijn_subst infer_deBruijn_subst_list infer_ds infer_e infer_es infer_funs infer_open infer_p infer_pes infer_ps infer_shape infer_shapes infer_st infer_type_subst infer_type_subst_list infertype_prog init_infer_state init_state inner_ns_nubs lift_ienv loc_err_info lookup_st_ex mod_path_to_string n_fresh_id n_fresh_uvar ns_nub ns_to_alist op_n_args_msg op_simple_constraints op_to_string open_ienv start_type_id t_num_of type_name_check_subst type_name_check_subst_list)
open infer_t (add_parens commas get_tyname id_to_string inf_type_to_string inf_type_to_string_rec inf_type_to_string_rec_list infer_t ty_var_name type_ident_to_string)
open ml_monadBase (exc)
open ml_translator (Arrow BOOL EqualityType LIST_TYPE NUM PAIR_TYPE PRECONDITION STRING_TYPE UNIT_TYPE)
open mlstring (fast_compare mlstring)
open semanticPrimitives (check_dup_ctors v)
open std_prelude (OPTION_TYPE)
open typeSystem (Tarray_num Tbool_num Tchar_num Tdouble_num Texn_num Tfn Tfn_num Tint_num Tlist_num Tref_num Tstring_num Ttup Ttup_num Tvector_num Tword64_num Tword8_num Tword8array_num build_ctor_tenv check_ctor_tenv check_freevars check_freevars_ast check_type_names is_value supported_arith supported_conversion supported_test t type_name_subst type_subst)
open unify (t_ext_s_check t_oc t_unify t_vwalk t_walk t_walkstar t_wfs ts_unify)

/- HOL4: (FMAP_TYPE fast_compare STRING_TYPE TYPESYSTEM_T_TYPE --> TYPESYSTEM_T_TYPE --> TYPESYSTEM_T_TYPE) type_subst
    type_subst_1_v -/
theorem type_subst_1_v_thm :
    Arrow (FMAP_TYPE fast_compare STRING_TYPE TYPESYSTEM_T_TYPE) (Arrow TYPESYSTEM_T_TYPE TYPESYSTEM_T_TYPE) type_subst
      type_subst_1_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) -->
   AST_T_TYPE --> TYPESYSTEM_T_TYPE) type_name_subst type_name_subst_v -/
theorem type_name_subst_v_thm :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
      (Arrow AST_T_TYPE TYPESYSTEM_T_TYPE) type_name_subst type_name_subst_v := by replayed

/- HOL4: (INFER_LOC_ERR_INFO_TYPE --> (STRING_TYPE --> STRING_TYPE) -->
   NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) -->
   LIST_TYPE STRING_TYPE --> AST_T_TYPE --> a -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE TYPESYSTEM_T_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) a)
    type_name_check_subst type_name_check_subst_v -/
theorem type_name_check_subst_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow INFER_LOC_ERR_INFO_TYPE
      (Arrow (Arrow STRING_TYPE STRING_TYPE)
        (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
          (Arrow (LIST_TYPE STRING_TYPE)
            (Arrow AST_T_TYPE
              (Arrow a
                (PAIR_TYPE (ML_MONADBASE_EXC_TYPE TYPESYSTEM_T_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
                  a))))))
      type_name_check_subst type_name_check_subst_v := by replayed

/- HOL4: (INFER_LOC_ERR_INFO_TYPE --> (STRING_TYPE --> STRING_TYPE) -->
   NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) -->
   LIST_TYPE STRING_TYPE --> LIST_TYPE AST_T_TYPE --> a -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) a)
    type_name_check_subst_list type_name_check_subst_list_v -/
theorem type_name_check_subst_list_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow INFER_LOC_ERR_INFO_TYPE
      (Arrow (Arrow STRING_TYPE STRING_TYPE)
        (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
          (Arrow (LIST_TYPE STRING_TYPE)
            (Arrow (LIST_TYPE AST_T_TYPE)
              (Arrow a
                (PAIR_TYPE
                  (ML_MONADBASE_EXC_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
                  a))))))
      type_name_check_subst_list type_name_check_subst_list_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE a TYPESYSTEM_T_TYPE) --> NUM --> STRING_TYPE)
    type_ident_to_string type_ident_to_string_v -/
theorem type_ident_to_string_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE a TYPESYSTEM_T_TYPE)) (Arrow NUM STRING_TYPE)
      type_ident_to_string type_ident_to_string_v := by replayed

/- HOL4: (NUM --> STRING_TYPE) ty_var_name ty_var_name_v -/
theorem ty_var_name_v_thm : Arrow NUM STRING_TYPE ty_var_name ty_var_name_v := by replayed

/- HOL4: NUM Tword8array_num tword8array_num_v -/
theorem tword8array_num_v_thm : NUM Tword8array_num tword8array_num_v := by replayed

/- HOL4: NUM Tword8_num tword8_num_v -/
theorem tword8_num_v_thm : NUM Tword8_num tword8_num_v := by replayed

/- HOL4: NUM Tword64_num tword64_num_v -/
theorem tword64_num_v_thm : NUM Tword64_num tword64_num_v := by replayed

/- HOL4: NUM Tvector_num tvector_num_v -/
theorem tvector_num_v_thm : NUM Tvector_num tvector_num_v := by replayed

/- HOL4: (LIST_TYPE TYPESYSTEM_T_TYPE --> TYPESYSTEM_T_TYPE) Ttup ttup_v -/
theorem ttup_v_thm : Arrow (LIST_TYPE TYPESYSTEM_T_TYPE) TYPESYSTEM_T_TYPE Ttup ttup_v := by replayed

/- HOL4: NUM Ttup_num ttup_num_v -/
theorem ttup_num_v_thm : NUM Ttup_num ttup_num_v := by replayed

/- HOL4: NUM Tstring_num tstring_num_v -/
theorem tstring_num_v_thm : NUM Tstring_num tstring_num_v := by replayed

/- HOL4: PRECONDITION (t_wfs s) ⇒
  (Eq (FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE) s --> Eq (LIST_TYPE INFER_T_INFER_T_TYPE) ts1 -->
   Eq (LIST_TYPE INFER_T_INFER_T_TYPE) ts2 --> OPTION_TYPE (FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE)) ts_unify
    ts_unify_v -/
theorem ts_unify_v_thm (s : fmap Nat infer_t) (ts1 : List infer_t) (ts2 : List infer_t) :
    PRECONDITION (t_wfs s) →
      Arrow (ml_translator.Eq (FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE) s)
        (Arrow (ml_translator.Eq (LIST_TYPE INFER_T_INFER_T_TYPE) ts1)
          (Arrow (ml_translator.Eq (LIST_TYPE INFER_T_INFER_T_TYPE) ts2)
            (OPTION_TYPE (FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE))))
        ts_unify ts_unify_v := by replayed

/- HOL4: NUM Tref_num tref_num_v -/
theorem tref_num_v_thm : NUM Tref_num tref_num_v := by replayed

/- HOL4: NUM Tlist_num tlist_num_v -/
theorem tlist_num_v_thm : NUM Tlist_num tlist_num_v := by replayed

/- HOL4: NUM Tint_num tint_num_v -/
theorem tint_num_v_thm : NUM Tint_num tint_num_v := by replayed

/- HOL4: (TYPESYSTEM_T_TYPE --> TYPESYSTEM_T_TYPE --> TYPESYSTEM_T_TYPE) Tfn tfn_v -/
theorem tfn_v_thm : Arrow TYPESYSTEM_T_TYPE (Arrow TYPESYSTEM_T_TYPE TYPESYSTEM_T_TYPE) Tfn tfn_v := by replayed

/- HOL4: NUM Tfn_num tfn_num_v -/
theorem tfn_num_v_thm : NUM Tfn_num tfn_num_v := by replayed

/- HOL4: NUM Texn_num texn_num_v -/
theorem texn_num_v_thm : NUM Texn_num texn_num_v := by replayed

/- HOL4: NUM Tdouble_num tdouble_num_v -/
theorem tdouble_num_v_thm : NUM Tdouble_num tdouble_num_v := by replayed

/- HOL4: NUM Tchar_num tchar_num_v -/
theorem tchar_num_v_thm : NUM Tchar_num tchar_num_v := by replayed

/- HOL4: NUM Tbool_num tbool_num_v -/
theorem tbool_num_v_thm : NUM Tbool_num tbool_num_v := by replayed

/- HOL4: NUM Tarray_num tarray_num_v -/
theorem tarray_num_v_thm : NUM Tarray_num tarray_num_v := by replayed

/- HOL4: PRECONDITION (t_wfs s) ⇒
  (Eq (FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE) s --> Eq INFER_T_INFER_T_TYPE t --> INFER_T_INFER_T_TYPE) t_walkstar
    t_walkstar_v -/
theorem t_walkstar_v_thm (s : fmap Nat infer_t) (t : infer_t) :
    PRECONDITION (t_wfs s) →
      Arrow (ml_translator.Eq (FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE) s)
        (Arrow (ml_translator.Eq INFER_T_INFER_T_TYPE t) INFER_T_INFER_T_TYPE) t_walkstar t_walkstar_v := by replayed

/- HOL4: [.]
⊢ (Eq (FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE) v6 --> Eq INFER_T_INFER_T_TYPE v5 --> INFER_T_INFER_T_TYPE) t_walk
    t_walk_v -/
theorem t_walk_v_thm (v6 : fmap Nat infer_t) (v5 : infer_t) :
    PRECONDITION (t_walk_side v6 v5) →
      Arrow (ml_translator.Eq (FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE) v6)
        (Arrow (ml_translator.Eq INFER_T_INFER_T_TYPE v5) INFER_T_INFER_T_TYPE) t_walk t_walk_v := by replayed

/- HOL4: PRECONDITION (t_wfs s) ⇒
  (Eq (FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE) s --> Eq NUM v --> INFER_T_INFER_T_TYPE) t_vwalk t_vwalk_v -/
theorem t_vwalk_v_thm (s : fmap Nat infer_t) (v : Nat) :
    PRECONDITION (t_wfs s) →
      Arrow (ml_translator.Eq (FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE) s)
        (Arrow (ml_translator.Eq NUM v) INFER_T_INFER_T_TYPE) t_vwalk t_vwalk_v := by replayed

/- HOL4: PRECONDITION (t_wfs s) ⇒
  (Eq (FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE) s --> Eq INFER_T_INFER_T_TYPE t1 --> Eq INFER_T_INFER_T_TYPE t2 -->
   OPTION_TYPE (FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE)) t_unify t_unify_v -/
theorem t_unify_v_thm (s : fmap Nat infer_t) (t1 : infer_t) (t2 : infer_t) :
    PRECONDITION (t_wfs s) →
      Arrow (ml_translator.Eq (FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE) s)
        (Arrow (ml_translator.Eq INFER_T_INFER_T_TYPE t1)
          (Arrow (ml_translator.Eq INFER_T_INFER_T_TYPE t2)
            (OPTION_TYPE (FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE))))
        t_unify t_unify_v := by replayed

/- HOL4: PRECONDITION (t_wfs s) ⇒
  (Eq (FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE) s --> Eq INFER_T_INFER_T_TYPE t --> Eq NUM v --> BOOL) t_oc t_oc_v -/
theorem t_oc_v_thm (s : fmap Nat infer_t) (t : infer_t) (v : Nat) :
    PRECONDITION (t_wfs s) →
      Arrow (ml_translator.Eq (FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE) s)
        (Arrow (ml_translator.Eq INFER_T_INFER_T_TYPE t) (Arrow (ml_translator.Eq NUM v) BOOL)) t_oc t_oc_v := by replayed

/- HOL4: (PRIM_TYPE_TYPE --> NUM) t_num_of t_num_of_v -/
theorem t_num_of_v_thm : Arrow PRIM_TYPE_TYPE NUM t_num_of t_num_of_v := by replayed

/- HOL4: [.]
⊢ (Eq (FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE) v1 --> Eq NUM v3 --> Eq INFER_T_INFER_T_TYPE v2 -->
   OPTION_TYPE (FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE)) t_ext_s_check t_ext_s_check_v -/
theorem t_ext_s_check_v_thm (v1 : fmap Nat infer_t) (v3 : Nat) (v2 : infer_t) :
    PRECONDITION (t_ext_s_check_side v1 v3 v2) →
      Arrow (ml_translator.Eq (FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE) v1)
        (Arrow (ml_translator.Eq NUM v3)
          (Arrow (ml_translator.Eq INFER_T_INFER_T_TYPE v2)
            (OPTION_TYPE (FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE))))
        t_ext_s_check t_ext_s_check_v := by replayed

/- HOL4: (TEST_TYPE --> PRIM_TYPE_TYPE --> BOOL) supported_test supported_test_v -/
theorem supported_test_v_thm : Arrow TEST_TYPE (Arrow PRIM_TYPE_TYPE BOOL) supported_test supported_test_v := by replayed

/- HOL4: (PRIM_TYPE_TYPE --> PRIM_TYPE_TYPE --> BOOL) supported_conversion supported_conversion_v -/
theorem supported_conversion_v_thm :
    Arrow PRIM_TYPE_TYPE (Arrow PRIM_TYPE_TYPE BOOL) supported_conversion supported_conversion_v := by replayed

/- HOL4: (ARITH_TYPE --> PRIM_TYPE_TYPE --> OPTION_TYPE NUM) supported_arith supported_arith_v -/
theorem supported_arith_v_thm :
    Arrow ARITH_TYPE (Arrow PRIM_TYPE_TYPE (OPTION_TYPE NUM)) supported_arith supported_arith_v := by replayed

/- HOL4: NUM start_type_id start_type_id_v -/
theorem start_type_id_v_thm : NUM start_type_id start_type_id_v := by replayed

/- HOL4: (INFER_LOC_ERR_INFO_TYPE --> OPTION_TYPE LOCS_TYPE) loc_err_info_loc recordtypeloc_err_infoseldefloc_v -/
theorem recordtypeloc_err_infoseldefloc_v_thm :
    Arrow INFER_LOC_ERR_INFO_TYPE (OPTION_TYPE LOCS_TYPE) loc_err_info.loc recordtypeloc_err_infoseldefloc_v := by replayed

/- HOL4: ((OPTION_TYPE LOCS_TYPE --> OPTION_TYPE LOCS_TYPE) --> INFER_LOC_ERR_INFO_TYPE --> INFER_LOC_ERR_INFO_TYPE) loc_fupd
    recordtypeloc_err_infoseldefloc_fupd_v -/
theorem recordtypeloc_err_infoseldefloc_fupd_v_thm :
    Arrow (Arrow (OPTION_TYPE LOCS_TYPE) (OPTION_TYPE LOCS_TYPE)) (Arrow INFER_LOC_ERR_INFO_TYPE INFER_LOC_ERR_INFO_TYPE)
      (fun x x_1 => { x_1 with loc := x (loc_err_info.loc x_1) }) recordtypeloc_err_infoseldefloc_fupd_v := by replayed

/- HOL4: (INFER_LOC_ERR_INFO_TYPE -->
   NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
    loc_err_info_err recordtypeloc_err_infoseldeferr_v -/
theorem recordtypeloc_err_infoseldeferr_v_thm :
    Arrow INFER_LOC_ERR_INFO_TYPE
      (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
      loc_err_info.err recordtypeloc_err_infoseldeferr_v := by replayed

/- HOL4: ((NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) -->
    NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE)) -->
   INFER_LOC_ERR_INFO_TYPE --> INFER_LOC_ERR_INFO_TYPE) err_fupd recordtypeloc_err_infoseldeferr_fupd_v -/
theorem recordtypeloc_err_infoseldeferr_fupd_v_thm :
    Arrow
      (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
        (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE)))
      (Arrow INFER_LOC_ERR_INFO_TYPE INFER_LOC_ERR_INFO_TYPE) (fun x x_1 => { x_1 with err := x (loc_err_info.err x_1) })
      recordtypeloc_err_infoseldeferr_fupd_v := by replayed

/- HOL4: (INFER_INFER_ST_TYPE --> FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE) infer_st_subst recordtypeinfer_stseldefsubst_v -/
theorem recordtypeinfer_stseldefsubst_v_thm :
    Arrow INFER_INFER_ST_TYPE (FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE) infer_st.subst
      recordtypeinfer_stseldefsubst_v := by replayed

/- HOL4: ((FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE --> FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE) -->
   INFER_INFER_ST_TYPE --> INFER_INFER_ST_TYPE) subst_fupd recordtypeinfer_stseldefsubst_fupd_v -/
theorem recordtypeinfer_stseldefsubst_fupd_v_thm :
    Arrow (Arrow (FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE) (FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE))
      (Arrow INFER_INFER_ST_TYPE INFER_INFER_ST_TYPE) (fun x x_1 => { x_1 with subst := x (infer_st.subst x_1) })
      recordtypeinfer_stseldefsubst_fupd_v := by replayed

/- HOL4: (INFER_INFER_ST_TYPE --> NUM) infer_st_next_uvar recordtypeinfer_stseldefnext_uvar_v -/
theorem recordtypeinfer_stseldefnext_uvar_v_thm :
    Arrow INFER_INFER_ST_TYPE NUM infer_st.next_uvar recordtypeinfer_stseldefnext_uvar_v := by replayed

/- HOL4: ((NUM --> NUM) --> INFER_INFER_ST_TYPE --> INFER_INFER_ST_TYPE) next_uvar_fupd
    recordtypeinfer_stseldefnext_uvar_fupd_v -/
theorem recordtypeinfer_stseldefnext_uvar_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow INFER_INFER_ST_TYPE INFER_INFER_ST_TYPE)
      (fun x x_1 => { x_1 with next_uvar := x (infer_st.next_uvar x_1) }) recordtypeinfer_stseldefnext_uvar_fupd_v := by replayed

/- HOL4: (INFER_INFER_ST_TYPE --> NUM) infer_st_next_id recordtypeinfer_stseldefnext_id_v -/
theorem recordtypeinfer_stseldefnext_id_v_thm :
    Arrow INFER_INFER_ST_TYPE NUM infer_st.next_id recordtypeinfer_stseldefnext_id_v := by replayed

/- HOL4: ((NUM --> NUM) --> INFER_INFER_ST_TYPE --> INFER_INFER_ST_TYPE) next_id_fupd recordtypeinfer_stseldefnext_id_fupd_v -/
theorem recordtypeinfer_stseldefnext_id_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow INFER_INFER_ST_TYPE INFER_INFER_ST_TYPE)
      (fun x x_1 => { x_1 with next_id := x (infer_st.next_id x_1) }) recordtypeinfer_stseldefnext_id_fupd_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE --> NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE NUM INFER_T_INFER_T_TYPE))
    inf_env_inf_v recordtypeinf_envseldefinf_v_v -/
theorem recordtypeinf_envseldefinf_v_v_thm :
    Arrow INFER_INF_ENV_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE NUM INFER_T_INFER_T_TYPE))
      inf_env.inf_v recordtypeinf_envseldefinf_v_v := by replayed

/- HOL4: ((NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE NUM INFER_T_INFER_T_TYPE) -->
    NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE NUM INFER_T_INFER_T_TYPE)) --> INFER_INF_ENV_TYPE -->
   INFER_INF_ENV_TYPE) inf_v_fupd recordtypeinf_envseldefinf_v_fupd_v -/
theorem recordtypeinf_envseldefinf_v_fupd_v_thm :
    Arrow
      (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE NUM INFER_T_INFER_T_TYPE))
        (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE NUM INFER_T_INFER_T_TYPE)))
      (Arrow INFER_INF_ENV_TYPE INFER_INF_ENV_TYPE) (fun x x_1 => { x_1 with inf_v := x (inf_env.inf_v x_1) })
      recordtypeinf_envseldefinf_v_fupd_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE -->
   NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE)) inf_env_inf_t
    recordtypeinf_envseldefinf_t_v -/
theorem recordtypeinf_envseldefinf_t_v_thm :
    Arrow INFER_INF_ENV_TYPE
      (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
      inf_env.inf_t recordtypeinf_envseldefinf_t_v := by replayed

/- HOL4: ((NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) -->
    NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE)) -->
   INFER_INF_ENV_TYPE --> INFER_INF_ENV_TYPE) inf_t_fupd recordtypeinf_envseldefinf_t_fupd_v -/
theorem recordtypeinf_envseldefinf_t_fupd_v_thm :
    Arrow
      (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
        (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE)))
      (Arrow INFER_INF_ENV_TYPE INFER_INF_ENV_TYPE) (fun x x_1 => { x_1 with inf_t := x (inf_env.inf_t x_1) })
      recordtypeinf_envseldefinf_t_fupd_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE -->
   NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
     (PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) NUM))) inf_env_inf_c
    recordtypeinf_envseldefinf_c_v -/
theorem recordtypeinf_envseldefinf_c_v_thm :
    Arrow INFER_INF_ENV_TYPE
      (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
        (PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) NUM)))
      inf_env.inf_c recordtypeinf_envseldefinf_c_v := by replayed

/- HOL4: ((NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
      (PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) NUM)) -->
    NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
      (PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) NUM))) --> INFER_INF_ENV_TYPE -->
   INFER_INF_ENV_TYPE) inf_c_fupd recordtypeinf_envseldefinf_c_fupd_v -/
theorem recordtypeinf_envseldefinf_c_fupd_v_thm :
    Arrow
      (Arrow
        (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
          (PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) NUM)))
        (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
          (PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) NUM))))
      (Arrow INFER_INF_ENV_TYPE INFER_INF_ENV_TYPE) (fun x x_1 => { x_1 with inf_c := x (inf_env.inf_c x_1) })
      recordtypeinf_envseldefinf_c_fupd_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> INFER_INF_ENV_TYPE --> OPTION_TYPE INFER_INF_ENV_TYPE) open_ienv open_ienv_v -/
theorem open_ienv_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow INFER_INF_ENV_TYPE (OPTION_TYPE INFER_INF_ENV_TYPE)) open_ienv open_ienv_v := by replayed

/- HOL4: (OP_TYPE --> PAIR_TYPE STRING_TYPE NUM) op_to_string op_to_string_v -/
theorem op_to_string_v_thm : Arrow OP_TYPE (PAIR_TYPE STRING_TYPE NUM) op_to_string op_to_string_v := by replayed

/- HOL4: (OP_TYPE --> PAIR_TYPE BOOL (PAIR_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) INFER_T_INFER_T_TYPE)) op_simple_constraints
    op_simple_constraints_v -/
theorem op_simple_constraints_v_thm :
    Arrow OP_TYPE (PAIR_TYPE BOOL (PAIR_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) INFER_T_INFER_T_TYPE)) op_simple_constraints
      op_simple_constraints_v := by replayed

/- HOL4: (OP_TYPE --> NUM --> STRING_TYPE) op_n_args_msg op_n_args_msg_v -/
theorem op_n_args_msg_v_thm : Arrow OP_TYPE (Arrow NUM STRING_TYPE) op_n_args_msg op_n_args_msg_v := by replayed

/- HOL4: (OPTION_TYPE b --> c --> NAMESPACE_NAMESPACE_TYPE a b c --> NAMESPACE_NAMESPACE_TYPE a b c) nsOptBind nsoptbind_v -/
theorem nsoptbind_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) :
    Arrow (OPTION_TYPE b) (Arrow c (Arrow (NAMESPACE_NAMESPACE_TYPE a b c) (NAMESPACE_NAMESPACE_TYPE a b c)))
      «namespace».nsOptBind nsoptbind_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a --> LIST_TYPE (PAIR_TYPE STRING_TYPE a)) ns_to_alist ns_to_alist_v -/
theorem ns_to_alist_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a) (LIST_TYPE (PAIR_TYPE STRING_TYPE a)) ns_to_alist
      ns_to_alist_v := by replayed

/- HOL4: [..] ⊢ (NAMESPACE_NAMESPACE_TYPE a b c --> NAMESPACE_NAMESPACE_TYPE a b c) ns_nub ns_nub_v -/
theorem ns_nub_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    EqualityType a →
      EqualityType b → Arrow (NAMESPACE_NAMESPACE_TYPE a b c) (NAMESPACE_NAMESPACE_TYPE a b c) ns_nub ns_nub_v := by replayed

/- HOL4: (NUM --> INFER_INFER_ST_TYPE -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) a) INFER_INFER_ST_TYPE) n_fresh_uvar n_fresh_uvar_v -/
theorem n_fresh_uvar_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow INFER_INFER_ST_TYPE
        (PAIR_TYPE (ML_MONADBASE_EXC_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) a) INFER_INFER_ST_TYPE))
      n_fresh_uvar n_fresh_uvar_v := by replayed

/- HOL4: (NUM --> INFER_INFER_ST_TYPE --> PAIR_TYPE (ML_MONADBASE_EXC_TYPE (LIST_TYPE NUM) a) INFER_INFER_ST_TYPE) n_fresh_id
    n_fresh_id_v -/
theorem n_fresh_id_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow INFER_INFER_ST_TYPE (PAIR_TYPE (ML_MONADBASE_EXC_TYPE (LIST_TYPE NUM) a) INFER_INFER_ST_TYPE))
      n_fresh_id n_fresh_id_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> STRING_TYPE) mod_path_to_string mod_path_to_string_v -/
theorem mod_path_to_string_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) STRING_TYPE mod_path_to_string mod_path_to_string_v := by replayed

/- HOL4: (INFER_LOC_ERR_INFO_TYPE --> STRING_TYPE --> ID_TYPE STRING_TYPE STRING_TYPE -->
   NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a --> b -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE a (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) b) lookup_st_ex lookup_st_ex_v -/
theorem lookup_st_ex_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow INFER_LOC_ERR_INFO_TYPE
      (Arrow STRING_TYPE
        (Arrow (ID_TYPE STRING_TYPE STRING_TYPE)
          (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE a)
            (Arrow b (PAIR_TYPE (ML_MONADBASE_EXC_TYPE a (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) b)))))
      lookup_st_ex lookup_st_ex_v := by replayed

/- HOL4: (STRING_TYPE --> INFER_INF_ENV_TYPE --> INFER_INF_ENV_TYPE) lift_ienv lift_ienv_v -/
theorem lift_ienv_v_thm :
    Arrow STRING_TYPE (Arrow INFER_INF_ENV_TYPE INFER_INF_ENV_TYPE) lift_ienv lift_ienv_v := by replayed

/- HOL4: (EXP_TYPE --> BOOL) is_value is_value_v -/
theorem is_value_v_thm : Arrow EXP_TYPE BOOL is_value is_value_v := by replayed

/- HOL4: [..]
⊢ (LIST_TYPE (PAIR_TYPE a (NAMESPACE_NAMESPACE_TYPE a b c)) --> LIST_TYPE (PAIR_TYPE a (NAMESPACE_NAMESPACE_TYPE a b c)))
    inner_ns_nubs inner_ns_nubs_v -/
theorem inner_ns_nubs_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    EqualityType a →
      EqualityType b →
        Arrow (LIST_TYPE (PAIR_TYPE a (NAMESPACE_NAMESPACE_TYPE a b c)))
          (LIST_TYPE (PAIR_TYPE a (NAMESPACE_NAMESPACE_TYPE a b c))) inner_ns_nubs inner_ns_nubs_v := by replayed

/- HOL4: (INFER_INFER_ST_TYPE --> PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE a) INFER_INFER_ST_TYPE) init_state init_state_v -/
theorem init_state_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow INFER_INFER_ST_TYPE (PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE a) INFER_INFER_ST_TYPE) init_state init_state_v := by replayed

/- HOL4: (INFER_INFER_ST_TYPE --> INFER_INFER_ST_TYPE) init_infer_state init_infer_state_v -/
theorem init_infer_state_v_thm :
    Arrow INFER_INFER_ST_TYPE INFER_INFER_ST_TYPE init_infer_state init_infer_state_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE --> LIST_TYPE DEC_TYPE -->
   ML_MONADBASE_EXC_TYPE INFER_INF_ENV_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) infertype_prog
    infertype_prog_v -/
theorem infertype_prog_v_thm :
    Arrow INFER_INF_ENV_TYPE
      (Arrow (LIST_TYPE DEC_TYPE)
        (ML_MONADBASE_EXC_TYPE INFER_INF_ENV_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)))
      infertype_prog infertype_prog_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE INFER_T_INFER_T_TYPE) --> TYPESYSTEM_T_TYPE --> INFER_T_INFER_T_TYPE)
    infer_type_subst infer_type_subst_v -/
theorem infer_type_subst_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE INFER_T_INFER_T_TYPE)) (Arrow TYPESYSTEM_T_TYPE INFER_T_INFER_T_TYPE)
      infer_type_subst infer_type_subst_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE INFER_T_INFER_T_TYPE) --> LIST_TYPE TYPESYSTEM_T_TYPE -->
   LIST_TYPE INFER_T_INFER_T_TYPE) infer_type_subst_list infer_type_subst_list_v -/
theorem infer_type_subst_list_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE INFER_T_INFER_T_TYPE))
      (Arrow (LIST_TYPE TYPESYSTEM_T_TYPE) (LIST_TYPE INFER_T_INFER_T_TYPE)) infer_type_subst_list infer_type_subst_list_v := by replayed

/- HOL4: [.]
⊢ (Eq INFER_LOC_ERR_INFO_TYPE v12 --> Eq INFER_INF_ENV_TYPE v13 --> Eq (LIST_TYPE SHAPE_ASSERT_TYPE) v14 -->
   Eq (LIST_TYPE INFER_T_INFER_T_TYPE) v15 --> Eq INFER_INFER_ST_TYPE v11 -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) INFER_INFER_ST_TYPE)
    infer_shapes infer_shapes_v -/
theorem infer_shapes_v_thm (v12 : loc_err_info) (v13 : inf_env) (v14 : List shape_assert) (v15 : List infer_t) (v11 : infer_st) :
    PRECONDITION (infer_shapes_side v12 v13 v14 v15 v11) →
      Arrow (ml_translator.Eq INFER_LOC_ERR_INFO_TYPE v12)
        (Arrow (ml_translator.Eq INFER_INF_ENV_TYPE v13)
          (Arrow (ml_translator.Eq (LIST_TYPE SHAPE_ASSERT_TYPE) v14)
            (Arrow (ml_translator.Eq (LIST_TYPE INFER_T_INFER_T_TYPE) v15)
              (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v11)
                (PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
                  INFER_INFER_ST_TYPE)))))
        infer_shapes infer_shapes_v := by replayed

/- HOL4: [.]
⊢ (Eq INFER_LOC_ERR_INFO_TYPE v26 --> Eq INFER_INF_ENV_TYPE v27 --> Eq SHAPE_ASSERT_TYPE v28 -->
   Eq INFER_T_INFER_T_TYPE v29 --> Eq INFER_INFER_ST_TYPE v25 -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) INFER_INFER_ST_TYPE)
    infer_shape infer_shape_v -/
theorem infer_shape_v_thm (v26 : loc_err_info) (v27 : inf_env) (v28 : shape_assert) (v29 : infer_t) (v25 : infer_st) :
    PRECONDITION (infer_shape_side v26 v27 v28 v29 v25) →
      Arrow (ml_translator.Eq INFER_LOC_ERR_INFO_TYPE v26)
        (Arrow (ml_translator.Eq INFER_INF_ENV_TYPE v27)
          (Arrow (ml_translator.Eq SHAPE_ASSERT_TYPE v28)
            (Arrow (ml_translator.Eq INFER_T_INFER_T_TYPE v29)
              (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v25)
                (PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
                  INFER_INFER_ST_TYPE)))))
        infer_shape infer_shape_v := by replayed

/- HOL4: [.]
⊢ (Eq INFER_LOC_ERR_INFO_TYPE v12 --> Eq INFER_INF_ENV_TYPE v11 --> Eq (LIST_TYPE PAT_TYPE) v13 -->
   Eq INFER_INFER_ST_TYPE v14 -->
   PAIR_TYPE
     (ML_MONADBASE_EXC_TYPE
        (PAIR_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) (LIST_TYPE (PAIR_TYPE STRING_TYPE INFER_T_INFER_T_TYPE)))
        (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) INFER_INFER_ST_TYPE) infer_ps infer_ps_v -/
theorem infer_ps_v_thm (v12 : loc_err_info) (v11 : inf_env) (v13 : List pat) (v14 : infer_st) :
    PRECONDITION (infer_ps_side v12 v11 v13 v14) →
      Arrow (ml_translator.Eq INFER_LOC_ERR_INFO_TYPE v12)
        (Arrow (ml_translator.Eq INFER_INF_ENV_TYPE v11)
          (Arrow (ml_translator.Eq (LIST_TYPE PAT_TYPE) v13)
            (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v14)
              (PAIR_TYPE
                (ML_MONADBASE_EXC_TYPE
                  (PAIR_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) (LIST_TYPE (PAIR_TYPE STRING_TYPE INFER_T_INFER_T_TYPE)))
                  (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
                INFER_INFER_ST_TYPE))))
        infer_ps infer_ps_v := by replayed

/- HOL4: [.]
⊢ (Eq INFER_LOC_ERR_INFO_TYPE v34 --> Eq INFER_INF_ENV_TYPE v33 --> Eq (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE)) v35 -->
   Eq INFER_T_INFER_T_TYPE v37 --> Eq INFER_T_INFER_T_TYPE v38 --> Eq INFER_INFER_ST_TYPE v36 -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) INFER_INFER_ST_TYPE)
    infer_pes infer_pes_v -/
theorem infer_pes_v_thm (v34 : loc_err_info) (v33 : inf_env) (v35 : List (pat × exp)) (v37 : infer_t) (v38 : infer_t) (v36 : infer_st) :
    PRECONDITION (infer_pes_side v34 v33 v35 v37 v38 v36) →
      Arrow (ml_translator.Eq INFER_LOC_ERR_INFO_TYPE v34)
        (Arrow (ml_translator.Eq INFER_INF_ENV_TYPE v33)
          (Arrow (ml_translator.Eq (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE)) v35)
            (Arrow (ml_translator.Eq INFER_T_INFER_T_TYPE v37)
              (Arrow (ml_translator.Eq INFER_T_INFER_T_TYPE v38)
                (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v36)
                  (PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
                    INFER_INFER_ST_TYPE))))))
        infer_pes infer_pes_v := by replayed

/- HOL4: [.]
⊢ (Eq INFER_LOC_ERR_INFO_TYPE v71 --> Eq INFER_INF_ENV_TYPE v70 --> Eq PAT_TYPE v72 --> Eq INFER_INFER_ST_TYPE v73 -->
   PAIR_TYPE
     (ML_MONADBASE_EXC_TYPE (PAIR_TYPE INFER_T_INFER_T_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE INFER_T_INFER_T_TYPE)))
        (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) INFER_INFER_ST_TYPE) infer_p infer_p_v -/
theorem infer_p_v_thm (v71 : loc_err_info) (v70 : inf_env) (v72 : pat) (v73 : infer_st) :
    PRECONDITION (infer_p_side v71 v70 v72 v73) →
      Arrow (ml_translator.Eq INFER_LOC_ERR_INFO_TYPE v71)
        (Arrow (ml_translator.Eq INFER_INF_ENV_TYPE v70)
          (Arrow (ml_translator.Eq PAT_TYPE v72)
            (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v73)
              (PAIR_TYPE
                (ML_MONADBASE_EXC_TYPE
                  (PAIR_TYPE INFER_T_INFER_T_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE INFER_T_INFER_T_TYPE)))
                  (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
                INFER_INFER_ST_TYPE))))
        infer_p infer_p_v := by replayed

/- HOL4: (INFER_LOC_ERR_INFO_TYPE --> LIST_TYPE STRING_TYPE --> INFER_INF_ENV_TYPE --> a -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_INF_ENV_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) a) infer_open
    infer_open_v -/
theorem infer_open_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow INFER_LOC_ERR_INFO_TYPE
      (Arrow (LIST_TYPE STRING_TYPE)
        (Arrow INFER_INF_ENV_TYPE
          (Arrow a
            (PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_INF_ENV_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) a))))
      infer_open infer_open_v := by replayed

/- HOL4: [.]
⊢ (Eq INFER_LOC_ERR_INFO_TYPE v21 --> Eq INFER_INF_ENV_TYPE v20 -->
   Eq (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE))) v19 --> Eq INFER_INFER_ST_TYPE v22 -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
     INFER_INFER_ST_TYPE) infer_funs infer_funs_v -/
theorem infer_funs_v_thm (v21 : loc_err_info) (v20 : inf_env) (v19 : List (mlstring × mlstring × exp)) (v22 : infer_st) :
    PRECONDITION (infer_funs_side v21 v20 v19 v22) →
      Arrow (ml_translator.Eq INFER_LOC_ERR_INFO_TYPE v21)
        (Arrow (ml_translator.Eq INFER_INF_ENV_TYPE v20)
          (Arrow (ml_translator.Eq (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE))) v19)
            (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v22)
              (PAIR_TYPE
                (ML_MONADBASE_EXC_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
                INFER_INFER_ST_TYPE))))
        infer_funs infer_funs_v := by replayed

/- HOL4: [.]
⊢ (Eq INFER_LOC_ERR_INFO_TYPE v12 --> Eq INFER_INF_ENV_TYPE v11 --> Eq (LIST_TYPE EXP_TYPE) v13 -->
   Eq INFER_INFER_ST_TYPE v14 -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
     INFER_INFER_ST_TYPE) infer_es infer_es_v -/
theorem infer_es_v_thm (v12 : loc_err_info) (v11 : inf_env) (v13 : List exp) (v14 : infer_st) :
    PRECONDITION (infer_es_side v12 v11 v13 v14) →
      Arrow (ml_translator.Eq INFER_LOC_ERR_INFO_TYPE v12)
        (Arrow (ml_translator.Eq INFER_INF_ENV_TYPE v11)
          (Arrow (ml_translator.Eq (LIST_TYPE EXP_TYPE) v13)
            (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v14)
              (PAIR_TYPE
                (ML_MONADBASE_EXC_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
                INFER_INFER_ST_TYPE))))
        infer_es infer_es_v := by replayed

/- HOL4: [.]
⊢ (Eq INFER_LOC_ERR_INFO_TYPE v219 --> Eq INFER_INF_ENV_TYPE v218 --> Eq EXP_TYPE v220 -->
   Eq INFER_INFER_ST_TYPE v221 -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_T_INFER_T_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
     INFER_INFER_ST_TYPE) infer_e infer_e_v -/
theorem infer_e_v_thm (v219 : loc_err_info) (v218 : inf_env) (v220 : exp) (v221 : infer_st) :
    PRECONDITION (infer_e_side v219 v218 v220 v221) →
      Arrow (ml_translator.Eq INFER_LOC_ERR_INFO_TYPE v219)
        (Arrow (ml_translator.Eq INFER_INF_ENV_TYPE v218)
          (Arrow (ml_translator.Eq EXP_TYPE v220)
            (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v221)
              (PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_T_INFER_T_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
                INFER_INFER_ST_TYPE))))
        infer_e infer_e_v := by replayed

/- HOL4: [.]
⊢ (Eq INFER_INF_ENV_TYPE v12 --> Eq (LIST_TYPE DEC_TYPE) v13 --> Eq INFER_INFER_ST_TYPE v11 -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_INF_ENV_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
     INFER_INFER_ST_TYPE) infer_ds infer_ds_v -/
theorem infer_ds_v_thm (v12 : inf_env) (v13 : List dec) (v11 : infer_st) :
    PRECONDITION (infer_ds_side v12 v13 v11) →
      Arrow (ml_translator.Eq INFER_INF_ENV_TYPE v12)
        (Arrow (ml_translator.Eq (LIST_TYPE DEC_TYPE) v13)
          (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v11)
            (PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_INF_ENV_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
              INFER_INFER_ST_TYPE)))
        infer_ds infer_ds_v := by replayed

/- HOL4: (LIST_TYPE INFER_T_INFER_T_TYPE --> INFER_T_INFER_T_TYPE --> INFER_T_INFER_T_TYPE) infer_deBruijn_subst
    infer_debruijn_subst_v -/
theorem infer_debruijn_subst_v_thm :
    Arrow (LIST_TYPE INFER_T_INFER_T_TYPE) (Arrow INFER_T_INFER_T_TYPE INFER_T_INFER_T_TYPE) infer_deBruijn_subst
      infer_debruijn_subst_v := by replayed

/- HOL4: (LIST_TYPE INFER_T_INFER_T_TYPE --> LIST_TYPE INFER_T_INFER_T_TYPE --> LIST_TYPE INFER_T_INFER_T_TYPE)
    infer_deBruijn_subst_list infer_debruijn_subst_list_v -/
theorem infer_debruijn_subst_list_v_thm :
    Arrow (LIST_TYPE INFER_T_INFER_T_TYPE) (Arrow (LIST_TYPE INFER_T_INFER_T_TYPE) (LIST_TYPE INFER_T_INFER_T_TYPE))
      infer_deBruijn_subst_list infer_debruijn_subst_list_v := by replayed

/- HOL4: [.]
⊢ (Eq INFER_INF_ENV_TYPE v146 --> Eq DEC_TYPE v147 --> Eq INFER_INFER_ST_TYPE v145 -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_INF_ENV_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
     INFER_INFER_ST_TYPE) infer_d infer_d_v -/
theorem infer_d_v_thm (v146 : inf_env) (v147 : dec) (v145 : infer_st) :
    PRECONDITION (infer_d_side v146 v147 v145) →
      Arrow (ml_translator.Eq INFER_INF_ENV_TYPE v146)
        (Arrow (ml_translator.Eq DEC_TYPE v147)
          (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v145)
            (PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_INF_ENV_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
              INFER_INFER_ST_TYPE)))
        infer_d infer_d_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE a TYPESYSTEM_T_TYPE) --> INFER_T_INFER_T_TYPE -->
   STRING_TYPE) inf_type_to_string inf_type_to_string_v -/
theorem inf_type_to_string_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE a TYPESYSTEM_T_TYPE))
      (Arrow INFER_T_INFER_T_TYPE STRING_TYPE) inf_type_to_string inf_type_to_string_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE a TYPESYSTEM_T_TYPE) --> INFER_T_INFER_T_TYPE -->
   PAIR_TYPE STRING_TYPE NUM) inf_type_to_string_rec inf_type_to_string_rec_v -/
theorem inf_type_to_string_rec_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE a TYPESYSTEM_T_TYPE))
      (Arrow INFER_T_INFER_T_TYPE (PAIR_TYPE STRING_TYPE NUM)) inf_type_to_string_rec inf_type_to_string_rec_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE a TYPESYSTEM_T_TYPE) -->
   LIST_TYPE INFER_T_INFER_T_TYPE --> LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) inf_type_to_string_rec_list
    inf_type_to_string_rec_list_v -/
theorem inf_type_to_string_rec_list_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE a TYPESYSTEM_T_TYPE))
      (Arrow (LIST_TYPE INFER_T_INFER_T_TYPE) (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))) inf_type_to_string_rec_list
      inf_type_to_string_rec_list_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE --> LIST_TYPE STRING_TYPE) inf_env_to_types_string inf_env_to_types_string_v -/
theorem inf_env_to_types_string_v_thm :
    Arrow INFER_INF_ENV_TYPE (LIST_TYPE STRING_TYPE) inf_env_to_types_string inf_env_to_types_string_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE --> ID_TYPE STRING_TYPE STRING_TYPE --> NUM) ienv_con_arity ienv_con_arity_v -/
theorem ienv_con_arity_v_thm :
    Arrow INFER_INF_ENV_TYPE (Arrow (ID_TYPE STRING_TYPE STRING_TYPE) NUM) ienv_con_arity ienv_con_arity_v := by replayed

/- HOL4: (ID_TYPE STRING_TYPE STRING_TYPE --> STRING_TYPE) id_to_string id_to_string_v -/
theorem id_to_string_v_thm : Arrow (ID_TYPE STRING_TYPE STRING_TYPE) STRING_TYPE id_to_string id_to_string_v := by replayed

/- HOL4: (NUM --> NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE a TYPESYSTEM_T_TYPE) --> OPTION_TYPE STRING_TYPE)
    get_tyname get_tyname_v -/
theorem get_tyname_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM
      (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE a TYPESYSTEM_T_TYPE)) (OPTION_TYPE STRING_TYPE))
      get_tyname get_tyname_v := by replayed

/- HOL4: (INFER_INFER_ST_TYPE --> PAIR_TYPE (ML_MONADBASE_EXC_TYPE NUM a) INFER_INFER_ST_TYPE) get_next_uvar get_next_uvar_v -/
theorem get_next_uvar_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow INFER_INFER_ST_TYPE (PAIR_TYPE (ML_MONADBASE_EXC_TYPE NUM a) INFER_INFER_ST_TYPE) get_next_uvar get_next_uvar_v := by replayed

/- HOL4: (NUM --> NUM --> FMAP_TYPE num_cmp NUM NUM --> INFER_T_INFER_T_TYPE -->
   PAIR_TYPE NUM (PAIR_TYPE (FMAP_TYPE num_cmp NUM NUM) INFER_T_INFER_T_TYPE)) generalise generalise_v -/
theorem generalise_v_thm :
    Arrow NUM
      (Arrow NUM
        (Arrow (FMAP_TYPE num_compare NUM NUM)
          (Arrow INFER_T_INFER_T_TYPE (PAIR_TYPE NUM (PAIR_TYPE (FMAP_TYPE num_compare NUM NUM) INFER_T_INFER_T_TYPE)))))
      generalise generalise_v := by replayed

/- HOL4: (NUM --> NUM --> FMAP_TYPE num_cmp NUM NUM --> LIST_TYPE INFER_T_INFER_T_TYPE -->
   PAIR_TYPE NUM (PAIR_TYPE (FMAP_TYPE num_cmp NUM NUM) (LIST_TYPE INFER_T_INFER_T_TYPE))) generalise_list
    generalise_list_v -/
theorem generalise_list_v_thm :
    Arrow NUM
      (Arrow NUM
        (Arrow (FMAP_TYPE num_compare NUM NUM)
          (Arrow (LIST_TYPE INFER_T_INFER_T_TYPE)
            (PAIR_TYPE NUM (PAIR_TYPE (FMAP_TYPE num_compare NUM NUM) (LIST_TYPE INFER_T_INFER_T_TYPE))))))
      generalise_list generalise_list_v := by replayed

/- HOL4: (INFER_INFER_ST_TYPE --> PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_T_INFER_T_TYPE a) INFER_INFER_ST_TYPE) fresh_uvar
    fresh_uvar_v -/
theorem fresh_uvar_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow INFER_INFER_ST_TYPE (PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_T_INFER_T_TYPE a) INFER_INFER_ST_TYPE) fresh_uvar
      fresh_uvar_v := by replayed

/- HOL4: (INFER_INF_ENV_TYPE --> INFER_INF_ENV_TYPE --> INFER_INF_ENV_TYPE) extend_dec_ienv extend_dec_ienv_v -/
theorem extend_dec_ienv_v_thm :
    Arrow INFER_INF_ENV_TYPE (Arrow INFER_INF_ENV_TYPE INFER_INF_ENV_TYPE) extend_dec_ienv extend_dec_ienv_v := by replayed

/- HOL4: [.]
⊢ (Eq INFER_LOC_ERR_INFO_TYPE v511 --> Eq OP_TYPE v512 --> Eq (LIST_TYPE INFER_T_INFER_T_TYPE) v514 -->
   Eq INFER_INFER_ST_TYPE v513 -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_T_INFER_T_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
     INFER_INFER_ST_TYPE) constrain_op constrain_op_v -/
theorem constrain_op_v_thm (v511 : loc_err_info) (v512 : op) (v514 : List infer_t) (v513 : infer_st) :
    PRECONDITION (constrain_op_side v511 v512 v514 v513) →
      Arrow (ml_translator.Eq INFER_LOC_ERR_INFO_TYPE v511)
        (Arrow (ml_translator.Eq OP_TYPE v512)
          (Arrow (ml_translator.Eq (LIST_TYPE INFER_T_INFER_T_TYPE) v514)
            (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v513)
              (PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_T_INFER_T_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
                INFER_INFER_ST_TYPE))))
        constrain_op constrain_op_v := by replayed

/- HOL4: (a --> LIST_TYPE a --> LIST_TYPE a) commas commas_1_v -/
theorem commas_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a (Arrow (LIST_TYPE a) (LIST_TYPE a)) commas commas_1_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) -->
   AST_T_TYPE --> BOOL) check_type_names check_type_names_v -/
theorem check_type_names_v_thm :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
      (Arrow AST_T_TYPE BOOL) check_type_names check_type_names_v := by replayed

/- HOL4: (INFER_LOC_ERR_INFO_TYPE -->
   NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) -->
   LIST_TYPE
     (PAIR_TYPE (LIST_TYPE STRING_TYPE)
        (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))))) --> a -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) a) check_type_definition
    check_type_definition_v -/
theorem check_type_definition_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow INFER_LOC_ERR_INFO_TYPE
      (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
        (Arrow
          (LIST_TYPE
            (PAIR_TYPE (LIST_TYPE STRING_TYPE)
              (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))))))
          (Arrow a (PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) a))))
      check_type_definition check_type_definition_v := by replayed

/- HOL4: (NUM --> LIST_TYPE STRING_TYPE --> TYPESYSTEM_T_TYPE --> BOOL) check_freevars check_freevars_v -/
theorem check_freevars_v_thm :
    Arrow NUM (Arrow (LIST_TYPE STRING_TYPE) (Arrow TYPESYSTEM_T_TYPE BOOL)) check_freevars check_freevars_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> AST_T_TYPE --> BOOL) check_freevars_ast check_freevars_ast_v -/
theorem check_freevars_ast_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow AST_T_TYPE BOOL) check_freevars_ast check_freevars_ast_v := by replayed

/- HOL4: [.]
⊢ (INFER_LOC_ERR_INFO_TYPE --> (c --> b) --> LIST_TYPE c --> a -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) b)) a) check_dups check_dups_v -/
theorem check_dups_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : γ → v → Prop) (b : β → v → Prop) (a : α → v → Prop) :
    EqualityType c →
      Arrow INFER_LOC_ERR_INFO_TYPE
        (Arrow (Arrow c b)
          (Arrow (LIST_TYPE c)
            (Arrow a (PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) b)) a))))
        check_dups check_dups_v := by replayed

/- HOL4: (PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE)))) -->
   BOOL) check_dup_ctors check_dup_ctors_v -/
theorem check_dup_ctors_v_thm :
    Arrow
      (PAIR_TYPE (LIST_TYPE STRING_TYPE)
        (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE)))))
      BOOL check_dup_ctors check_dup_ctors_v := by replayed

/- HOL4: (INFER_LOC_ERR_INFO_TYPE -->
   NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) -->
   LIST_TYPE
     (PAIR_TYPE (LIST_TYPE STRING_TYPE)
        (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))))) --> a -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) a) check_ctors
    check_ctors_v -/
theorem check_ctors_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow INFER_LOC_ERR_INFO_TYPE
      (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
        (Arrow
          (LIST_TYPE
            (PAIR_TYPE (LIST_TYPE STRING_TYPE)
              (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))))))
          (Arrow a (PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) a))))
      check_ctors check_ctors_v := by replayed

/- HOL4: (INFER_LOC_ERR_INFO_TYPE -->
   NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) -->
   LIST_TYPE STRING_TYPE --> LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE)) --> a -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) a) check_ctor_types
    check_ctor_types_v -/
theorem check_ctor_types_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow INFER_LOC_ERR_INFO_TYPE
      (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
        (Arrow (LIST_TYPE STRING_TYPE)
          (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE)))
            (Arrow a (PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) a)))))
      check_ctor_types check_ctor_types_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) -->
   LIST_TYPE
     (PAIR_TYPE (LIST_TYPE STRING_TYPE)
        (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))))) --> BOOL) check_ctor_tenv
    check_ctor_tenv_v -/
theorem check_ctor_tenv_v_thm :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
      (Arrow
        (LIST_TYPE
          (PAIR_TYPE (LIST_TYPE STRING_TYPE)
            (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))))))
        BOOL)
      check_ctor_tenv check_ctor_tenv_v := by replayed

/- HOL4: (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) -->
   LIST_TYPE (PAIR_TYPE c (PAIR_TYPE e (LIST_TYPE (PAIR_TYPE b (LIST_TYPE AST_T_TYPE))))) --> LIST_TYPE d -->
   NAMESPACE_NAMESPACE_TYPE a b (PAIR_TYPE c (PAIR_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) d))) build_ctor_tenv
    build_ctor_tenv_v -/
theorem build_ctor_tenv_v_thm {α β γ δ ε : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] (c : γ → v → Prop) (e : ε → v → Prop) (b : β → v → Prop) (d : δ → v → Prop) (a : α → v → Prop) :
    Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
      (Arrow (LIST_TYPE (PAIR_TYPE c (PAIR_TYPE e (LIST_TYPE (PAIR_TYPE b (LIST_TYPE AST_T_TYPE))))))
        (Arrow (LIST_TYPE d) (NAMESPACE_NAMESPACE_TYPE a b (PAIR_TYPE c (PAIR_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) d)))))
      build_ctor_tenv build_ctor_tenv_v := by replayed

/- HOL4: PRECONDITION (t_wfs v4.subst) ⇒
  (Eq INFER_T_INFER_T_TYPE v3 --> Eq INFER_INFER_ST_TYPE v4 -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_T_INFER_T_TYPE a) INFER_INFER_ST_TYPE) apply_subst apply_subst_v -/
theorem apply_subst_v_thm {α : Type} [Nonempty α] (v4 : infer_st) (v3 : infer_t) (a : α → v → Prop) :
    PRECONDITION (t_wfs (infer_st.subst v4)) →
      Arrow (ml_translator.Eq INFER_T_INFER_T_TYPE v3)
        (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v4)
          (PAIR_TYPE (ML_MONADBASE_EXC_TYPE INFER_T_INFER_T_TYPE a) INFER_INFER_ST_TYPE))
        apply_subst apply_subst_v := by replayed

/- HOL4: PRECONDITION (t_wfs v4.subst) ⇒
  (Eq (LIST_TYPE INFER_T_INFER_T_TYPE) v3 --> Eq INFER_INFER_ST_TYPE v4 -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) a) INFER_INFER_ST_TYPE) apply_subst_list
    apply_subst_list_v -/
theorem apply_subst_list_v_thm {α : Type} [Nonempty α] (v4 : infer_st) (v3 : List infer_t) (a : α → v → Prop) :
    PRECONDITION (t_wfs (infer_st.subst v4)) →
      Arrow (ml_translator.Eq (LIST_TYPE INFER_T_INFER_T_TYPE) v3)
        (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v4)
          (PAIR_TYPE (ML_MONADBASE_EXC_TYPE (LIST_TYPE INFER_T_INFER_T_TYPE) a) INFER_INFER_ST_TYPE))
        apply_subst_list apply_subst_list_v := by replayed

/- HOL4: [.] ⊢ (LIST_TYPE (PAIR_TYPE a b) --> LIST_TYPE (PAIR_TYPE a b)) alist_nub alist_nub_v -/
theorem alist_nub_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    EqualityType a → Arrow (LIST_TYPE (PAIR_TYPE a b)) (LIST_TYPE (PAIR_TYPE a b)) alist_nub alist_nub_v := by replayed

/- HOL4: (NUM --> PAIR_TYPE STRING_TYPE NUM --> STRING_TYPE) add_parens add_parens_v -/
theorem add_parens_v_thm : Arrow NUM (Arrow (PAIR_TYPE STRING_TYPE NUM) STRING_TYPE) add_parens add_parens_v := by replayed

/- HOL4: [.]
⊢ (Eq INFER_LOC_ERR_INFO_TYPE v16 --> Eq (LIST_TYPE INFER_T_INFER_T_TYPE) v17 -->
   Eq (LIST_TYPE INFER_T_INFER_T_TYPE) v18 --> Eq INFER_INFER_ST_TYPE v15 -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) INFER_INFER_ST_TYPE)
    add_constraints add_constraints_v -/
theorem add_constraints_v_thm (v16 : loc_err_info) (v17 : List infer_t) (v18 : List infer_t) (v15 : infer_st) :
    PRECONDITION (add_constraints_side v16 v17 v18 v15) →
      Arrow (ml_translator.Eq INFER_LOC_ERR_INFO_TYPE v16)
        (Arrow (ml_translator.Eq (LIST_TYPE INFER_T_INFER_T_TYPE) v17)
          (Arrow (ml_translator.Eq (LIST_TYPE INFER_T_INFER_T_TYPE) v18)
            (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v15)
              (PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
                INFER_INFER_ST_TYPE))))
        add_constraints add_constraints_v := by replayed

/- HOL4: [.]
⊢ (Eq INFER_LOC_ERR_INFO_TYPE v2 --> Eq INFER_T_INFER_T_TYPE v3 --> Eq INFER_T_INFER_T_TYPE v4 -->
   Eq INFER_INFER_ST_TYPE v5 -->
   PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE)) INFER_INFER_ST_TYPE)
    add_constraint add_constraint_v -/
theorem add_constraint_v_thm (v2 : loc_err_info) (v3 : infer_t) (v4 : infer_t) (v5 : infer_st) :
    PRECONDITION (add_constraint_side v2 v3 v4 v5) →
      Arrow (ml_translator.Eq INFER_LOC_ERR_INFO_TYPE v2)
        (Arrow (ml_translator.Eq INFER_T_INFER_T_TYPE v3)
          (Arrow (ml_translator.Eq INFER_T_INFER_T_TYPE v4)
            (Arrow (ml_translator.Eq INFER_INFER_ST_TYPE v5)
              (PAIR_TYPE (ML_MONADBASE_EXC_TYPE UNIT_TYPE (PAIR_TYPE (OPTION_TYPE LOCS_TYPE) STRING_TYPE))
                INFER_INFER_ST_TYPE))))
        add_constraint add_constraint_v := by replayed

end inferProg
