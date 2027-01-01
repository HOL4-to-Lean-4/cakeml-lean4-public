import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Characteristic.CfFFIType
import CakeML.Characteristic.CfFFITypeExtras
import CakeML.Characteristic.CfHeapsBase
import CakeML.Compiler.Backend.RegAlloc.LinearScan
import CakeML.Compiler.Backend.RegAlloc.RegAlloc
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
import CakeML.Prelude.WordLangSizes
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.RegAllocProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.RegAllocProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.RegAllocProg3
import CakeML.Replay.RegAllocProofs13
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace reg_allocProg
open HOL
open ast (Alength App Asub Aupdate Con Handle Ident Opassign Opderef Pcon Pvar Raise exp op pat)
open cfFFIType (ffi)
open cfHeapsBase (ffi_result heap_part)
open from_labProg (ML_MONADBASE_EXC_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open linear_scan (add_active_interval apply_bij_on_clash_tree apply_bijection bijection_state colors_length colors_sub find_bijection_clash_tree find_bijection_init find_bijection_step find_color find_color_in_colornum find_color_in_list fix_domination get_intervals get_live_backward get_live_tree i_linear_scan_hidden_state int_beg_length int_beg_sub int_end_length int_end_sub linear_reg_alloc_pass1_initial_state linear_reg_alloc_pass2_initial_state linear_scan_hidden_state linear_scan_reg_alloc linear_scan_state live_tree numset_list_add_if numset_list_add_if_gt numset_list_add_if_lt numset_list_insert run_linear_reg_alloc_intervals size_of_clash_tree sorted_moves_length sorted_moves_sub sorted_regs_length sorted_regs_sub update_colors update_int_beg update_int_end update_sorted_moves update_sorted_regs)
open ml_monadBase (M_failure exc)
open ml_monad_translator (EvalM MONAD write_list)
open ml_prog (lookup_cons)
open ml_translator (Arrow BOOL CHAR CONTAINER Eval INT LIST_TYPE NUM PAIR_TYPE UNIT_TYPE)
open mlstring (implode mlstring)
open reg_alloc (Fail Subscript adj_ls_length adj_ls_sub algorithm clash_tree coalesced_length coalesced_sub degrees_length degrees_sub extract_tag get_avail_moves_wl get_dim get_freeze_wl get_simp_wl get_spill_wl get_stack get_unavail_moves_wl handle_Fail handle_Subscript ira_state is_phy_var is_stack_var list_remap mk_bij mk_bij_aux move_related_length move_related_sub moves_to_sp node_tag_length node_tag_sub numset_list_delete pri_move_insert ra_state raise_Fail raise_Subscript reg_alloc reg_alloc_aux resort_moves safe_div set_avail_moves_wl set_dim set_freeze_wl set_simp_wl set_spill_wl set_stack set_unavail_moves_wl smerge sort_moves sorted_insert sorted_mem sp_default state_exn tag tag_col unbound_colour undir_move_insert update_adj_ls update_coalesced update_degrees update_move update_move_related update_node_tag)
open semanticPrimitives (ExnStamp result sem_env stamp v)
open sptree (delete foldi toAList union)
open std_prelude (OPTION_TYPE)

/- HOL4:  [..]
Eval env nexp (NUM n) ⇒
  EvalM ro env st (App Asub [Var (Short «coalesced»); nexp]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE (coalesced_sub n))
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem coalesced_sub_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_coalesced : v) (nexp : exp) (n : Nat) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "coalesced"))) = some init_coalesced →
        Eval env nexp (NUM n) →
          EvalM ro env st (App Asub [Ident («namespace».Short (implode (lit "coalesced"))), nexp])
            (MONAD NUM REG_ALLOC_STATE_EXN_TYPE (coalesced_sub n))
            (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
              p) := by replayed

/- HOL4: ∀x env.
    nsLookup env.v (Short «coalesced») = SOME init_coalesced ⇒
    EvalM ro env st (App Alength [Var (Short «coalesced»)]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE coalesced_length)
      (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
         init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem coalesced_length_thm {δ ffi : Type} [Nonempty δ] [Nonempty ffi] (init_coalesced : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : δ) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "coalesced"))) = some init_coalesced →
      EvalM ro env st (App Alength [Ident («namespace».Short (implode (lit "coalesced")))])
        (MONAD NUM REG_ALLOC_STATE_EXN_TYPE coalesced_length)
        (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
            init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
          p) := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE INT --> SPTREE_SPT_TYPE INT) apply_bijection apply_bijection_v -/
theorem apply_bijection_v_thm :
    Arrow (SPTREE_SPT_TYPE NUM) (Arrow (SPTREE_SPT_TYPE INT) (SPTREE_SPT_TYPE INT)) apply_bijection apply_bijection_v := by replayed

/- HOL4: (REG_ALLOC_CLASH_TREE_TYPE --> SPTREE_SPT_TYPE NUM --> REG_ALLOC_CLASH_TREE_TYPE) apply_bij_on_clash_tree
    apply_bij_on_clash_tree_v -/
theorem apply_bij_on_clash_tree_v_thm :
    Arrow REG_ALLOC_CLASH_TREE_TYPE (Arrow (SPTREE_SPT_TYPE NUM) REG_ALLOC_CLASH_TREE_TYPE) apply_bij_on_clash_tree
      apply_bij_on_clash_tree_v := by replayed

/- HOL4:  [....]
EvalM ro env st (App Aupdate [Var (Short «adj_ls»); nexp; xexp])
    (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_adj_ls n x))
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem adj_ls_update_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_adj_ls : v) (nexp : exp) (n : Nat) (xexp : exp) (x : List Nat) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "adj_ls"))) = some init_adj_ls →
        Eval env nexp (NUM n) →
          Eval env xexp (LIST_TYPE NUM x) →
            EvalM ro env st (App Aupdate [Ident («namespace».Short (implode (lit "adj_ls"))), nexp, xexp])
              (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_adj_ls n x))
              (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                  init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
                p) := by replayed

/- HOL4:  [..]
Eval env nexp (NUM n) ⇒
  EvalM ro env st (App Asub [Var (Short «adj_ls»); nexp])
    (MONAD (LIST_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE (adj_ls_sub n))
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem adj_ls_sub_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_adj_ls : v) (nexp : exp) (n : Nat) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "adj_ls"))) = some init_adj_ls →
        Eval env nexp (NUM n) →
          EvalM ro env st (App Asub [Ident («namespace».Short (implode (lit "adj_ls"))), nexp])
            (MONAD (LIST_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE (adj_ls_sub n))
            (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
              p) := by replayed

/- HOL4: ∀x env.
    nsLookup env.v (Short «adj_ls») = SOME init_adj_ls ⇒
    EvalM ro env st (App Alength [Var (Short «adj_ls»)]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE adj_ls_length)
      (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
         init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem adj_ls_length_thm {δ ffi : Type} [Nonempty δ] [Nonempty ffi] (init_adj_ls : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : δ) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "adj_ls"))) = some init_adj_ls →
      EvalM ro env st (App Alength [Ident («namespace».Short (implode (lit "adj_ls")))])
        (MONAD NUM REG_ALLOC_STATE_EXN_TYPE adj_ls_length)
        (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
            init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
          p) := by replayed

/- HOL4: (PAIR_TYPE INT NUM --> LIST_TYPE (PAIR_TYPE INT NUM) --> LIST_TYPE (PAIR_TYPE INT NUM)) add_active_interval
    add_active_interval_v -/
theorem add_active_interval_v_thm :
    Arrow (PAIR_TYPE INT NUM) (Arrow (LIST_TYPE (PAIR_TYPE INT NUM)) (LIST_TYPE (PAIR_TYPE INT NUM))) add_active_interval
      add_active_interval_v := by replayed

end reg_allocProg
