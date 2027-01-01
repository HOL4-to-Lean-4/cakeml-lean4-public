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

/- HOL4: (LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE --> PAIR_TYPE NUM NUM) i_linear_scan_hidden_state_colors
    recordtypei_linear_scan_hidden_stateseldefcolors_v -/
theorem recordtypei_linear_scan_hidden_stateseldefcolors_v_thm :
    Arrow LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE (PAIR_TYPE NUM NUM) i_linear_scan_hidden_state.colors
      recordtypei_linear_scan_hidden_stateseldefcolors_v := by replayed

/- HOL4: ((PAIR_TYPE NUM NUM --> PAIR_TYPE NUM NUM) --> LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE -->
   LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE) colors_fupd recordtypei_linear_scan_hidden_stateseldefcolors_fupd_v -/
theorem recordtypei_linear_scan_hidden_stateseldefcolors_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE NUM NUM) (PAIR_TYPE NUM NUM))
      (Arrow LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE)
      i_linear_scan_hidden_state.colors_fupd recordtypei_linear_scan_hidden_stateseldefcolors_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_BIJECTION_STATE_TYPE --> NUM) bijection_state_nstack recordtypebijection_stateseldefnstack_v -/
theorem recordtypebijection_stateseldefnstack_v_thm :
    Arrow LINEAR_SCAN_BIJECTION_STATE_TYPE NUM bijection_state.nstack recordtypebijection_stateseldefnstack_v := by replayed

/- HOL4: ((NUM --> NUM) --> LINEAR_SCAN_BIJECTION_STATE_TYPE --> LINEAR_SCAN_BIJECTION_STATE_TYPE) nstack_fupd
    recordtypebijection_stateseldefnstack_fupd_v -/
theorem recordtypebijection_stateseldefnstack_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow LINEAR_SCAN_BIJECTION_STATE_TYPE LINEAR_SCAN_BIJECTION_STATE_TYPE)
      (fun x x_1 => { x_1 with nstack := x (bijection_state.nstack x_1) }) recordtypebijection_stateseldefnstack_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_BIJECTION_STATE_TYPE --> NUM) bijection_state_nmax recordtypebijection_stateseldefnmax_v -/
theorem recordtypebijection_stateseldefnmax_v_thm :
    Arrow LINEAR_SCAN_BIJECTION_STATE_TYPE NUM bijection_state.nmax recordtypebijection_stateseldefnmax_v := by replayed

/- HOL4: ((NUM --> NUM) --> LINEAR_SCAN_BIJECTION_STATE_TYPE --> LINEAR_SCAN_BIJECTION_STATE_TYPE) nmax_fupd
    recordtypebijection_stateseldefnmax_fupd_v -/
theorem recordtypebijection_stateseldefnmax_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow LINEAR_SCAN_BIJECTION_STATE_TYPE LINEAR_SCAN_BIJECTION_STATE_TYPE)
      (fun x x_1 => { x_1 with nmax := x (bijection_state.nmax x_1) }) recordtypebijection_stateseldefnmax_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_BIJECTION_STATE_TYPE --> NUM) bijection_state_nalloc recordtypebijection_stateseldefnalloc_v -/
theorem recordtypebijection_stateseldefnalloc_v_thm :
    Arrow LINEAR_SCAN_BIJECTION_STATE_TYPE NUM bijection_state.nalloc recordtypebijection_stateseldefnalloc_v := by replayed

/- HOL4: ((NUM --> NUM) --> LINEAR_SCAN_BIJECTION_STATE_TYPE --> LINEAR_SCAN_BIJECTION_STATE_TYPE) nalloc_fupd
    recordtypebijection_stateseldefnalloc_fupd_v -/
theorem recordtypebijection_stateseldefnalloc_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow LINEAR_SCAN_BIJECTION_STATE_TYPE LINEAR_SCAN_BIJECTION_STATE_TYPE)
      (fun x x_1 => { x_1 with nalloc := x (bijection_state.nalloc x_1) }) recordtypebijection_stateseldefnalloc_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_BIJECTION_STATE_TYPE --> SPTREE_SPT_TYPE NUM) bijection_state_invbij
    recordtypebijection_stateseldefinvbij_v -/
theorem recordtypebijection_stateseldefinvbij_v_thm :
    Arrow LINEAR_SCAN_BIJECTION_STATE_TYPE (SPTREE_SPT_TYPE NUM) bijection_state.invbij
      recordtypebijection_stateseldefinvbij_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE NUM) --> LINEAR_SCAN_BIJECTION_STATE_TYPE -->
   LINEAR_SCAN_BIJECTION_STATE_TYPE) invbij_fupd recordtypebijection_stateseldefinvbij_fupd_v -/
theorem recordtypebijection_stateseldefinvbij_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE NUM) (SPTREE_SPT_TYPE NUM))
      (Arrow LINEAR_SCAN_BIJECTION_STATE_TYPE LINEAR_SCAN_BIJECTION_STATE_TYPE)
      (fun x x_1 => { x_1 with invbij := x (bijection_state.invbij x_1) }) recordtypebijection_stateseldefinvbij_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_BIJECTION_STATE_TYPE --> SPTREE_SPT_TYPE NUM) bijection_state_bij recordtypebijection_stateseldefbij_v -/
theorem recordtypebijection_stateseldefbij_v_thm :
    Arrow LINEAR_SCAN_BIJECTION_STATE_TYPE (SPTREE_SPT_TYPE NUM) bijection_state.bij recordtypebijection_stateseldefbij_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE NUM --> SPTREE_SPT_TYPE NUM) --> LINEAR_SCAN_BIJECTION_STATE_TYPE -->
   LINEAR_SCAN_BIJECTION_STATE_TYPE) bij_fupd recordtypebijection_stateseldefbij_fupd_v -/
theorem recordtypebijection_stateseldefbij_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE NUM) (SPTREE_SPT_TYPE NUM))
      (Arrow LINEAR_SCAN_BIJECTION_STATE_TYPE LINEAR_SCAN_BIJECTION_STATE_TYPE)
      (fun x x_1 => { x_1 with bij := x (bijection_state.bij x_1) }) recordtypebijection_stateseldefbij_fupd_v := by replayed

/- HOL4: (a --> NUM --> b --> SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE a b)) --> SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE a b)))
    pri_move_insert pri_move_insert_v -/
theorem pri_move_insert_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a
      (Arrow NUM
        (Arrow b (Arrow (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE a b))) (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE a b))))))
      pri_move_insert pri_move_insert_v := by replayed

/- HOL4: (LIST_TYPE NUM --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) numset_list_insert numset_list_insert_v -/
theorem numset_list_insert_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) numset_list_insert
      numset_list_insert_v := by replayed

/- HOL4: (LIST_TYPE NUM --> SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a) numset_list_delete numset_list_delete_v -/
theorem numset_list_delete_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE NUM) (Arrow (SPTREE_SPT_TYPE a) (SPTREE_SPT_TYPE a)) numset_list_delete numset_list_delete_v := by replayed

/- HOL4: (LIST_TYPE NUM --> INT --> SPTREE_SPT_TYPE INT --> (INT --> INT --> BOOL) --> SPTREE_SPT_TYPE INT) numset_list_add_if
    numset_list_add_if_v -/
theorem numset_list_add_if_v_thm :
    Arrow (LIST_TYPE NUM)
      (Arrow INT (Arrow (SPTREE_SPT_TYPE INT) (Arrow (Arrow INT (Arrow INT BOOL)) (SPTREE_SPT_TYPE INT))))
      numset_list_add_if numset_list_add_if_v := by replayed

/- HOL4: (LIST_TYPE NUM --> INT --> SPTREE_SPT_TYPE INT --> SPTREE_SPT_TYPE INT) numset_list_add_if_lt numset_list_add_if_lt_v -/
theorem numset_list_add_if_lt_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow INT (Arrow (SPTREE_SPT_TYPE INT) (SPTREE_SPT_TYPE INT))) numset_list_add_if_lt
      numset_list_add_if_lt_v := by replayed

/- HOL4: (LIST_TYPE NUM --> INT --> SPTREE_SPT_TYPE INT --> SPTREE_SPT_TYPE INT) numset_list_add_if_gt numset_list_add_if_gt_v -/
theorem numset_list_add_if_gt_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow INT (Arrow (SPTREE_SPT_TYPE INT) (SPTREE_SPT_TYPE INT))) numset_list_add_if_gt
      numset_list_add_if_gt_v := by replayed

/- HOL4:  [....]
EvalM ro env st (App Aupdate [Var (Short «node_tag»); nexp; xexp])
    (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_node_tag n x))
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem node_tag_update_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_node_tag : v) (nexp : exp) (n : Nat) (xexp : exp) (x : tag) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "node_tag"))) = some init_node_tag →
        Eval env nexp (NUM n) →
          Eval env xexp (REG_ALLOC_TAG_TYPE x) →
            EvalM ro env st (App Aupdate [Ident («namespace».Short (implode (lit "node_tag"))), nexp, xexp])
              (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_node_tag n x))
              (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                  init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
                p) := by replayed

/- HOL4:  [..]
Eval env nexp (NUM n) ⇒
  EvalM ro env st (App Asub [Var (Short «node_tag»); nexp])
    (MONAD REG_ALLOC_TAG_TYPE REG_ALLOC_STATE_EXN_TYPE (node_tag_sub n))
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem node_tag_sub_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_node_tag : v) (nexp : exp) (n : Nat) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "node_tag"))) = some init_node_tag →
        Eval env nexp (NUM n) →
          EvalM ro env st (App Asub [Ident («namespace».Short (implode (lit "node_tag"))), nexp])
            (MONAD REG_ALLOC_TAG_TYPE REG_ALLOC_STATE_EXN_TYPE (node_tag_sub n))
            (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
              p) := by replayed

/- HOL4: ∀x env.
    nsLookup env.v (Short «node_tag») = SOME init_node_tag ⇒
    EvalM ro env st (App Alength [Var (Short «node_tag»)]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE node_tag_length)
      (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
         init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem node_tag_length_thm {δ ffi : Type} [Nonempty δ] [Nonempty ffi] (init_node_tag : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : δ) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "node_tag"))) = some init_node_tag →
      EvalM ro env st (App Alength [Ident («namespace».Short (implode (lit "node_tag")))])
        (MONAD NUM REG_ALLOC_STATE_EXN_TYPE node_tag_length)
        (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
            init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
          p) := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE NUM NUM)) --> SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE a NUM)) -->
   SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE a NUM))) moves_to_sp moves_to_sp_v -/
theorem moves_to_sp_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE a (PAIR_TYPE NUM NUM)))
      (Arrow (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE a NUM))) (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE a NUM)))) moves_to_sp
      moves_to_sp_v := by replayed

/- HOL4:  [....]
EvalM ro env st (App Aupdate [Var (Short «move_related»); nexp; xexp])
    (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_move_related n x))
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem move_related_update_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_move_related : v) (nexp : exp) (n : Nat) (xexp : exp) (x : Prop) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "move_related"))) = some init_move_related →
        Eval env nexp (NUM n) →
          Eval env xexp (BOOL x) →
            EvalM ro env st (App Aupdate [Ident («namespace».Short (implode (lit "move_related"))), nexp, xexp])
              (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_move_related n x))
              (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                  init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
                p) := by replayed

/- HOL4:  [..]
Eval env nexp (NUM n) ⇒
  EvalM ro env st (App Asub [Var (Short «move_related»); nexp])
    (MONAD BOOL REG_ALLOC_STATE_EXN_TYPE (move_related_sub n))
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem move_related_sub_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_move_related : v) (nexp : exp) (n : Nat) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "move_related"))) = some init_move_related →
        Eval env nexp (NUM n) →
          EvalM ro env st (App Asub [Ident («namespace».Short (implode (lit "move_related"))), nexp])
            (MONAD BOOL REG_ALLOC_STATE_EXN_TYPE (move_related_sub n))
            (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
              p) := by replayed

/- HOL4: ∀x env.
    nsLookup env.v (Short «move_related») = SOME init_move_related ⇒
    EvalM ro env st (App Alength [Var (Short «move_related»)]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE move_related_length)
      (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
         init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem move_related_length_thm {δ ffi : Type} [Nonempty δ] [Nonempty ffi] (init_move_related : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : δ) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "move_related"))) = some init_move_related →
      EvalM ro env st (App Alength [Ident («namespace».Short (implode (lit "move_related")))])
        (MONAD NUM REG_ALLOC_STATE_EXN_TYPE move_related_length)
        (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
            init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
          p) := by replayed

/- HOL4: (REG_ALLOC_CLASH_TREE_TYPE --> PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM)) mk_bij mk_bij_v -/
theorem mk_bij_v_thm :
    Arrow REG_ALLOC_CLASH_TREE_TYPE (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM)) mk_bij
      mk_bij_v := by replayed

/- HOL4: (REG_ALLOC_CLASH_TREE_TYPE --> PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM) -->
   PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM)) mk_bij_aux mk_bij_aux_v -/
theorem mk_bij_aux_v_thm :
    Arrow REG_ALLOC_CLASH_TREE_TYPE
      (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM))
        (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM)))
      mk_bij_aux mk_bij_aux_v := by replayed

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM) -->
   PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM)) list_remap list_remap_v -/
theorem list_remap_v_thm :
    Arrow (LIST_TYPE NUM)
      (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM))
        (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM)))
      list_remap list_remap_v := by replayed

/- HOL4: (NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) --> REG_ALLOC_CLASH_TREE_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM NUM) --> ML_MONADBASE_EXC_TYPE (SPTREE_SPT_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE)
    linear_scan_reg_alloc linear_scan_reg_alloc_v -/
theorem linear_scan_reg_alloc_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))
        (Arrow REG_ALLOC_CLASH_TREE_TYPE
          (Arrow (LIST_TYPE (PAIR_TYPE NUM NUM)) (ML_MONADBASE_EXC_TYPE (SPTREE_SPT_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE))))
      linear_scan_reg_alloc linear_scan_reg_alloc_v := by replayed

/- HOL4: (NUM --> NUM --> LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE) linear_reg_alloc_pass2_initial_state
    linear_reg_alloc_pass2_initial_state_v -/
theorem linear_reg_alloc_pass2_initial_state_v_thm :
    Arrow NUM (Arrow NUM LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE) linear_reg_alloc_pass2_initial_state
      linear_reg_alloc_pass2_initial_state_v := by replayed

/- HOL4: (NUM --> LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE) linear_reg_alloc_pass1_initial_state
    linear_reg_alloc_pass1_initial_state_v -/
theorem linear_reg_alloc_pass1_initial_state_v_thm :
    Arrow NUM LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE linear_reg_alloc_pass1_initial_state
      linear_reg_alloc_pass1_initial_state_v := by replayed

/- HOL4: (NUM --> BOOL) is_stack_var is_stack_var_v -/
theorem is_stack_var_v_thm : Arrow NUM BOOL is_stack_var is_stack_var_v := by replayed

/- HOL4: (NUM --> BOOL) is_phy_var is_phy_var_v -/
theorem is_phy_var_v_thm : Arrow NUM BOOL is_phy_var is_phy_var_v := by replayed

/- HOL4: (NUM --> BOOL) is_phy_var is_phy_var_1_v -/
theorem is_phy_var_1_v_thm : Arrow NUM BOOL is_phy_var is_phy_var_1_v := by replayed

/- HOL4:  [....]
EvalM ro env st (App Aupdate [Var (Short «int_end»); nexp; xexp])
    (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_int_end n x))
    (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem int_end_update_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_int_end : v) (nexp : exp) (n : Nat) (xexp : exp) (x : Int) (ro : Prop) (st : linear_scan_hidden_state) (init_colors : v) (init_int_beg : v) (init_sorted_regs : v) (init_sorted_moves : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "int_end"))) = some init_int_end →
        Eval env nexp (NUM n) →
          Eval env xexp (INT x) →
            EvalM ro env st (App Aupdate [Ident («namespace».Short (implode (lit "int_end"))), nexp, xexp])
              (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_int_end n x))
              (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4:  [..]
Eval env nexp (NUM n) ⇒
  EvalM ro env st (App Asub [Var (Short «int_end»); nexp]) (MONAD INT REG_ALLOC_STATE_EXN_TYPE (int_end_sub n))
    (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem int_end_sub_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_int_end : v) (nexp : exp) (n : Nat) (ro : Prop) (st : linear_scan_hidden_state) (init_colors : v) (init_int_beg : v) (init_sorted_regs : v) (init_sorted_moves : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "int_end"))) = some init_int_end →
        Eval env nexp (NUM n) →
          EvalM ro env st (App Asub [Ident («namespace».Short (implode (lit "int_end"))), nexp])
            (MONAD INT REG_ALLOC_STATE_EXN_TYPE (int_end_sub n))
            (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4: ∀x env.
    nsLookup env.v (Short «int_end») = SOME init_int_end ⇒
    EvalM ro env st (App Alength [Var (Short «int_end»)]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE int_end_length)
      (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem int_end_length_thm {δ ffi : Type} [Nonempty δ] [Nonempty ffi] (init_int_end : v) (ro : Prop) (st : linear_scan_hidden_state) (init_colors : v) (init_int_beg : v) (init_sorted_regs : v) (init_sorted_moves : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : δ) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "int_end"))) = some init_int_end →
      EvalM ro env st (App Alength [Ident («namespace».Short (implode (lit "int_end")))])
        (MONAD NUM REG_ALLOC_STATE_EXN_TYPE int_end_length)
        (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4:  [....]
EvalM ro env st (App Aupdate [Var (Short «int_beg»); nexp; xexp])
    (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_int_beg n x))
    (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem int_beg_update_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_int_beg : v) (nexp : exp) (n : Nat) (xexp : exp) (x : Int) (ro : Prop) (st : linear_scan_hidden_state) (init_colors : v) (init_int_end : v) (init_sorted_regs : v) (init_sorted_moves : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "int_beg"))) = some init_int_beg →
        Eval env nexp (NUM n) →
          Eval env xexp (INT x) →
            EvalM ro env st (App Aupdate [Ident («namespace».Short (implode (lit "int_beg"))), nexp, xexp])
              (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_int_beg n x))
              (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4:  [..]
Eval env nexp (NUM n) ⇒
  EvalM ro env st (App Asub [Var (Short «int_beg»); nexp]) (MONAD INT REG_ALLOC_STATE_EXN_TYPE (int_beg_sub n))
    (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem int_beg_sub_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_int_beg : v) (nexp : exp) (n : Nat) (ro : Prop) (st : linear_scan_hidden_state) (init_colors : v) (init_int_end : v) (init_sorted_regs : v) (init_sorted_moves : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "int_beg"))) = some init_int_beg →
        Eval env nexp (NUM n) →
          EvalM ro env st (App Asub [Ident («namespace».Short (implode (lit "int_beg"))), nexp])
            (MONAD INT REG_ALLOC_STATE_EXN_TYPE (int_beg_sub n))
            (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4: ∀x env.
    nsLookup env.v (Short «int_beg») = SOME init_int_beg ⇒
    EvalM ro env st (App Alength [Var (Short «int_beg»)]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE int_beg_length)
      (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem int_beg_length_thm {δ ffi : Type} [Nonempty δ] [Nonempty ffi] (init_int_beg : v) (ro : Prop) (st : linear_scan_hidden_state) (init_colors : v) (init_int_end : v) (init_sorted_regs : v) (init_sorted_moves : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : δ) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "int_beg"))) = some init_int_beg →
      EvalM ro env st (App Alength [Ident («namespace».Short (implode (lit "int_beg")))])
        (MONAD NUM REG_ALLOC_STATE_EXN_TYPE int_beg_length)
        (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4: nsLookup env.v (Short «unavail_moves_wl») = SOME init_unavail_moves_wl ⇒
  EvalM ro env st (App Opderef [Var (Short «unavail_moves_wl»)])
    (MONAD (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) REG_ALLOC_STATE_EXN_TYPE get_unavail_moves_wl)
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem get_unavail_moves_wl_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_unavail_moves_wl : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "unavail_moves_wl"))) =
        some init_unavail_moves_wl →
      EvalM ro env st (App Opderef [Ident («namespace».Short (implode (lit "unavail_moves_wl")))])
        (MONAD (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) REG_ALLOC_STATE_EXN_TYPE get_unavail_moves_wl)
        (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
            init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
          p) := by replayed

/- HOL4: nsLookup env.v (Short «stack») = SOME init_stack ⇒
  EvalM ro env st (App Opderef [Var (Short «stack»)]) (MONAD (LIST_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE get_stack)
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem get_stack_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_stack : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "stack"))) = some init_stack →
      EvalM ro env st (App Opderef [Ident («namespace».Short (implode (lit "stack")))])
        (MONAD (LIST_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE get_stack)
        (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
            init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
          p) := by replayed

/- HOL4: nsLookup env.v (Short «spill_wl») = SOME init_spill_wl ⇒
  EvalM ro env st (App Opderef [Var (Short «spill_wl»)]) (MONAD (LIST_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE get_spill_wl)
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem get_spill_wl_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_spill_wl : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "spill_wl"))) = some init_spill_wl →
      EvalM ro env st (App Opderef [Ident («namespace».Short (implode (lit "spill_wl")))])
        (MONAD (LIST_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE get_spill_wl)
        (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
            init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
          p) := by replayed

/- HOL4: nsLookup env.v (Short «simp_wl») = SOME init_simp_wl ⇒
  EvalM ro env st (App Opderef [Var (Short «simp_wl»)]) (MONAD (LIST_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE get_simp_wl)
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem get_simp_wl_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_simp_wl : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "simp_wl"))) = some init_simp_wl →
      EvalM ro env st (App Opderef [Ident («namespace».Short (implode (lit "simp_wl")))])
        (MONAD (LIST_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE get_simp_wl)
        (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
            init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
          p) := by replayed

/- HOL4: (REG_ALLOC_CLASH_TREE_TYPE --> LINEAR_SCAN_LIVE_TREE_TYPE) get_live_tree get_live_tree_v -/
theorem get_live_tree_v_thm :
    Arrow REG_ALLOC_CLASH_TREE_TYPE LINEAR_SCAN_LIVE_TREE_TYPE get_live_tree get_live_tree_v := by replayed

/- HOL4: (LINEAR_SCAN_LIVE_TREE_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) get_live_backward
    get_live_backward_v -/
theorem get_live_backward_v_thm :
    Arrow LINEAR_SCAN_LIVE_TREE_TYPE (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) get_live_backward
      get_live_backward_v := by replayed

/- HOL4: (LINEAR_SCAN_LIVE_TREE_TYPE --> INT --> SPTREE_SPT_TYPE INT --> SPTREE_SPT_TYPE INT -->
   PAIR_TYPE INT (PAIR_TYPE (SPTREE_SPT_TYPE INT) (SPTREE_SPT_TYPE INT))) get_intervals get_intervals_v -/
theorem get_intervals_v_thm :
    Arrow LINEAR_SCAN_LIVE_TREE_TYPE
      (Arrow INT
        (Arrow (SPTREE_SPT_TYPE INT)
          (Arrow (SPTREE_SPT_TYPE INT) (PAIR_TYPE INT (PAIR_TYPE (SPTREE_SPT_TYPE INT) (SPTREE_SPT_TYPE INT))))))
      get_intervals get_intervals_v := by replayed

/- HOL4: nsLookup env.v (Short «freeze_wl») = SOME init_freeze_wl ⇒
  EvalM ro env st (App Opderef [Var (Short «freeze_wl»)]) (MONAD (LIST_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE get_freeze_wl)
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem get_freeze_wl_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_freeze_wl : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "freeze_wl"))) = some init_freeze_wl →
      EvalM ro env st (App Opderef [Ident («namespace».Short (implode (lit "freeze_wl")))])
        (MONAD (LIST_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE get_freeze_wl)
        (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
            init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
          p) := by replayed

/- HOL4: nsLookup env.v (Short «dim») = SOME init_dim ⇒
  EvalM ro env st (App Opderef [Var (Short «dim»)]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE get_dim)
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem get_dim_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_dim : v) (ro : Prop) (st : ra_state) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "dim"))) = some init_dim →
      EvalM ro env st (App Opderef [Ident («namespace».Short (implode (lit "dim")))])
        (MONAD NUM REG_ALLOC_STATE_EXN_TYPE get_dim)
        (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
            init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
          p) := by replayed

/- HOL4: nsLookup env.v (Short «avail_moves_wl») = SOME init_avail_moves_wl ⇒
  EvalM ro env st (App Opderef [Var (Short «avail_moves_wl»)])
    (MONAD (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) REG_ALLOC_STATE_EXN_TYPE get_avail_moves_wl)
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem get_avail_moves_wl_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_avail_moves_wl : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "avail_moves_wl"))) = some init_avail_moves_wl →
      EvalM ro env st (App Opderef [Ident («namespace».Short (implode (lit "avail_moves_wl")))])
        (MONAD (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) REG_ALLOC_STATE_EXN_TYPE get_avail_moves_wl)
        (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
            init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
          p) := by replayed

/- HOL4: ((b --> a --> b) --> b --> LIST_TYPE a --> b) FOLDL foldl_1_v -/
theorem foldl_1_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (Arrow b (Arrow a b)) (Arrow b (Arrow (LIST_TYPE a) b)) FOLDL foldl_1_v := by replayed

/- HOL4: ((NUM --> b --> a --> a) --> NUM --> a --> SPTREE_SPT_TYPE b --> a) foldi foldi_v -/
theorem foldi_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (Arrow NUM (Arrow b (Arrow a a))) (Arrow NUM (Arrow a (Arrow (SPTREE_SPT_TYPE b) a))) foldi foldi_v := by replayed

/- HOL4: (LINEAR_SCAN_LIVE_TREE_TYPE --> LINEAR_SCAN_LIVE_TREE_TYPE) fix_domination fix_domination_v -/
theorem fix_domination_v_thm :
    Arrow LINEAR_SCAN_LIVE_TREE_TYPE LINEAR_SCAN_LIVE_TREE_TYPE fix_domination fix_domination_v := by replayed

/- HOL4: (LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE -->
   PAIR_TYPE LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE (OPTION_TYPE NUM)) find_color find_color_v -/
theorem find_color_v_thm :
    Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE
      (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (PAIR_TYPE LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE (OPTION_TYPE NUM))) find_color
      find_color_v := by replayed

/- HOL4: (LIST_TYPE NUM --> SPTREE_SPT_TYPE UNIT_TYPE --> OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE NUM))) find_color_in_list
    find_color_in_list_v -/
theorem find_color_in_list_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE NUM))))
      find_color_in_list find_color_in_list_v := by replayed

/- HOL4: (LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE -->
   PAIR_TYPE LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE (OPTION_TYPE NUM)) find_color_in_colornum find_color_in_colornum_v -/
theorem find_color_in_colornum_v_thm :
    Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE
      (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (PAIR_TYPE LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE (OPTION_TYPE NUM)))
      find_color_in_colornum find_color_in_colornum_v := by replayed

/- HOL4: (LINEAR_SCAN_BIJECTION_STATE_TYPE --> NUM --> LINEAR_SCAN_BIJECTION_STATE_TYPE) find_bijection_step
    find_bijection_step_v -/
theorem find_bijection_step_v_thm :
    Arrow LINEAR_SCAN_BIJECTION_STATE_TYPE (Arrow NUM LINEAR_SCAN_BIJECTION_STATE_TYPE) find_bijection_step
      find_bijection_step_v := by replayed

/- HOL4: LINEAR_SCAN_BIJECTION_STATE_TYPE find_bijection_init find_bijection_init_v -/
theorem find_bijection_init_v_thm :
    LINEAR_SCAN_BIJECTION_STATE_TYPE find_bijection_init find_bijection_init_v := by replayed

/- HOL4: (LINEAR_SCAN_BIJECTION_STATE_TYPE --> REG_ALLOC_CLASH_TREE_TYPE --> LINEAR_SCAN_BIJECTION_STATE_TYPE)
    find_bijection_clash_tree find_bijection_clash_tree_v -/
theorem find_bijection_clash_tree_v_thm :
    Arrow LINEAR_SCAN_BIJECTION_STATE_TYPE (Arrow REG_ALLOC_CLASH_TREE_TYPE LINEAR_SCAN_BIJECTION_STATE_TYPE)
      find_bijection_clash_tree find_bijection_clash_tree_v := by replayed

/- HOL4: (REG_ALLOC_TAG_TYPE --> NUM) extract_tag extract_tag_v -/
theorem extract_tag_v_thm : Arrow REG_ALLOC_TAG_TYPE NUM extract_tag extract_tag_v := by replayed

/- HOL4: ∀a H.
    lookup_cons $var$(%%reg_alloc%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
    EvalM ro env st (Raise (Con (SOME $var$(%%reg_alloc%%state_exn%%Subscript%%)) []))
      (MONAD a REG_ALLOC_STATE_EXN_TYPE raise_Subscript) H -/
theorem EvalM_raise_Subscript {α δ : Type} [Nonempty α] [Nonempty δ] («%%reg_alloc%%state_exn%%Subscript%%» : «namespace».id mlstring mlstring) (env : sem_env v) (ro : Prop) (st : ra_state) (a : α → v → Prop) (H : (ra_state → (heap_part → Prop) → Prop) ×
  (δ → fmap mlstring ffi) ×
    List (List mlstring × (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → ffi → Option (ffi_result ffi)))) :
    lookup_cons «%%reg_alloc%%state_exn%%Subscript%%» env = some (0, ExnStamp 3) →
      EvalM ro env st (Raise (Con (some «%%reg_alloc%%state_exn%%Subscript%%») []))
        (MONAD a REG_ALLOC_STATE_EXN_TYPE raise_Subscript) H := by replayed

/- HOL4: ∀e1 _expr1 a H.
    lookup_cons $var$(%%reg_alloc%%state_exn%%Fail%%) env = SOME (1,ExnStamp 15) ⇒
    Eval env _expr1 (LIST_TYPE CHAR e1) ⇒
    EvalM ro env st (Raise (Con (SOME $var$(%%reg_alloc%%state_exn%%Fail%%)) [_expr1]))
      (MONAD a REG_ALLOC_STATE_EXN_TYPE (raise_Fail e1)) H -/
theorem EvalM_raise_Fail {α δ : Type} [Nonempty α] [Nonempty δ] («%%reg_alloc%%state_exn%%Fail%%» : «namespace».id mlstring mlstring) (env : sem_env v) (ro : Prop) (st : ra_state) (e1 : List char) (_expr1 : exp) (a : α → v → Prop) (H : (ra_state → (heap_part → Prop) → Prop) ×
  (δ → fmap mlstring ffi) ×
    List (List mlstring × (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → ffi → Option (ffi_result ffi)))) :
    lookup_cons «%%reg_alloc%%state_exn%%Fail%%» env = some (1, ExnStamp 15) →
      Eval env _expr1 (LIST_TYPE CHAR e1) →
        EvalM ro env st (Raise (Con (some «%%reg_alloc%%state_exn%%Fail%%») [_expr1]))
          (MONAD a REG_ALLOC_STATE_EXN_TYPE (raise_Fail e1)) H := by replayed

/- HOL4: ∀bind_names a H.
    ALL_DISTINCT bind_names ⇒
    bind_names = [] ⇒
    lookup_cons $var$(%%reg_alloc%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
    (a1 ⇒ EvalM ro env st exp1 (MONAD a REG_ALLOC_STATE_EXN_TYPE x1) H) ⇒
    (∀st'. a2 st' ⇒ EvalM ro (write_list [] [] env) st' exp2 (MONAD a REG_ALLOC_STATE_EXN_TYPE (λstate. x2 state)) H) ⇒
    (∀st'. a1 ∧ (CONTAINER (x1 st = (M_failure Subscript,st')) ⇒ a2 st')) ⇒
    EvalM ro env st (Handle exp1 [(Pcon (SOME $var$(%%reg_alloc%%state_exn%%Subscript%%)) [],exp2)])
      (MONAD a REG_ALLOC_STATE_EXN_TYPE (handle_Subscript x1 x2)) H -/
theorem EvalM_handle_Subscript {α δ : Type} [Nonempty α] [Nonempty δ] («%%reg_alloc%%state_exn%%Subscript%%» : «namespace».id mlstring mlstring) (env : sem_env v) (a1 : Prop) (ro : Prop) (st : ra_state) (exp1 : exp) (x1 : ra_state → exc α state_exn × ra_state) (a2 : ra_state → Prop) (exp2 : exp) (x2 : ra_state → exc α state_exn × ra_state) (bind_names : List mlstring) (a : α → v → Prop) (H : (ra_state → (heap_part → Prop) → Prop) ×
  (δ → fmap mlstring ffi) ×
    List (List mlstring × (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → ffi → Option (ffi_result ffi)))) :
    ALL_DISTINCT bind_names →
      bind_names = [] →
        lookup_cons «%%reg_alloc%%state_exn%%Subscript%%» env = some (0, ExnStamp 3) →
          (a1 → EvalM ro env st exp1 (MONAD a REG_ALLOC_STATE_EXN_TYPE x1) H) →
            (∀ (st' : ra_state),
                a2 st' →
                  EvalM ro (write_list [] [] env) st' exp2 (MONAD a REG_ALLOC_STATE_EXN_TYPE fun state => x2 state) H) →
              (∀ (st' : ra_state), a1 ∧ (CONTAINER (x1 st = (M_failure Subscript, st')) → a2 st')) →
                EvalM ro env st (Handle exp1 [(Pcon (some «%%reg_alloc%%state_exn%%Subscript%%») [], exp2)])
                  (MONAD a REG_ALLOC_STATE_EXN_TYPE (handle_Subscript x1 x2)) H := by replayed

/- HOL4: ∀bind_names a H.
    ALL_DISTINCT bind_names ⇒
    LENGTH bind_names = 1 ⇒
    lookup_cons $var$(%%reg_alloc%%state_exn%%Fail%%) env = SOME (1,ExnStamp 15) ⇒
    (a1 ⇒ EvalM ro env st exp1 (MONAD a REG_ALLOC_STATE_EXN_TYPE x1) H) ⇒
    (∀st' e1 v1.
       LIST_TYPE CHAR e1 v1 ⇒
       a2 st' e1 ⇒
       EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a REG_ALLOC_STATE_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
    (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1),st')) ⇒ a2 st' e1)) ⇒
    EvalM ro env st
      (Handle exp1 [(Pcon (SOME $var$(%%reg_alloc%%state_exn%%Fail%%)) (MAP (λx. Pvar x) bind_names),exp2)])
      (MONAD a REG_ALLOC_STATE_EXN_TYPE (handle_Fail x1 x2)) H -/
theorem EvalM_handle_Fail {α δ : Type} [Nonempty α] [Nonempty δ] («%%reg_alloc%%state_exn%%Fail%%» : «namespace».id mlstring mlstring) (env : sem_env v) (a1 : Prop) (ro : Prop) (st : ra_state) (exp1 : exp) (x1 : ra_state → exc α state_exn × ra_state) (a2 : ra_state → List char → Prop) (exp2 : exp) (x2 : List char → ra_state → exc α state_exn × ra_state) (bind_names : List mlstring) (a : α → v → Prop) (H : (ra_state → (heap_part → Prop) → Prop) ×
  (δ → fmap mlstring ffi) ×
    List (List mlstring × (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → ffi → Option (ffi_result ffi)))) :
    ALL_DISTINCT bind_names →
      LENGTH bind_names = 1 →
        lookup_cons «%%reg_alloc%%state_exn%%Fail%%» env = some (1, ExnStamp 15) →
          (a1 → EvalM ro env st exp1 (MONAD a REG_ALLOC_STATE_EXN_TYPE x1) H) →
            (∀ (st' : ra_state) (e1 : List char) (v1 : v),
                LIST_TYPE CHAR e1 v1 →
                  a2 st' e1 →
                    EvalM ro (write_list bind_names [v1] env) st' exp2
                      (MONAD a REG_ALLOC_STATE_EXN_TYPE fun state => x2 e1 state) H) →
              (∀ (st' : ra_state) (e1 : List char), a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1), st')) → a2 st' e1)) →
                EvalM ro env st
                  (Handle exp1 [(Pcon (some «%%reg_alloc%%state_exn%%Fail%%») (MAP (fun x => Pvar x) bind_names), exp2)])
                  (MONAD a REG_ALLOC_STATE_EXN_TYPE (handle_Fail x1 x2)) H := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a) delete delete_1_v -/
theorem delete_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (SPTREE_SPT_TYPE a) (SPTREE_SPT_TYPE a)) delete delete_1_v := by replayed

/- HOL4:  [....]
EvalM ro env st (App Aupdate [Var (Short «degrees»); nexp; xexp])
    (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_degrees n x))
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem degrees_update_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_degrees : v) (nexp : exp) (n : Nat) (xexp : exp) (x : Nat) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "degrees"))) = some init_degrees →
        Eval env nexp (NUM n) →
          Eval env xexp (NUM x) →
            EvalM ro env st (App Aupdate [Ident («namespace».Short (implode (lit "degrees"))), nexp, xexp])
              (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_degrees n x))
              (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                  init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
                p) := by replayed

/- HOL4:  [..]
Eval env nexp (NUM n) ⇒
  EvalM ro env st (App Asub [Var (Short «degrees»); nexp]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE (degrees_sub n))
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem degrees_sub_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_degrees : v) (nexp : exp) (n : Nat) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "degrees"))) = some init_degrees →
        Eval env nexp (NUM n) →
          EvalM ro env st (App Asub [Ident («namespace».Short (implode (lit "degrees"))), nexp])
            (MONAD NUM REG_ALLOC_STATE_EXN_TYPE (degrees_sub n))
            (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
              p) := by replayed

/- HOL4: ∀x env.
    nsLookup env.v (Short «degrees») = SOME init_degrees ⇒
    EvalM ro env st (App Alength [Var (Short «degrees»)]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE degrees_length)
      (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
         init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem degrees_length_thm {δ ffi : Type} [Nonempty δ] [Nonempty ffi] (init_degrees : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : δ) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "degrees"))) = some init_degrees →
      EvalM ro env st (App Alength [Ident («namespace».Short (implode (lit "degrees")))])
        (MONAD NUM REG_ALLOC_STATE_EXN_TYPE degrees_length)
        (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
            init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
          p) := by replayed

/- HOL4:  [....]
EvalM ro env st (App Aupdate [Var (Short «colors»); nexp; xexp])
    (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_colors n x))
    (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem colors_update_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_colors : v) (nexp : exp) (n : Nat) (xexp : exp) (x : Nat) (ro : Prop) (st : linear_scan_hidden_state) (init_int_beg : v) (init_int_end : v) (init_sorted_regs : v) (init_sorted_moves : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "colors"))) = some init_colors →
        Eval env nexp (NUM n) →
          Eval env xexp (NUM x) →
            EvalM ro env st (App Aupdate [Ident («namespace».Short (implode (lit "colors"))), nexp, xexp])
              (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_colors n x))
              (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4:  [..]
Eval env nexp (NUM n) ⇒
  EvalM ro env st (App Asub [Var (Short «colors»); nexp]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE (colors_sub n))
    (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem colors_sub_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_colors : v) (nexp : exp) (n : Nat) (ro : Prop) (st : linear_scan_hidden_state) (init_int_beg : v) (init_int_end : v) (init_sorted_regs : v) (init_sorted_moves : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "colors"))) = some init_colors →
        Eval env nexp (NUM n) →
          EvalM ro env st (App Asub [Ident («namespace».Short (implode (lit "colors"))), nexp])
            (MONAD NUM REG_ALLOC_STATE_EXN_TYPE (colors_sub n))
            (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4: ∀x env.
    nsLookup env.v (Short «colors») = SOME init_colors ⇒
    EvalM ro env st (App Alength [Var (Short «colors»)]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE colors_length)
      (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem colors_length_thm {δ ffi : Type} [Nonempty δ] [Nonempty ffi] (init_colors : v) (ro : Prop) (st : linear_scan_hidden_state) (init_int_beg : v) (init_int_end : v) (init_sorted_regs : v) (init_sorted_moves : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : δ) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "colors"))) = some init_colors →
      EvalM ro env st (App Alength [Ident («namespace».Short (implode (lit "colors")))])
        (MONAD NUM REG_ALLOC_STATE_EXN_TYPE colors_length)
        (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4:  [....]
EvalM ro env st (App Aupdate [Var (Short «coalesced»); nexp; xexp])
    (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_coalesced n x))
    (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
       init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem coalesced_update_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_coalesced : v) (nexp : exp) (n : Nat) (xexp : exp) (x : Nat) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "coalesced"))) = some init_coalesced →
        Eval env nexp (NUM n) →
          Eval env xexp (NUM x) →
            EvalM ro env st (App Aupdate [Ident («namespace».Short (implode (lit "coalesced"))), nexp, xexp])
              (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_coalesced n x))
              (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                  init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
                p) := by replayed

end reg_allocProg
