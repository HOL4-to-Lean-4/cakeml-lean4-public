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

/- HOL4: ((NUM --> NUM) --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) update_move update_move_v -/
theorem update_move_v_thm :
    Arrow (Arrow NUM NUM) (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) update_move
      update_move_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a) union union_1_v -/
theorem union_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE a) (Arrow (SPTREE_SPT_TYPE a) (SPTREE_SPT_TYPE a)) union union_1_v := by replayed

/- HOL4: (a --> NUM --> NUM --> SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE a NUM)) --> SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE a NUM)))
    undir_move_insert undir_move_insert_v -/
theorem undir_move_insert_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a
      (Arrow NUM
        (Arrow NUM
          (Arrow (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE a NUM))) (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE a NUM))))))
      undir_move_insert undir_move_insert_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM --> NUM) unbound_colour unbound_colour_v -/
theorem unbound_colour_v_thm : Arrow NUM (Arrow (LIST_TYPE NUM) NUM) unbound_colour unbound_colour_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE a --> LIST_TYPE (PAIR_TYPE NUM a)) toAList toalist_v -/
theorem toalist_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE a) (LIST_TYPE (PAIR_TYPE NUM a)) toAList toalist_v := by replayed

/- HOL4: (REG_ALLOC_TAG_TYPE --> NUM) tag_col tag_col_v -/
theorem tag_col_v_thm : Arrow REG_ALLOC_TAG_TYPE NUM tag_col tag_col_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE NUM --> NUM --> NUM) sp_default sp_default_v -/
theorem sp_default_v_thm : Arrow (SPTREE_SPT_TYPE NUM) (Arrow NUM NUM) sp_default sp_default_v := by replayed

/- HOL4:  [....]
EvalM ro env st (App Aupdate [Var (Short «sorted_regs»); nexp; xexp])
    (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_sorted_regs n x))
    (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem sorted_regs_update_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_sorted_regs : v) (nexp : exp) (n : Nat) (xexp : exp) (x : Nat) (ro : Prop) (st : linear_scan_hidden_state) (init_colors : v) (init_int_beg : v) (init_int_end : v) (init_sorted_moves : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "sorted_regs"))) = some init_sorted_regs →
        Eval env nexp (NUM n) →
          Eval env xexp (NUM x) →
            EvalM ro env st (App Aupdate [Ident («namespace».Short (implode (lit "sorted_regs"))), nexp, xexp])
              (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_sorted_regs n x))
              (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4:  [..]
Eval env nexp (NUM n) ⇒
  EvalM ro env st (App Asub [Var (Short «sorted_regs»); nexp]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE (sorted_regs_sub n))
    (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem sorted_regs_sub_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_sorted_regs : v) (nexp : exp) (n : Nat) (ro : Prop) (st : linear_scan_hidden_state) (init_colors : v) (init_int_beg : v) (init_int_end : v) (init_sorted_moves : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "sorted_regs"))) = some init_sorted_regs →
        Eval env nexp (NUM n) →
          EvalM ro env st (App Asub [Ident («namespace».Short (implode (lit "sorted_regs"))), nexp])
            (MONAD NUM REG_ALLOC_STATE_EXN_TYPE (sorted_regs_sub n))
            (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4: ∀x env.
    nsLookup env.v (Short «sorted_regs») = SOME init_sorted_regs ⇒
    EvalM ro env st (App Alength [Var (Short «sorted_regs»)]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE sorted_regs_length)
      (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem sorted_regs_length_thm {δ ffi : Type} [Nonempty δ] [Nonempty ffi] (init_sorted_regs : v) (ro : Prop) (st : linear_scan_hidden_state) (init_colors : v) (init_int_beg : v) (init_int_end : v) (init_sorted_moves : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : δ) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "sorted_regs"))) = some init_sorted_regs →
      EvalM ro env st (App Alength [Ident («namespace».Short (implode (lit "sorted_regs")))])
        (MONAD NUM REG_ALLOC_STATE_EXN_TYPE sorted_regs_length)
        (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4:  [....]
EvalM ro env st (App Aupdate [Var (Short «sorted_moves»); nexp; xexp])
    (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_sorted_moves n x))
    (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem sorted_moves_update_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_sorted_moves : v) (nexp : exp) (n : Nat) (xexp : exp) (x : Nat × Nat × Nat) (ro : Prop) (st : linear_scan_hidden_state) (init_colors : v) (init_int_beg : v) (init_int_end : v) (init_sorted_regs : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "sorted_moves"))) = some init_sorted_moves →
        Eval env nexp (NUM n) →
          Eval env xexp (PAIR_TYPE NUM (PAIR_TYPE NUM NUM) x) →
            EvalM ro env st (App Aupdate [Ident («namespace».Short (implode (lit "sorted_moves"))), nexp, xexp])
              (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (update_sorted_moves n x))
              (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4:  [..]
Eval env nexp (NUM n) ⇒
  EvalM ro env st (App Asub [Var (Short «sorted_moves»); nexp])
    (MONAD (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) REG_ALLOC_STATE_EXN_TYPE (sorted_moves_sub n))
    (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem sorted_moves_sub_thm {ffi : Type} [Nonempty ffi] (env : sem_env v) (init_sorted_moves : v) (nexp : exp) (n : Nat) (ro : Prop) (st : linear_scan_hidden_state) (init_colors : v) (init_int_beg : v) (init_int_end : v) (init_sorted_regs : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    lookup_cons («namespace».Short (implode (lit "Subscript"))) env = some (0, ExnStamp 3) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "sorted_moves"))) = some init_sorted_moves →
        Eval env nexp (NUM n) →
          EvalM ro env st (App Asub [Ident («namespace».Short (implode (lit "sorted_moves"))), nexp])
            (MONAD (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) REG_ALLOC_STATE_EXN_TYPE (sorted_moves_sub n))
            (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4: ∀x env.
    nsLookup env.v (Short «sorted_moves») = SOME init_sorted_moves ⇒
    EvalM ro env st (App Alength [Var (Short «sorted_moves»)]) (MONAD NUM REG_ALLOC_STATE_EXN_TYPE sorted_moves_length)
      (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves,p) -/
theorem sorted_moves_length_thm {δ ffi : Type} [Nonempty δ] [Nonempty ffi] (init_sorted_moves : v) (ro : Prop) (st : linear_scan_hidden_state) (init_colors : v) (init_int_beg : v) (init_int_end : v) (init_sorted_regs : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : δ) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "sorted_moves"))) = some init_sorted_moves →
      EvalM ro env st (App Alength [Ident («namespace».Short (implode (lit "sorted_moves")))])
        (MONAD NUM REG_ALLOC_STATE_EXN_TYPE sorted_moves_length)
        (LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves, p) := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM --> BOOL) sorted_mem sorted_mem_v -/
theorem sorted_mem_v_thm : Arrow NUM (Arrow (LIST_TYPE NUM) BOOL) sorted_mem sorted_mem_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM --> LIST_TYPE NUM --> LIST_TYPE NUM) sorted_insert sorted_insert_v -/
theorem sorted_insert_v_thm :
    Arrow NUM (Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM))) sorted_insert sorted_insert_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM a) --> LIST_TYPE (PAIR_TYPE NUM a)) sort_moves sort_moves_v -/
theorem sort_moves_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE NUM a)) (LIST_TYPE (PAIR_TYPE NUM a)) sort_moves sort_moves_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM a) --> LIST_TYPE (PAIR_TYPE NUM a) --> LIST_TYPE (PAIR_TYPE NUM a)) smerge smerge_v -/
theorem smerge_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE NUM a)) (Arrow (LIST_TYPE (PAIR_TYPE NUM a)) (LIST_TYPE (PAIR_TYPE NUM a))) smerge
      smerge_v := by replayed

/- HOL4: (REG_ALLOC_CLASH_TREE_TYPE --> INT) size_of_clash_tree size_of_clash_tree_v -/
theorem size_of_clash_tree_v_thm :
    Arrow REG_ALLOC_CLASH_TREE_TYPE INT size_of_clash_tree size_of_clash_tree_v := by replayed

/- HOL4: ∀x exp env.
    nsLookup env.v (Short «unavail_moves_wl») = SOME init_unavail_moves_wl ⇒
    CONTAINER T ⇒
    Eval env exp (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x) ⇒
    EvalM ro env st (App Opassign [Var (Short «unavail_moves_wl»); exp])
      (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_unavail_moves_wl x))
      (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
         init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem set_unavail_moves_wl_thm {ffi : Type} [Nonempty ffi] (init_unavail_moves_wl : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : List (Nat × Nat × Nat)) (exp : ast.exp) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "unavail_moves_wl"))) =
        some init_unavail_moves_wl →
      CONTAINER True →
        Eval env exp (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x) →
          EvalM ro env st (App Opassign [Ident («namespace».Short (implode (lit "unavail_moves_wl"))), exp])
            (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_unavail_moves_wl x))
            (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
              p) := by replayed

/- HOL4: ∀x exp env.
    nsLookup env.v (Short «stack») = SOME init_stack ⇒
    CONTAINER T ⇒
    Eval env exp (LIST_TYPE NUM x) ⇒
    EvalM ro env st (App Opassign [Var (Short «stack»); exp]) (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_stack x))
      (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
         init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem set_stack_thm {ffi : Type} [Nonempty ffi] (init_stack : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : List Nat) (exp : ast.exp) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "stack"))) = some init_stack →
      CONTAINER True →
        Eval env exp (LIST_TYPE NUM x) →
          EvalM ro env st (App Opassign [Ident («namespace».Short (implode (lit "stack"))), exp])
            (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_stack x))
            (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
              p) := by replayed

/- HOL4: ∀x exp env.
    nsLookup env.v (Short «spill_wl») = SOME init_spill_wl ⇒
    CONTAINER T ⇒
    Eval env exp (LIST_TYPE NUM x) ⇒
    EvalM ro env st (App Opassign [Var (Short «spill_wl»); exp])
      (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_spill_wl x))
      (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
         init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem set_spill_wl_thm {ffi : Type} [Nonempty ffi] (init_spill_wl : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : List Nat) (exp : ast.exp) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "spill_wl"))) = some init_spill_wl →
      CONTAINER True →
        Eval env exp (LIST_TYPE NUM x) →
          EvalM ro env st (App Opassign [Ident («namespace».Short (implode (lit "spill_wl"))), exp])
            (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_spill_wl x))
            (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
              p) := by replayed

/- HOL4: ∀x exp env.
    nsLookup env.v (Short «simp_wl») = SOME init_simp_wl ⇒
    CONTAINER T ⇒
    Eval env exp (LIST_TYPE NUM x) ⇒
    EvalM ro env st (App Opassign [Var (Short «simp_wl»); exp])
      (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_simp_wl x))
      (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
         init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem set_simp_wl_thm {ffi : Type} [Nonempty ffi] (init_simp_wl : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : List Nat) (exp : ast.exp) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "simp_wl"))) = some init_simp_wl →
      CONTAINER True →
        Eval env exp (LIST_TYPE NUM x) →
          EvalM ro env st (App Opassign [Ident («namespace».Short (implode (lit "simp_wl"))), exp])
            (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_simp_wl x))
            (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
              p) := by replayed

/- HOL4: ∀x exp env.
    nsLookup env.v (Short «freeze_wl») = SOME init_freeze_wl ⇒
    CONTAINER T ⇒
    Eval env exp (LIST_TYPE NUM x) ⇒
    EvalM ro env st (App Opassign [Var (Short «freeze_wl»); exp])
      (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_freeze_wl x))
      (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
         init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem set_freeze_wl_thm {ffi : Type} [Nonempty ffi] (init_freeze_wl : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : List Nat) (exp : ast.exp) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "freeze_wl"))) = some init_freeze_wl →
      CONTAINER True →
        Eval env exp (LIST_TYPE NUM x) →
          EvalM ro env st (App Opassign [Ident («namespace».Short (implode (lit "freeze_wl"))), exp])
            (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_freeze_wl x))
            (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
              p) := by replayed

/- HOL4: ∀x exp env.
    nsLookup env.v (Short «dim») = SOME init_dim ⇒
    CONTAINER T ⇒
    Eval env exp (NUM x) ⇒
    EvalM ro env st (App Opassign [Var (Short «dim»); exp]) (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_dim x))
      (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
         init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem set_dim_thm {ffi : Type} [Nonempty ffi] (init_dim : v) (ro : Prop) (st : ra_state) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : Nat) (exp : ast.exp) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "dim"))) = some init_dim →
      CONTAINER True →
        Eval env exp (NUM x) →
          EvalM ro env st (App Opassign [Ident («namespace».Short (implode (lit "dim"))), exp])
            (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_dim x))
            (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
              p) := by replayed

/- HOL4: ∀x exp env.
    nsLookup env.v (Short «avail_moves_wl») = SOME init_avail_moves_wl ⇒
    CONTAINER T ⇒
    Eval env exp (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x) ⇒
    EvalM ro env st (App Opassign [Var (Short «avail_moves_wl»); exp])
      (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_avail_moves_wl x))
      (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
         init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,p) -/
theorem set_avail_moves_wl_thm {ffi : Type} [Nonempty ffi] (init_avail_moves_wl : v) (ro : Prop) (st : ra_state) (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (x : List (Nat × Nat × Nat)) (exp : ast.exp) (env : sem_env v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "avail_moves_wl"))) = some init_avail_moves_wl →
      CONTAINER True →
        Eval env exp (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x) →
          EvalM ro env st (App Opassign [Ident («namespace».Short (implode (lit "avail_moves_wl"))), exp])
            (MONAD UNIT_TYPE REG_ALLOC_STATE_EXN_TYPE (set_avail_moves_wl x))
            (RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl
                init_stack init_adj_ls init_node_tag init_degrees init_coalesced init_move_related,
              p) := by replayed

/- HOL4: (NUM --> NUM --> NUM) safe_div safe_div_v -/
theorem safe_div_v_thm : Arrow NUM (Arrow NUM NUM) safe_div safe_div_v := by replayed

/- HOL4: (REG_ALLOC_CLASH_TREE_TYPE --> NUM --> LIST_TYPE (PAIR_TYPE NUM NUM) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) --> LIST_TYPE NUM --> SPTREE_SPT_TYPE NUM --> NUM -->
   ML_MONADBASE_EXC_TYPE (SPTREE_SPT_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE) run_linear_reg_alloc_intervals
    run_linear_reg_alloc_intervals_v -/
theorem run_linear_reg_alloc_intervals_v_thm :
    Arrow REG_ALLOC_CLASH_TREE_TYPE
      (Arrow NUM
        (Arrow (LIST_TYPE (PAIR_TYPE NUM NUM))
          (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))
            (Arrow (LIST_TYPE NUM)
              (Arrow (SPTREE_SPT_TYPE NUM)
                (Arrow NUM (ML_MONADBASE_EXC_TYPE (SPTREE_SPT_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE)))))))
      run_linear_reg_alloc_intervals run_linear_reg_alloc_intervals_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE NUM a)) --> SPTREE_SPT_TYPE (LIST_TYPE a)) resort_moves resort_moves_v -/
theorem resort_moves_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE (LIST_TYPE (PAIR_TYPE NUM a))) (SPTREE_SPT_TYPE (LIST_TYPE a)) resort_moves resort_moves_v := by replayed

/- HOL4: (REG_ALLOC_ALGORITHM_TYPE --> OPTION_TYPE (SPTREE_SPT_TYPE NUM) --> NUM -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) --> REG_ALLOC_CLASH_TREE_TYPE --> LIST_TYPE (PAIR_TYPE NUM NUM) -->
   SPTREE_SPT_TYPE UNIT_TYPE --> ML_MONADBASE_EXC_TYPE (SPTREE_SPT_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE) reg_alloc
    reg_alloc_v -/
theorem reg_alloc_v_thm :
    Arrow REG_ALLOC_ALGORITHM_TYPE
      (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE NUM))
        (Arrow NUM
          (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))
            (Arrow REG_ALLOC_CLASH_TREE_TYPE
              (Arrow (LIST_TYPE (PAIR_TYPE NUM NUM))
                (Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
                  (ML_MONADBASE_EXC_TYPE (SPTREE_SPT_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE)))))))
      reg_alloc reg_alloc_v := by replayed

/- HOL4: (REG_ALLOC_ALGORITHM_TYPE --> OPTION_TYPE (SPTREE_SPT_TYPE NUM) --> NUM -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) --> REG_ALLOC_CLASH_TREE_TYPE --> LIST_TYPE (PAIR_TYPE NUM NUM) -->
   SPTREE_SPT_TYPE UNIT_TYPE --> PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM) -->
   ML_MONADBASE_EXC_TYPE (SPTREE_SPT_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE) reg_alloc_aux reg_alloc_aux_v -/
theorem reg_alloc_aux_v_thm :
    Arrow REG_ALLOC_ALGORITHM_TYPE
      (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE NUM))
        (Arrow NUM
          (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))
            (Arrow REG_ALLOC_CLASH_TREE_TYPE
              (Arrow (LIST_TYPE (PAIR_TYPE NUM NUM))
                (Arrow (SPTREE_SPT_TYPE UNIT_TYPE)
                  (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE NUM) (PAIR_TYPE (SPTREE_SPT_TYPE NUM) NUM))
                    (ML_MONADBASE_EXC_TYPE (SPTREE_SPT_TYPE NUM) REG_ALLOC_STATE_EXN_TYPE))))))))
      reg_alloc_aux reg_alloc_aux_v := by replayed

/- HOL4: (REG_ALLOC_RA_STATE_TYPE --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) ra_state_unavail_moves_wl
    recordtypera_stateseldefunavail_moves_wl_v -/
theorem recordtypera_stateseldefunavail_moves_wl_v_thm :
    Arrow REG_ALLOC_RA_STATE_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) ra_state.unavail_moves_wl
      recordtypera_stateseldefunavail_moves_wl_v := by replayed

/- HOL4: ((LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) -->
   REG_ALLOC_RA_STATE_TYPE --> REG_ALLOC_RA_STATE_TYPE) unavail_moves_wl_fupd
    recordtypera_stateseldefunavail_moves_wl_fupd_v -/
theorem recordtypera_stateseldefunavail_moves_wl_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))
      (Arrow REG_ALLOC_RA_STATE_TYPE REG_ALLOC_RA_STATE_TYPE)
      (fun x x_1 => { x_1 with unavail_moves_wl := x (ra_state.unavail_moves_wl x_1) })
      recordtypera_stateseldefunavail_moves_wl_fupd_v := by replayed

/- HOL4: (REG_ALLOC_RA_STATE_TYPE --> LIST_TYPE NUM) ra_state_stack recordtypera_stateseldefstack_v -/
theorem recordtypera_stateseldefstack_v_thm :
    Arrow REG_ALLOC_RA_STATE_TYPE (LIST_TYPE NUM) ra_state.stack recordtypera_stateseldefstack_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> REG_ALLOC_RA_STATE_TYPE --> REG_ALLOC_RA_STATE_TYPE) stack_fupd
    recordtypera_stateseldefstack_fupd_v -/
theorem recordtypera_stateseldefstack_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow REG_ALLOC_RA_STATE_TYPE REG_ALLOC_RA_STATE_TYPE)
      (fun x x_1 => { x_1 with stack := x (ra_state.stack x_1) }) recordtypera_stateseldefstack_fupd_v := by replayed

/- HOL4: (REG_ALLOC_RA_STATE_TYPE --> LIST_TYPE NUM) ra_state_spill_wl recordtypera_stateseldefspill_wl_v -/
theorem recordtypera_stateseldefspill_wl_v_thm :
    Arrow REG_ALLOC_RA_STATE_TYPE (LIST_TYPE NUM) ra_state.spill_wl recordtypera_stateseldefspill_wl_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> REG_ALLOC_RA_STATE_TYPE --> REG_ALLOC_RA_STATE_TYPE) spill_wl_fupd
    recordtypera_stateseldefspill_wl_fupd_v -/
theorem recordtypera_stateseldefspill_wl_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow REG_ALLOC_RA_STATE_TYPE REG_ALLOC_RA_STATE_TYPE)
      (fun x x_1 => { x_1 with spill_wl := x (ra_state.spill_wl x_1) }) recordtypera_stateseldefspill_wl_fupd_v := by replayed

/- HOL4: (REG_ALLOC_RA_STATE_TYPE --> LIST_TYPE NUM) ra_state_simp_wl recordtypera_stateseldefsimp_wl_v -/
theorem recordtypera_stateseldefsimp_wl_v_thm :
    Arrow REG_ALLOC_RA_STATE_TYPE (LIST_TYPE NUM) ra_state.simp_wl recordtypera_stateseldefsimp_wl_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> REG_ALLOC_RA_STATE_TYPE --> REG_ALLOC_RA_STATE_TYPE) simp_wl_fupd
    recordtypera_stateseldefsimp_wl_fupd_v -/
theorem recordtypera_stateseldefsimp_wl_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow REG_ALLOC_RA_STATE_TYPE REG_ALLOC_RA_STATE_TYPE)
      (fun x x_1 => { x_1 with simp_wl := x (ra_state.simp_wl x_1) }) recordtypera_stateseldefsimp_wl_fupd_v := by replayed

/- HOL4: (REG_ALLOC_RA_STATE_TYPE --> LIST_TYPE REG_ALLOC_TAG_TYPE) ra_state_node_tag recordtypera_stateseldefnode_tag_v -/
theorem recordtypera_stateseldefnode_tag_v_thm :
    Arrow REG_ALLOC_RA_STATE_TYPE (LIST_TYPE REG_ALLOC_TAG_TYPE) ra_state.node_tag recordtypera_stateseldefnode_tag_v := by replayed

/- HOL4: ((LIST_TYPE REG_ALLOC_TAG_TYPE --> LIST_TYPE REG_ALLOC_TAG_TYPE) --> REG_ALLOC_RA_STATE_TYPE -->
   REG_ALLOC_RA_STATE_TYPE) node_tag_fupd recordtypera_stateseldefnode_tag_fupd_v -/
theorem recordtypera_stateseldefnode_tag_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE REG_ALLOC_TAG_TYPE) (LIST_TYPE REG_ALLOC_TAG_TYPE))
      (Arrow REG_ALLOC_RA_STATE_TYPE REG_ALLOC_RA_STATE_TYPE)
      (fun x x_1 => { x_1 with node_tag := x (ra_state.node_tag x_1) }) recordtypera_stateseldefnode_tag_fupd_v := by replayed

/- HOL4: (REG_ALLOC_RA_STATE_TYPE --> LIST_TYPE BOOL) ra_state_move_related recordtypera_stateseldefmove_related_v -/
theorem recordtypera_stateseldefmove_related_v_thm :
    Arrow REG_ALLOC_RA_STATE_TYPE (LIST_TYPE BOOL) ra_state.move_related recordtypera_stateseldefmove_related_v := by replayed

/- HOL4: ((LIST_TYPE BOOL --> LIST_TYPE BOOL) --> REG_ALLOC_RA_STATE_TYPE --> REG_ALLOC_RA_STATE_TYPE) move_related_fupd
    recordtypera_stateseldefmove_related_fupd_v -/
theorem recordtypera_stateseldefmove_related_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE BOOL) (LIST_TYPE BOOL)) (Arrow REG_ALLOC_RA_STATE_TYPE REG_ALLOC_RA_STATE_TYPE)
      (fun x x_1 => { x_1 with move_related := x (ra_state.move_related x_1) })
      recordtypera_stateseldefmove_related_fupd_v := by replayed

/- HOL4: (REG_ALLOC_RA_STATE_TYPE --> LIST_TYPE NUM) ra_state_freeze_wl recordtypera_stateseldeffreeze_wl_v -/
theorem recordtypera_stateseldeffreeze_wl_v_thm :
    Arrow REG_ALLOC_RA_STATE_TYPE (LIST_TYPE NUM) ra_state.freeze_wl recordtypera_stateseldeffreeze_wl_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> REG_ALLOC_RA_STATE_TYPE --> REG_ALLOC_RA_STATE_TYPE) freeze_wl_fupd
    recordtypera_stateseldeffreeze_wl_fupd_v -/
theorem recordtypera_stateseldeffreeze_wl_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow REG_ALLOC_RA_STATE_TYPE REG_ALLOC_RA_STATE_TYPE)
      (fun x x_1 => { x_1 with freeze_wl := x (ra_state.freeze_wl x_1) }) recordtypera_stateseldeffreeze_wl_fupd_v := by replayed

/- HOL4: (REG_ALLOC_RA_STATE_TYPE --> NUM) ra_state_dim recordtypera_stateseldefdim_v -/
theorem recordtypera_stateseldefdim_v_thm :
    Arrow REG_ALLOC_RA_STATE_TYPE NUM ra_state.dim recordtypera_stateseldefdim_v := by replayed

/- HOL4: ((NUM --> NUM) --> REG_ALLOC_RA_STATE_TYPE --> REG_ALLOC_RA_STATE_TYPE) dim_fupd recordtypera_stateseldefdim_fupd_v -/
theorem recordtypera_stateseldefdim_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow REG_ALLOC_RA_STATE_TYPE REG_ALLOC_RA_STATE_TYPE)
      (fun x x_1 => { x_1 with dim := x (ra_state.dim x_1) }) recordtypera_stateseldefdim_fupd_v := by replayed

/- HOL4: (REG_ALLOC_RA_STATE_TYPE --> LIST_TYPE NUM) ra_state_degrees recordtypera_stateseldefdegrees_v -/
theorem recordtypera_stateseldefdegrees_v_thm :
    Arrow REG_ALLOC_RA_STATE_TYPE (LIST_TYPE NUM) ra_state.degrees recordtypera_stateseldefdegrees_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> REG_ALLOC_RA_STATE_TYPE --> REG_ALLOC_RA_STATE_TYPE) degrees_fupd
    recordtypera_stateseldefdegrees_fupd_v -/
theorem recordtypera_stateseldefdegrees_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow REG_ALLOC_RA_STATE_TYPE REG_ALLOC_RA_STATE_TYPE)
      (fun x x_1 => { x_1 with degrees := x (ra_state.degrees x_1) }) recordtypera_stateseldefdegrees_fupd_v := by replayed

/- HOL4: (REG_ALLOC_RA_STATE_TYPE --> LIST_TYPE NUM) ra_state_coalesced recordtypera_stateseldefcoalesced_v -/
theorem recordtypera_stateseldefcoalesced_v_thm :
    Arrow REG_ALLOC_RA_STATE_TYPE (LIST_TYPE NUM) ra_state.coalesced recordtypera_stateseldefcoalesced_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> REG_ALLOC_RA_STATE_TYPE --> REG_ALLOC_RA_STATE_TYPE) coalesced_fupd
    recordtypera_stateseldefcoalesced_fupd_v -/
theorem recordtypera_stateseldefcoalesced_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow REG_ALLOC_RA_STATE_TYPE REG_ALLOC_RA_STATE_TYPE)
      (fun x x_1 => { x_1 with coalesced := x (ra_state.coalesced x_1) }) recordtypera_stateseldefcoalesced_fupd_v := by replayed

/- HOL4: (REG_ALLOC_RA_STATE_TYPE --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) ra_state_avail_moves_wl
    recordtypera_stateseldefavail_moves_wl_v -/
theorem recordtypera_stateseldefavail_moves_wl_v_thm :
    Arrow REG_ALLOC_RA_STATE_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) ra_state.avail_moves_wl
      recordtypera_stateseldefavail_moves_wl_v := by replayed

/- HOL4: ((LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) -->
   REG_ALLOC_RA_STATE_TYPE --> REG_ALLOC_RA_STATE_TYPE) avail_moves_wl_fupd
    recordtypera_stateseldefavail_moves_wl_fupd_v -/
theorem recordtypera_stateseldefavail_moves_wl_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))
      (Arrow REG_ALLOC_RA_STATE_TYPE REG_ALLOC_RA_STATE_TYPE)
      (fun x x_1 => { x_1 with avail_moves_wl := x (ra_state.avail_moves_wl x_1) })
      recordtypera_stateseldefavail_moves_wl_fupd_v := by replayed

/- HOL4: (REG_ALLOC_RA_STATE_TYPE --> LIST_TYPE (LIST_TYPE NUM)) ra_state_adj_ls recordtypera_stateseldefadj_ls_v -/
theorem recordtypera_stateseldefadj_ls_v_thm :
    Arrow REG_ALLOC_RA_STATE_TYPE (LIST_TYPE (LIST_TYPE NUM)) ra_state.adj_ls recordtypera_stateseldefadj_ls_v := by replayed

/- HOL4: ((LIST_TYPE (LIST_TYPE NUM) --> LIST_TYPE (LIST_TYPE NUM)) --> REG_ALLOC_RA_STATE_TYPE --> REG_ALLOC_RA_STATE_TYPE)
    adj_ls_fupd recordtypera_stateseldefadj_ls_fupd_v -/
theorem recordtypera_stateseldefadj_ls_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE (LIST_TYPE NUM)) (LIST_TYPE (LIST_TYPE NUM)))
      (Arrow REG_ALLOC_RA_STATE_TYPE REG_ALLOC_RA_STATE_TYPE)
      (fun x x_1 => { x_1 with adj_ls := x (ra_state.adj_ls x_1) }) recordtypera_stateseldefadj_ls_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE --> NUM) linear_scan_state_stacknum recordtypelinear_scan_stateseldefstacknum_v -/
theorem recordtypelinear_scan_stateseldefstacknum_v_thm :
    Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE NUM linear_scan_state.stacknum recordtypelinear_scan_stateseldefstacknum_v := by replayed

/- HOL4: ((NUM --> NUM) --> LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE --> LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE) stacknum_fupd
    recordtypelinear_scan_stateseldefstacknum_fupd_v -/
theorem recordtypelinear_scan_stateseldefstacknum_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE)
      (fun x x_1 => { x_1 with stacknum := x (linear_scan_state.stacknum x_1) })
      recordtypelinear_scan_stateseldefstacknum_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) linear_scan_state_phyregs
    recordtypelinear_scan_stateseldefphyregs_v -/
theorem recordtypelinear_scan_stateseldefphyregs_v_thm :
    Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) linear_scan_state.phyregs
      recordtypelinear_scan_stateseldefphyregs_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) --> LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE -->
   LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE) phyregs_fupd recordtypelinear_scan_stateseldefphyregs_fupd_v -/
theorem recordtypelinear_scan_stateseldefphyregs_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))
      (Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE)
      (fun x x_1 => { x_1 with phyregs := x (linear_scan_state.phyregs x_1) })
      recordtypelinear_scan_stateseldefphyregs_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE --> LIST_TYPE NUM) linear_scan_state_colorpool
    recordtypelinear_scan_stateseldefcolorpool_v -/
theorem recordtypelinear_scan_stateseldefcolorpool_v_thm :
    Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE (LIST_TYPE NUM) linear_scan_state.colorpool
      recordtypelinear_scan_stateseldefcolorpool_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE --> LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE)
    colorpool_fupd recordtypelinear_scan_stateseldefcolorpool_fupd_v -/
theorem recordtypelinear_scan_stateseldefcolorpool_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM))
      (Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE)
      (fun x x_1 => { x_1 with colorpool := x (linear_scan_state.colorpool x_1) })
      recordtypelinear_scan_stateseldefcolorpool_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE --> NUM) linear_scan_state_colornum recordtypelinear_scan_stateseldefcolornum_v -/
theorem recordtypelinear_scan_stateseldefcolornum_v_thm :
    Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE NUM linear_scan_state.colornum recordtypelinear_scan_stateseldefcolornum_v := by replayed

/- HOL4: ((NUM --> NUM) --> LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE --> LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE) colornum_fupd
    recordtypelinear_scan_stateseldefcolornum_fupd_v -/
theorem recordtypelinear_scan_stateseldefcolornum_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE)
      (fun x x_1 => { x_1 with colornum := x (linear_scan_state.colornum x_1) })
      recordtypelinear_scan_stateseldefcolornum_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE --> NUM) linear_scan_state_colormax recordtypelinear_scan_stateseldefcolormax_v -/
theorem recordtypelinear_scan_stateseldefcolormax_v_thm :
    Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE NUM linear_scan_state.colormax recordtypelinear_scan_stateseldefcolormax_v := by replayed

/- HOL4: ((NUM --> NUM) --> LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE --> LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE) colormax_fupd
    recordtypelinear_scan_stateseldefcolormax_fupd_v -/
theorem recordtypelinear_scan_stateseldefcolormax_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE)
      (fun x x_1 => { x_1 with colormax := x (linear_scan_state.colormax x_1) })
      recordtypelinear_scan_stateseldefcolormax_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE --> LIST_TYPE (PAIR_TYPE INT NUM)) linear_scan_state_active
    recordtypelinear_scan_stateseldefactive_v -/
theorem recordtypelinear_scan_stateseldefactive_v_thm :
    Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE (LIST_TYPE (PAIR_TYPE INT NUM)) linear_scan_state.active
      recordtypelinear_scan_stateseldefactive_v := by replayed

/- HOL4: ((LIST_TYPE (PAIR_TYPE INT NUM) --> LIST_TYPE (PAIR_TYPE INT NUM)) --> LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE -->
   LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE) active_fupd recordtypelinear_scan_stateseldefactive_fupd_v -/
theorem recordtypelinear_scan_stateseldefactive_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE (PAIR_TYPE INT NUM)) (LIST_TYPE (PAIR_TYPE INT NUM)))
      (Arrow LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE)
      (fun x x_1 => { x_1 with active := x (linear_scan_state.active x_1) })
      recordtypelinear_scan_stateseldefactive_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE --> LIST_TYPE NUM) linear_scan_hidden_state_sorted_regs
    recordtypelinear_scan_hidden_stateseldefsorted_regs_v -/
theorem recordtypelinear_scan_hidden_stateseldefsorted_regs_v_thm :
    Arrow LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE (LIST_TYPE NUM) linear_scan_hidden_state.sorted_regs
      recordtypelinear_scan_hidden_stateseldefsorted_regs_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE -->
   LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE) sorted_regs_fupd
    recordtypelinear_scan_hidden_stateseldefsorted_regs_fupd_v -/
theorem recordtypelinear_scan_hidden_stateseldefsorted_regs_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM))
      (Arrow LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE)
      (fun x x_1 => { x_1 with sorted_regs := x (linear_scan_hidden_state.sorted_regs x_1) })
      recordtypelinear_scan_hidden_stateseldefsorted_regs_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))
    linear_scan_hidden_state_sorted_moves recordtypelinear_scan_hidden_stateseldefsorted_moves_v -/
theorem recordtypelinear_scan_hidden_stateseldefsorted_moves_v_thm :
    Arrow LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))
      linear_scan_hidden_state.sorted_moves recordtypelinear_scan_hidden_stateseldefsorted_moves_v := by replayed

/- HOL4: ((LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) -->
   LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE --> LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE) sorted_moves_fupd
    recordtypelinear_scan_hidden_stateseldefsorted_moves_fupd_v -/
theorem recordtypelinear_scan_hidden_stateseldefsorted_moves_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))
      (Arrow LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE)
      (fun x x_1 => { x_1 with sorted_moves := x (linear_scan_hidden_state.sorted_moves x_1) })
      recordtypelinear_scan_hidden_stateseldefsorted_moves_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE --> LIST_TYPE INT) linear_scan_hidden_state_int_end
    recordtypelinear_scan_hidden_stateseldefint_end_v -/
theorem recordtypelinear_scan_hidden_stateseldefint_end_v_thm :
    Arrow LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE (LIST_TYPE INT) linear_scan_hidden_state.int_end
      recordtypelinear_scan_hidden_stateseldefint_end_v := by replayed

/- HOL4: ((LIST_TYPE INT --> LIST_TYPE INT) --> LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE -->
   LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE) int_end_fupd recordtypelinear_scan_hidden_stateseldefint_end_fupd_v -/
theorem recordtypelinear_scan_hidden_stateseldefint_end_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE INT) (LIST_TYPE INT))
      (Arrow LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE)
      (fun x x_1 => { x_1 with int_end := x (linear_scan_hidden_state.int_end x_1) })
      recordtypelinear_scan_hidden_stateseldefint_end_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE --> LIST_TYPE INT) linear_scan_hidden_state_int_beg
    recordtypelinear_scan_hidden_stateseldefint_beg_v -/
theorem recordtypelinear_scan_hidden_stateseldefint_beg_v_thm :
    Arrow LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE (LIST_TYPE INT) linear_scan_hidden_state.int_beg
      recordtypelinear_scan_hidden_stateseldefint_beg_v := by replayed

/- HOL4: ((LIST_TYPE INT --> LIST_TYPE INT) --> LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE -->
   LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE) int_beg_fupd recordtypelinear_scan_hidden_stateseldefint_beg_fupd_v -/
theorem recordtypelinear_scan_hidden_stateseldefint_beg_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE INT) (LIST_TYPE INT))
      (Arrow LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE)
      (fun x x_1 => { x_1 with int_beg := x (linear_scan_hidden_state.int_beg x_1) })
      recordtypelinear_scan_hidden_stateseldefint_beg_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE --> LIST_TYPE NUM) linear_scan_hidden_state_colors
    recordtypelinear_scan_hidden_stateseldefcolors_v -/
theorem recordtypelinear_scan_hidden_stateseldefcolors_v_thm :
    Arrow LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE (LIST_TYPE NUM) linear_scan_hidden_state.colors
      recordtypelinear_scan_hidden_stateseldefcolors_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE -->
   LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE) colors_fupd recordtypelinear_scan_hidden_stateseldefcolors_fupd_v -/
theorem recordtypelinear_scan_hidden_stateseldefcolors_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM))
      (Arrow LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE)
      (fun x x_1 => { x_1 with colors := x (linear_scan_hidden_state.colors x_1) })
      recordtypelinear_scan_hidden_stateseldefcolors_fupd_v := by replayed

/- HOL4: (REG_ALLOC_IRA_STATE_TYPE --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) ira_state_unavail_moves_wl
    recordtypeira_stateseldefunavail_moves_wl_v -/
theorem recordtypeira_stateseldefunavail_moves_wl_v_thm :
    Arrow REG_ALLOC_IRA_STATE_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) ira_state.unavail_moves_wl
      recordtypeira_stateseldefunavail_moves_wl_v := by replayed

/- HOL4: ((LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) -->
   REG_ALLOC_IRA_STATE_TYPE --> REG_ALLOC_IRA_STATE_TYPE) unavail_moves_wl_fupd
    recordtypeira_stateseldefunavail_moves_wl_fupd_v -/
theorem recordtypeira_stateseldefunavail_moves_wl_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))
      (Arrow REG_ALLOC_IRA_STATE_TYPE REG_ALLOC_IRA_STATE_TYPE)
      (fun x x_1 => { x_1 with unavail_moves_wl := x (ira_state.unavail_moves_wl x_1) })
      recordtypeira_stateseldefunavail_moves_wl_fupd_v := by replayed

/- HOL4: (REG_ALLOC_IRA_STATE_TYPE --> LIST_TYPE NUM) ira_state_stack recordtypeira_stateseldefstack_v -/
theorem recordtypeira_stateseldefstack_v_thm :
    Arrow REG_ALLOC_IRA_STATE_TYPE (LIST_TYPE NUM) ira_state.stack recordtypeira_stateseldefstack_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> REG_ALLOC_IRA_STATE_TYPE --> REG_ALLOC_IRA_STATE_TYPE) stack_fupd
    recordtypeira_stateseldefstack_fupd_v -/
theorem recordtypeira_stateseldefstack_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow REG_ALLOC_IRA_STATE_TYPE REG_ALLOC_IRA_STATE_TYPE)
      (fun x x_1 => { x_1 with stack := x (ira_state.stack x_1) }) recordtypeira_stateseldefstack_fupd_v := by replayed

/- HOL4: (REG_ALLOC_IRA_STATE_TYPE --> LIST_TYPE NUM) ira_state_spill_wl recordtypeira_stateseldefspill_wl_v -/
theorem recordtypeira_stateseldefspill_wl_v_thm :
    Arrow REG_ALLOC_IRA_STATE_TYPE (LIST_TYPE NUM) ira_state.spill_wl recordtypeira_stateseldefspill_wl_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> REG_ALLOC_IRA_STATE_TYPE --> REG_ALLOC_IRA_STATE_TYPE) spill_wl_fupd
    recordtypeira_stateseldefspill_wl_fupd_v -/
theorem recordtypeira_stateseldefspill_wl_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow REG_ALLOC_IRA_STATE_TYPE REG_ALLOC_IRA_STATE_TYPE)
      (fun x x_1 => { x_1 with spill_wl := x (ira_state.spill_wl x_1) }) recordtypeira_stateseldefspill_wl_fupd_v := by replayed

/- HOL4: (REG_ALLOC_IRA_STATE_TYPE --> LIST_TYPE NUM) ira_state_simp_wl recordtypeira_stateseldefsimp_wl_v -/
theorem recordtypeira_stateseldefsimp_wl_v_thm :
    Arrow REG_ALLOC_IRA_STATE_TYPE (LIST_TYPE NUM) ira_state.simp_wl recordtypeira_stateseldefsimp_wl_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> REG_ALLOC_IRA_STATE_TYPE --> REG_ALLOC_IRA_STATE_TYPE) simp_wl_fupd
    recordtypeira_stateseldefsimp_wl_fupd_v -/
theorem recordtypeira_stateseldefsimp_wl_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow REG_ALLOC_IRA_STATE_TYPE REG_ALLOC_IRA_STATE_TYPE)
      (fun x x_1 => { x_1 with simp_wl := x (ira_state.simp_wl x_1) }) recordtypeira_stateseldefsimp_wl_fupd_v := by replayed

/- HOL4: (REG_ALLOC_IRA_STATE_TYPE --> PAIR_TYPE NUM REG_ALLOC_TAG_TYPE) ira_state_node_tag recordtypeira_stateseldefnode_tag_v -/
theorem recordtypeira_stateseldefnode_tag_v_thm :
    Arrow REG_ALLOC_IRA_STATE_TYPE (PAIR_TYPE NUM REG_ALLOC_TAG_TYPE) ira_state.node_tag
      recordtypeira_stateseldefnode_tag_v := by replayed

/- HOL4: ((PAIR_TYPE NUM REG_ALLOC_TAG_TYPE --> PAIR_TYPE NUM REG_ALLOC_TAG_TYPE) --> REG_ALLOC_IRA_STATE_TYPE -->
   REG_ALLOC_IRA_STATE_TYPE) node_tag_fupd recordtypeira_stateseldefnode_tag_fupd_v -/
theorem recordtypeira_stateseldefnode_tag_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE NUM REG_ALLOC_TAG_TYPE) (PAIR_TYPE NUM REG_ALLOC_TAG_TYPE))
      (Arrow REG_ALLOC_IRA_STATE_TYPE REG_ALLOC_IRA_STATE_TYPE)
      (fun x x_1 => { x_1 with node_tag := x (ira_state.node_tag x_1) }) recordtypeira_stateseldefnode_tag_fupd_v := by replayed

/- HOL4: (REG_ALLOC_IRA_STATE_TYPE --> PAIR_TYPE NUM BOOL) ira_state_move_related recordtypeira_stateseldefmove_related_v -/
theorem recordtypeira_stateseldefmove_related_v_thm :
    Arrow REG_ALLOC_IRA_STATE_TYPE (PAIR_TYPE NUM BOOL) ira_state.move_related recordtypeira_stateseldefmove_related_v := by replayed

/- HOL4: ((PAIR_TYPE NUM BOOL --> PAIR_TYPE NUM BOOL) --> REG_ALLOC_IRA_STATE_TYPE --> REG_ALLOC_IRA_STATE_TYPE)
    move_related_fupd recordtypeira_stateseldefmove_related_fupd_v -/
theorem recordtypeira_stateseldefmove_related_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE NUM BOOL) (PAIR_TYPE NUM BOOL)) (Arrow REG_ALLOC_IRA_STATE_TYPE REG_ALLOC_IRA_STATE_TYPE)
      (fun x x_1 => { x_1 with move_related := x (ira_state.move_related x_1) })
      recordtypeira_stateseldefmove_related_fupd_v := by replayed

/- HOL4: (REG_ALLOC_IRA_STATE_TYPE --> LIST_TYPE NUM) ira_state_freeze_wl recordtypeira_stateseldeffreeze_wl_v -/
theorem recordtypeira_stateseldeffreeze_wl_v_thm :
    Arrow REG_ALLOC_IRA_STATE_TYPE (LIST_TYPE NUM) ira_state.freeze_wl recordtypeira_stateseldeffreeze_wl_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> REG_ALLOC_IRA_STATE_TYPE --> REG_ALLOC_IRA_STATE_TYPE) freeze_wl_fupd
    recordtypeira_stateseldeffreeze_wl_fupd_v -/
theorem recordtypeira_stateseldeffreeze_wl_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow REG_ALLOC_IRA_STATE_TYPE REG_ALLOC_IRA_STATE_TYPE)
      (fun x x_1 => { x_1 with freeze_wl := x (ira_state.freeze_wl x_1) }) recordtypeira_stateseldeffreeze_wl_fupd_v := by replayed

/- HOL4: (REG_ALLOC_IRA_STATE_TYPE --> NUM) ira_state_dim recordtypeira_stateseldefdim_v -/
theorem recordtypeira_stateseldefdim_v_thm :
    Arrow REG_ALLOC_IRA_STATE_TYPE NUM ira_state.dim recordtypeira_stateseldefdim_v := by replayed

/- HOL4: ((NUM --> NUM) --> REG_ALLOC_IRA_STATE_TYPE --> REG_ALLOC_IRA_STATE_TYPE) dim_fupd recordtypeira_stateseldefdim_fupd_v -/
theorem recordtypeira_stateseldefdim_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow REG_ALLOC_IRA_STATE_TYPE REG_ALLOC_IRA_STATE_TYPE)
      (fun x x_1 => { x_1 with dim := x (ira_state.dim x_1) }) recordtypeira_stateseldefdim_fupd_v := by replayed

/- HOL4: (REG_ALLOC_IRA_STATE_TYPE --> PAIR_TYPE NUM NUM) ira_state_degrees recordtypeira_stateseldefdegrees_v -/
theorem recordtypeira_stateseldefdegrees_v_thm :
    Arrow REG_ALLOC_IRA_STATE_TYPE (PAIR_TYPE NUM NUM) ira_state.degrees recordtypeira_stateseldefdegrees_v := by replayed

/- HOL4: ((PAIR_TYPE NUM NUM --> PAIR_TYPE NUM NUM) --> REG_ALLOC_IRA_STATE_TYPE --> REG_ALLOC_IRA_STATE_TYPE) degrees_fupd
    recordtypeira_stateseldefdegrees_fupd_v -/
theorem recordtypeira_stateseldefdegrees_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE NUM NUM) (PAIR_TYPE NUM NUM)) (Arrow REG_ALLOC_IRA_STATE_TYPE REG_ALLOC_IRA_STATE_TYPE)
      (fun x x_1 => { x_1 with degrees := x (ira_state.degrees x_1) }) recordtypeira_stateseldefdegrees_fupd_v := by replayed

/- HOL4: (REG_ALLOC_IRA_STATE_TYPE --> PAIR_TYPE NUM NUM) ira_state_coalesced recordtypeira_stateseldefcoalesced_v -/
theorem recordtypeira_stateseldefcoalesced_v_thm :
    Arrow REG_ALLOC_IRA_STATE_TYPE (PAIR_TYPE NUM NUM) ira_state.coalesced recordtypeira_stateseldefcoalesced_v := by replayed

/- HOL4: ((PAIR_TYPE NUM NUM --> PAIR_TYPE NUM NUM) --> REG_ALLOC_IRA_STATE_TYPE --> REG_ALLOC_IRA_STATE_TYPE) coalesced_fupd
    recordtypeira_stateseldefcoalesced_fupd_v -/
theorem recordtypeira_stateseldefcoalesced_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE NUM NUM) (PAIR_TYPE NUM NUM)) (Arrow REG_ALLOC_IRA_STATE_TYPE REG_ALLOC_IRA_STATE_TYPE)
      (fun x x_1 => { x_1 with coalesced := x (ira_state.coalesced x_1) }) recordtypeira_stateseldefcoalesced_fupd_v := by replayed

/- HOL4: (REG_ALLOC_IRA_STATE_TYPE --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) ira_state_avail_moves_wl
    recordtypeira_stateseldefavail_moves_wl_v -/
theorem recordtypeira_stateseldefavail_moves_wl_v_thm :
    Arrow REG_ALLOC_IRA_STATE_TYPE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) ira_state.avail_moves_wl
      recordtypeira_stateseldefavail_moves_wl_v := by replayed

/- HOL4: ((LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) -->
   REG_ALLOC_IRA_STATE_TYPE --> REG_ALLOC_IRA_STATE_TYPE) avail_moves_wl_fupd
    recordtypeira_stateseldefavail_moves_wl_fupd_v -/
theorem recordtypeira_stateseldefavail_moves_wl_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))
      (Arrow REG_ALLOC_IRA_STATE_TYPE REG_ALLOC_IRA_STATE_TYPE)
      (fun x x_1 => { x_1 with avail_moves_wl := x (ira_state.avail_moves_wl x_1) })
      recordtypeira_stateseldefavail_moves_wl_fupd_v := by replayed

/- HOL4: (REG_ALLOC_IRA_STATE_TYPE --> PAIR_TYPE NUM (LIST_TYPE NUM)) ira_state_adj_ls recordtypeira_stateseldefadj_ls_v -/
theorem recordtypeira_stateseldefadj_ls_v_thm :
    Arrow REG_ALLOC_IRA_STATE_TYPE (PAIR_TYPE NUM (LIST_TYPE NUM)) ira_state.adj_ls recordtypeira_stateseldefadj_ls_v := by replayed

/- HOL4: ((PAIR_TYPE NUM (LIST_TYPE NUM) --> PAIR_TYPE NUM (LIST_TYPE NUM)) --> REG_ALLOC_IRA_STATE_TYPE -->
   REG_ALLOC_IRA_STATE_TYPE) adj_ls_fupd recordtypeira_stateseldefadj_ls_fupd_v -/
theorem recordtypeira_stateseldefadj_ls_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE NUM (LIST_TYPE NUM)) (PAIR_TYPE NUM (LIST_TYPE NUM)))
      (Arrow REG_ALLOC_IRA_STATE_TYPE REG_ALLOC_IRA_STATE_TYPE)
      (fun x x_1 => { x_1 with adj_ls := x (ira_state.adj_ls x_1) }) recordtypeira_stateseldefadj_ls_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE --> PAIR_TYPE NUM NUM) i_linear_scan_hidden_state_sorted_regs
    recordtypei_linear_scan_hidden_stateseldefsorted_regs_v -/
theorem recordtypei_linear_scan_hidden_stateseldefsorted_regs_v_thm :
    Arrow LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE (PAIR_TYPE NUM NUM) i_linear_scan_hidden_state.sorted_regs
      recordtypei_linear_scan_hidden_stateseldefsorted_regs_v := by replayed

/- HOL4: ((PAIR_TYPE NUM NUM --> PAIR_TYPE NUM NUM) --> LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE -->
   LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE) sorted_regs_fupd
    recordtypei_linear_scan_hidden_stateseldefsorted_regs_fupd_v -/
theorem recordtypei_linear_scan_hidden_stateseldefsorted_regs_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE NUM NUM) (PAIR_TYPE NUM NUM))
      (Arrow LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE)
      i_linear_scan_hidden_state.sorted_regs_fupd recordtypei_linear_scan_hidden_stateseldefsorted_regs_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE --> PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))
    i_linear_scan_hidden_state_sorted_moves recordtypei_linear_scan_hidden_stateseldefsorted_moves_v -/
theorem recordtypei_linear_scan_hidden_stateseldefsorted_moves_v_thm :
    Arrow LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))
      i_linear_scan_hidden_state.sorted_moves recordtypei_linear_scan_hidden_stateseldefsorted_moves_v := by replayed

/- HOL4: ((PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) --> PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) -->
   LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE --> LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE) sorted_moves_fupd
    recordtypei_linear_scan_hidden_stateseldefsorted_moves_fupd_v -/
theorem recordtypei_linear_scan_hidden_stateseldefsorted_moves_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))))
      (Arrow LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE)
      i_linear_scan_hidden_state.sorted_moves_fupd recordtypei_linear_scan_hidden_stateseldefsorted_moves_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE --> PAIR_TYPE NUM INT) i_linear_scan_hidden_state_int_end
    recordtypei_linear_scan_hidden_stateseldefint_end_v -/
theorem recordtypei_linear_scan_hidden_stateseldefint_end_v_thm :
    Arrow LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE (PAIR_TYPE NUM INT) i_linear_scan_hidden_state.int_end
      recordtypei_linear_scan_hidden_stateseldefint_end_v := by replayed

/- HOL4: ((PAIR_TYPE NUM INT --> PAIR_TYPE NUM INT) --> LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE -->
   LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE) int_end_fupd recordtypei_linear_scan_hidden_stateseldefint_end_fupd_v -/
theorem recordtypei_linear_scan_hidden_stateseldefint_end_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE NUM INT) (PAIR_TYPE NUM INT))
      (Arrow LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE)
      i_linear_scan_hidden_state.int_end_fupd recordtypei_linear_scan_hidden_stateseldefint_end_fupd_v := by replayed

/- HOL4: (LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE --> PAIR_TYPE NUM INT) i_linear_scan_hidden_state_int_beg
    recordtypei_linear_scan_hidden_stateseldefint_beg_v -/
theorem recordtypei_linear_scan_hidden_stateseldefint_beg_v_thm :
    Arrow LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE (PAIR_TYPE NUM INT) i_linear_scan_hidden_state.int_beg
      recordtypei_linear_scan_hidden_stateseldefint_beg_v := by replayed

/- HOL4: ((PAIR_TYPE NUM INT --> PAIR_TYPE NUM INT) --> LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE -->
   LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE) int_beg_fupd recordtypei_linear_scan_hidden_stateseldefint_beg_fupd_v -/
theorem recordtypei_linear_scan_hidden_stateseldefint_beg_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE NUM INT) (PAIR_TYPE NUM INT))
      (Arrow LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE)
      i_linear_scan_hidden_state.int_beg_fupd recordtypei_linear_scan_hidden_stateseldefint_beg_fupd_v := by replayed

end reg_allocProg
