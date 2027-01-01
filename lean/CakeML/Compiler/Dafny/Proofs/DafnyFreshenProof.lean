import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.Proofs.DafnyFreshenProofDefs
import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.Pure.Mlint
import CakeML.Compiler.Dafny.DafnyMisc
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.Semantics.DafnyProps
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluate
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluateProps
import CakeML.Compiler.Dafny.DafnyFreshen
import CakeML.Hol4.Facts
import CakeML.Hol4.Lists

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors mlstring mlint dafny_misc dafny_ast dafny_semanticPrimitives dafnyProps dafny_evaluate dafny_evaluateProps dafny_freshen misc toto mllist mlvector gcd alist alignment arithmetic blast bitstring bag byte combin container list pred_set finite_map rich_list llist option pair sorting relation comparison bit sptree words set_sep indexedLists string machine_ieee integer_word address path res_quan lprefix_lub mergesort regexp_compiler
hol4_simps mlvector.toList_11 mlvector.toList_fromList mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def dafnyProps.with_same_locals dafnyProps.with_same_clock dafnyProps.declare_local_clock dafnyProps.restore_caller_clock dafny_semanticPrimitives.value_same_type_def dafny_semanticPrimitives.value_has_type_def dafny_semanticPrimitives.lit_to_val_def dafny_ast.member_name_def dafny_ast.get_param_names_def mlint.fromString_int_to_string mlint.fromString_toString mlint.fromNatString_toString mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def
set_option hol4.v2 true
set_option hol4.v3 true
attribute [-simp] List.mem_map List.map_inj_left List.map_map

namespace dafny_freshenProof
set_option autoImplicit false
open HOL
open dafny_ast (exp lhs_exp member_decl member_name program rhs_exp statement)
open dafny_evaluate (assign_value assign_values dec_clock evaluate_exp evaluate_exps evaluate_program evaluate_rhs_exp evaluate_rhs_exps evaluate_stmt)
open dafny_freshen (add_fresh freshen_exp freshen_exps freshen_lhs_exp freshen_lhs_exps freshen_member freshen_program freshen_rhs_exp freshen_rhs_exps freshen_stmt lookup map_add_fresh)
open dafny_semanticPrimitives (error_result exp_result get_member get_member_aux push_locals read_local sem_env state stmt_result stop update_local update_local_aux value)
open mlint (num_to_str)
open mlstring (implode mlstring strcat)

/- HOL4: ∀v v' n ms. v ≠ v' ⇒ lookup ((v,n)::ms) v' = lookup ms v' -/
theorem lookup_not_head {α : Type} [Nonempty α] (v : α) (v' : α) (n : Nat) (ms : List (α × Nat)) :
    ¬v = v' → lookup ((v, n) :: ms) v' = lookup ms v' := by
  hol4 ⟨v v' n ms⟩ (rpt strip_tac
  \\ gvs [lookup_def])
attribute [hol_ss] lookup_not_head

/- HOL4: ∀v n ms. lookup ((v,n)::ms) v = «v» ^ toString n -/
theorem lookup_head {α : Type} [Nonempty α] (v : α) (n : Nat) (ms : List (α × Nat)) :
    lookup ((v, n) :: ms) v = strcat (implode (lit "v")) (num_to_str n) := by
  hol4 ⟨v n ms⟩ (rpt strip_tac
  \\ gvs [lookup_def])
attribute [hol_ss] lookup_head

/- HOL4: ¬MEM snam xs ⇒ MAP (lookup ((snam,tnum)::ms)) xs = MAP (lookup ms) xs -/
theorem not_mem_map_lookup {α : Type} [Nonempty α] (snam : α) (xs : List α) (tnum : Nat) (ms : List (α × Nat)) :
    ¬MEM snam xs → MAP (lookup ((snam, tnum) :: ms)) xs = MAP (lookup ms) xs := by
  hol4 ⟨⟩ (Induct_on xs
  \\ gvs [])
attribute [hol_ss] not_mem_map_lookup

/- HOL4: ∀xs ys. ys = REVERSE xs ⇒ LENGTH ys = LENGTH xs -/
theorem REVERSE_LENGTH {α : Type} [Nonempty α] (xs : List α) (ys : List α) :
    ys = REVERSE xs → LENGTH ys = LENGTH xs := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [])

/- HOL4: ALL_DISTINCT (x ++ y) ⇔ ALL_DISTINCT (y ++ x) -/
theorem ALL_DISTINCT_APPEND_COMM {α : Type} [Nonempty α] (x : List α) (y : List α) :
    ALL_DISTINCT (APPEND x y) = ALL_DISTINCT (APPEND y x) := by
  hol4 ⟨⟩ (eq_tac
  \\ gvs [ALL_DISTINCT_APPEND]
  \\ rpt strip_tac
  \\ res_tac)

/- HOL4: ALL_DISTINCT (REVERSE xs ++ REVERSE ys) ⇔ ALL_DISTINCT (xs ++ ys) -/
theorem distinct_reverse_append {α : Type} [Nonempty α] (xs : List α) (ys : List α) :
    ALL_DISTINCT (APPEND (REVERSE xs) (REVERSE ys)) = ALL_DISTINCT (APPEND xs ys) := by
  hol4 ⟨⟩ (gvs [ALL_DISTINCT_APPEND])

/- HOL4: MAP FST m = REVERSE ns ⇒ ∀n. MEM n ns ⇒ MEM n (MAP FST m) -/
theorem map_fst_reverse_imp {β α : Type} [Nonempty β] [Nonempty α] (m : List (α × β)) (ns : List α) :
    MAP Prod.fst m = REVERSE ns → ∀ (n : α), MEM n ns → MEM n (MAP Prod.fst m) := by
  hol4 ⟨⟩ (gvs [])

/- HOL4: EVERY (λi. i < ub) xs ∧ ub ≤ ub' ⇒ EVERY (λi. i < ub') xs -/
theorem every_less_weaken (ub : Nat) (xs : List Nat) (ub' : Nat) :
    EVERY (fun i => i < ub) xs ∧ ub ≤ ub' → EVERY (fun i => i < ub') xs := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ irule EVERY_MONOTONIC
  \\ qexists_tac (fun i => i < ub)
  \\ gvs [])

/- HOL4: SORTED $> (x::xs) ⇒ ¬MEM x xs -/
theorem sorted_desc_cons_not_mem (x : Nat) (xs : List Nat) : SORTED GT.gt (x :: xs) → ¬MEM x xs := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [greater_sorted_eq]
  \\ rpt strip_tac
  \\ res_tac
  \\ gvs [])

/- HOL4: ∀x xs. SORTED $> (x::xs) ⇒ EVERY (λi. i < x) xs -/
theorem SORTED_DESC_EVERY (x : Nat) (xs : List Nat) : SORTED GT.gt (x :: xs) → EVERY (fun i => i < x) xs := by
  hol4 ⟨x xs⟩ (Induct_on xs
  \\ rpt strip_tac
  \\ gvs []
  \\ first_x_assum drule
  \\ rpt strip_tac
  \\ gvs []
  \\ irule MONO_EVERY
  \\ qexists_tac (fun i => i < h)
  \\ gvs [])

/- HOL4: ∀xs ys zs. UNZIP xs = (ys,zs) ⇒ LENGTH ys = LENGTH zs -/
theorem UNZIP_LENGTH {β α : Type} [Nonempty β] [Nonempty α] (xs : List (α × β)) (ys : List α) (zs : List β) :
    UNZIP xs = (ys, zs) → LENGTH ys = LENGTH zs := by
  hol4 ⟨xs ys zs⟩ (Induct
  \\ gvs [])

/- HOL4: snam ≠ var ⇒ lookup ((snam,tnum)::m) var = lookup m var -/
theorem lookup_pop {α : Type} [Nonempty α] (snam : α) (var : α) (tnum : Nat) (m : List (α × Nat)) :
    ¬snam = var → lookup ((snam, tnum) :: m) var = lookup m var := by
  hol4 ⟨⟩ (gvs [lookup_def])

/- HOL4: ∀n m₁ m₀. MEM n (MAP FST m₁) ⇒ lookup (m₁ ++ m₀) n = lookup m₁ n -/
theorem lookup_append_eq {α : Type} [Nonempty α] (n : α) (m₁ : List (α × Nat)) (m₀ : List (α × Nat)) :
    MEM n (MAP Prod.fst m₁) → lookup (APPEND m₁ m₀) n = lookup m₁ n := by
  hol4 ⟨n m₁ m₀⟩ (rpt strip_tac
  \\ gvs [lookup_def, ALOOKUP_APPEND]
  \\ Cases_on (ALOOKUP m₁ n)
  \\ gvs [ALOOKUP_NONE])

/- HOL4: ¬MEM n (MAP FST m₁) ⇒ lookup (m₁ ++ [(n,cnt)] ++ m₀) n = «v» ^ toString cnt -/
theorem not_mem_lookup_append_eq {α : Type} [Nonempty α] (n : α) (m₁ : List (α × Nat)) (cnt : Nat) (m₀ : List (α × Nat)) :
    ¬MEM n (MAP Prod.fst m₁) →
      lookup (APPEND (APPEND m₁ [(n, cnt)]) m₀) n = strcat (implode (lit "v")) (num_to_str cnt) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [lookup_def, ALOOKUP_APPEND]
  \\ hol_have (ALOOKUP m₁ n = none) by_ (gvs [ALOOKUP_NONE])
  \\ simp_ [])

/- HOL4: ∀ns m₁ m₀. (∀n. MEM n ns ⇒ MEM n (MAP FST m₁)) ⇒ MAP (lookup (m₁ ++ m₀)) ns = MAP (lookup m₁) ns -/
theorem gen_map_lookup_append_eq {α : Type} [Nonempty α] (ns : List α) (m₁ : List (α × Nat)) (m₀ : List (α × Nat)) :
    (∀ (n : α), MEM n ns → MEM n (MAP Prod.fst m₁)) →
      MAP (lookup (APPEND m₁ m₀)) ns = MAP (lookup m₁) ns := by
  hol4 ⟨ns m₁ m₀⟩ (rpt strip_tac
  \\ irule MAP_CONG
  \\ gvs []
  \\ metis_tac [lookup_append_eq])

/- HOL4: MAP FST m₁ = REVERSE ns ⇒ MAP (lookup (m₁ ++ m₀)) ns = MAP (lookup m₁) ns -/
theorem map_lookup_append_eq {α : Type} [Nonempty α] (m₁ : List (α × Nat)) (ns : List α) (m₀ : List (α × Nat)) :
    MAP Prod.fst m₁ = REVERSE ns → MAP (lookup (APPEND m₁ m₀)) ns = MAP (lookup m₁) ns := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ irule gen_map_lookup_append_eq
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: ¬MEM snam (MAP FST ms) ∧ ALL_DISTINCT (MAP FST ms) ⇒ MAP (lookup ((snam,tnum)::ms)) (MAP FST ms) = MAP (lookup ms) (MAP FST ms) -/
theorem distinct_names_map_lookup {α : Type} [Nonempty α] (snam : α) (ms : List (α × Nat)) (tnum : Nat) :
    ¬MEM snam (MAP Prod.fst ms) ∧ ALL_DISTINCT (MAP Prod.fst ms) →
      MAP (lookup ((snam, tnum) :: ms)) (MAP Prod.fst ms) = MAP (lookup ms) (MAP Prod.fst ms) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [])

/- HOL4: ALL_DISTINCT (MAP FST m) ⇒ MAP (lookup m) (MAP FST m) = MAP (λi. «v» ^ toString i) (MAP SND m) -/
theorem gen_map_lookup_map_tostring {α : Type} [Nonempty α] (m : List (α × Nat)) :
    ALL_DISTINCT (MAP Prod.fst m) →
      MAP (lookup m) (MAP Prod.fst m) = MAP (fun i => strcat (implode (lit "v")) (num_to_str i)) (MAP Prod.snd m) := by
  hol4 ⟨⟩ (Induct_on m
  \\ rpt strip_tac
  \\ gvs []
  \\ (rename1 ((h::m')))
  \\ namedCases_on (h) ["n num"]
  \\ gvs [])

/- HOL4: ∀m₁ ns m₀. MAP FST m₁ = REVERSE ns ∧ ALL_DISTINCT (MAP FST m₁) ⇒ MAP (lookup (m₁ ++ m₀)) ns = MAP (λi. «v» ^ toString i) (REVERSE (MAP SND m₁)) -/
theorem map_lookup_map_tostring {α : Type} [Nonempty α] (m₁ : List (α × Nat)) (ns : List α) (m₀ : List (α × Nat)) :
    MAP Prod.fst m₁ = REVERSE ns ∧ ALL_DISTINCT (MAP Prod.fst m₁) →
      MAP (lookup (APPEND m₁ m₀)) ns =
        MAP (fun i => strcat (implode (lit "v")) (num_to_str i)) (REVERSE (MAP Prod.snd m₁)) := by
  hol4 ⟨m₁ ns m₀⟩ (rpt strip_tac
  \\ drule gen_map_lookup_map_tostring
  \\ strip_tac
  \\ drule map_fst_reverse_imp
  \\ strip_tac
  \\ drule map_lookup_append_eq
  \\ disch_then (qspecl_then [m₀] assume_tac)
  \\ gvs []
  \\ hol_have (ns = REVERSE (MAP Prod.fst m₁)) by_ gvs []
  \\ first_x_assum kall_tac
  \\ gvs [MAP_REVERSE])

/- HOL4: ALL_DISTINCT xs ⇒ ALL_DISTINCT (MAP (λi. «v» ^ toString i) xs) -/
theorem distinct_nums_names (xs : List Nat) :
    ALL_DISTINCT xs → ALL_DISTINCT (MAP (fun i => strcat (implode (lit "v")) (num_to_str i)) xs) := by
  hol4 ⟨⟩ (strip_tac
  \\ irule ALL_DISTINCT_MAP_INJ
  \\ rw_ [mlstring_common_prefix, num_to_str_11])

/- HOL4: ALL_DISTINCT (xs ++ ys) ⇒ ALL_DISTINCT (MAP (λi. «v» ^ toString i) xs ++ MAP (λi. «v» ^ toString i) ys) -/
theorem distinct_nums_names_append (xs : List Nat) (ys : List Nat) :
    ALL_DISTINCT (APPEND xs ys) →
      ALL_DISTINCT
        (APPEND (MAP (fun i => strcat (implode (lit "v")) (num_to_str i)) xs)
          (MAP (fun i => strcat (implode (lit "v")) (num_to_str i)) ys)) := by
  hol4 ⟨⟩ (strip_tac
  \\ rewrite_tac [GSYM List.map_append]
  \\ gvs [distinct_nums_names])

/- HOL4: map_inv ((snam,tnum)::ms) cnt ⇒ map_inv ms tnum -/
theorem map_inv_pair_pop (snam : mlstring) (tnum : Nat) (ms : List (mlstring × Nat)) (cnt : Nat) :
    map_inv ((snam, tnum) :: ms) cnt → map_inv ms tnum := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [map_inv_def]
  \\ drule SORTED_TL
  \\ strip_tac
  \\ gvs []
  \\ drule SORTED_DESC_EVERY
  \\ gvs [])

/- HOL4: map_inv (m::ms) cnt ⇒ map_inv ms cnt -/
theorem map_inv_pop (m : mlstring × Nat) (ms : List (mlstring × Nat)) (cnt : Nat) :
    map_inv (m :: ms) cnt → map_inv ms cnt := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [map_inv_def]
  \\ drule SORTED_TL
  \\ strip_tac
  \\ gvs [])

/- HOL4: map_inv (m::ms) cnt ⇒ ∃snam tnum. m = (snam,tnum) ∧ tnum < cnt -/
theorem map_inv_cons (m : mlstring × Nat) (ms : List (mlstring × Nat)) (cnt : Nat) :
    map_inv (m :: ms) cnt → ∃ snam tnum, m = (snam, tnum) ∧ tnum < cnt := by
  hol4 ⟨⟩ (PairCases_on m
  \\ rpt strip_tac
  \\ gvs [map_inv_def])

/- HOL4: ∀m cnt cnt'. map_inv m cnt ∧ cnt ≤ cnt' ⇒ map_inv m cnt' -/
theorem map_inv_mono (m : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) :
    map_inv m cnt ∧ cnt ≤ cnt' → map_inv m cnt' := by
  hol4 ⟨m cnt cnt'⟩ (rpt strip_tac
  \\ gvs [map_inv_def]
  \\ irule MONO_EVERY
  \\ qexists_tac (fun i => i < cnt)
  \\ gvs [])

/- HOL4: ∀m tnum var. map_inv m tnum ⇒ lookup m var ≠ «v» ^ toString tnum -/
theorem map_inv_lookup_neq (m : List (mlstring × Nat)) (tnum : Nat) (var : mlstring) :
    map_inv m tnum → ¬lookup m var = strcat (implode (lit "v")) (num_to_str tnum) := by
  hol4 ⟨m tnum var⟩ (Induct_on m
  \\ rpt strip_tac
  >- (gvs [lookup_def, strcat_thm]
      \\ Cases_on (num_to_str tnum)
      \\ drule mlint.num_to_str_not_nil
      \\ gvs [HOL.lit])
  \\ drule map_inv_cons
  \\ rpt strip_tac
  \\ gvs []
  \\ drule map_inv_pop
  \\ strip_tac
  \\ first_x_assum drule
  \\ disch_then (qspecl_then [var] assume_tac)
  \\ Cases_on (snam = var)
  \\ gvs [lookup_def, mlstring_common_prefix, num_to_str_11])

/- HOL4: map_inv m cnt ⇒ ALL_DISTINCT (MAP SND m) -/
theorem map_inv_distinct (m : List (mlstring × Nat)) (cnt : Nat) :
    map_inv m cnt → ALL_DISTINCT (MAP Prod.snd m) := by
  hol4 ⟨⟩ (Induct_on m
  \\ rpt strip_tac
  \\ gvs [map_inv_def]
  \\ drule SORTED_TL
  \\ strip_tac
  \\ gvs [sorted_desc_cons_not_mem])

/- HOL4: ∀xs ys zs. locals_rel xs ys zs ⇒ LENGTH xs = LENGTH ys ∧ LENGTH ys = LENGTH zs -/
theorem locals_rel_length {β α : Type} [Nonempty β] [Nonempty α] (xs : List (α × β)) (ys : List (α × Nat)) (zs : List (mlstring × β)) :
    locals_rel xs ys zs → LENGTH xs = LENGTH ys ∧ LENGTH ys = LENGTH zs := by
  hol4 ⟨xs ys zs⟩ (recInduct locals_rel_ind
  \\ gvs [locals_rel_def])

/- HOL4: ∀n xs ys zs. locals_rel xs ys zs ⇒ locals_rel (DROP n xs) (DROP n ys) (DROP n zs) -/
theorem locals_rel_drop {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) (xs : List (α × β)) (ys : List (α × Nat)) (zs : List (mlstring × β)) :
    locals_rel xs ys zs → locals_rel (DROP n xs) (DROP n ys) (DROP n zs) := by
  hol4 ⟨n xs ys zs⟩ (Induct
  \\ gvs []
  \\ rpt strip_tac
  \\ namedCases_on (xs) ["", "x xs'"]
  \\ namedCases_on (ys) ["", "y ys'"]
  \\ namedCases_on (zs) ["", "z zs'"]
  \\ gvs [locals_rel_def]
  \\ PairCases_on x
  \\ PairCases_on y
  \\ PairCases_on z
  \\ gvs [locals_rel_def])

/- HOL4: ∀xs' ys' zs' xs ys zs. locals_rel xs' ys' zs' ∧ locals_rel xs ys zs ⇒ locals_rel (xs' ++ xs) (ys' ++ ys) (zs' ++ zs) -/
theorem locals_rel_append {β α : Type} [Nonempty β] [Nonempty α] (xs' : List (α × β)) (ys' : List (α × Nat)) (zs' : List (mlstring × β)) (xs : List (α × β)) (ys : List (α × Nat)) (zs : List (mlstring × β)) :
    locals_rel xs' ys' zs' ∧ locals_rel xs ys zs → locals_rel (APPEND xs' xs) (APPEND ys' ys) (APPEND zs' zs) := by
  hol4 ⟨xs' ys' zs' xs ys zs⟩ (recInduct locals_rel_ind
  \\ rpt strip_tac
  \\ gvs [locals_rel_def])

/- HOL4: ∀sl ss ml ms tl ts. locals_rel (sl::ss) (ml::ms) (tl::ts) ⇒ locals_rel ss ms ts -/
theorem locals_rel_pop {β α : Type} [Nonempty β] [Nonempty α] (sl : α × β) (ss : List (α × β)) (ml : α × Nat) (ms : List (α × Nat)) (tl : mlstring × β) (ts : List (mlstring × β)) :
    locals_rel (sl :: ss) (ml :: ms) (tl :: ts) → locals_rel ss ms ts := by
  hol4 ⟨sl ss ml ms tl ts⟩ (rpt strip_tac
  \\ PairCases_on sl
  \\ PairCases_on ml
  \\ PairCases_on tl
  \\ gvs [locals_rel_def])

/- HOL4: ∀ss ms ts old v cnt. locals_rel ss ms ts ⇒ locals_rel ((old,v)::ss) ((old,cnt)::ms) ((lookup ((old,cnt)::ms) old,v)::ts) -/
theorem locals_rel_push {β α : Type} [Nonempty β] [Nonempty α] (ss : List (α × β)) (ms : List (α × Nat)) (ts : List (mlstring × β)) (old : α) (v : β) (cnt : Nat) :
    locals_rel ss ms ts → locals_rel ((old, v) :: ss) ((old, cnt) :: ms) ((lookup ((old, cnt) :: ms) old, v) :: ts) := by
  hol4 ⟨ss ms ts old v cnt⟩ (gvs [locals_rel_def, lookup_def])

/- HOL4: ∀vs m. ALL_DISTINCT (MAP FST m) ∧ LENGTH vs = LENGTH m ⇒ locals_rel (ZIP (MAP FST m,vs)) m (ZIP (MAP (lookup m) (MAP FST m),vs)) -/
theorem locals_rel_from_map (vs : List (Option value)) (m : List (mlstring × Nat)) :
    ALL_DISTINCT (MAP Prod.fst m) ∧ LENGTH vs = LENGTH m →
      locals_rel (ZIP (MAP Prod.fst m, vs)) m (ZIP (MAP (lookup m) (MAP Prod.fst m), vs)) := by
  hol4 ⟨vs m⟩ (Induct_on m
  \\ rpt strip_tac
  \\ gvs [locals_rel_def]
  \\ (rename1 (lookup (m::ms)))
  \\ namedCases_on (m) ["snam tnum"]
  \\ Cases_on vs
  \\ gvs [locals_rel_def]
  \\ drule distinct_names_map_lookup
  \\ gvs [])

/- HOL4: ∀ss m ts var val cnt. locals_rel ss m ts ∧ map_inv m cnt ∧ read_local ss var = SOME val ⇒ read_local ts (lookup m var) = SOME val -/
theorem locals_rel_read_local {α : Type} [Nonempty α] (ss : List (mlstring × Option α)) (m : List (mlstring × Nat)) (ts : List (mlstring × Option α)) (var : mlstring) (val : α) (cnt : Nat) :
    locals_rel ss m ts ∧ map_inv m cnt ∧ read_local ss var = some val → read_local ts (lookup m var) = some val := by
  hol4 ⟨ss m ts var val cnt⟩ (recInduct locals_rel_ind
  \\ rpt strip_tac
  \\ gvs [locals_rel_def, read_local_def]
  \\ (rename1 (lookup ((snam,tnum)::m')))
  \\ Cases_on (snam = var)
  \\ gvs []
  \\ gvs [lookup_pop]
  \\ (drule map_inv_pair_pop
      \\ disch_then assume_tac)
  \\ drule map_inv_lookup_neq
  \\ disch_then (qspecl_then [var] assume_tac)
  \\ gvs []
  \\ first_x_assum drule_all
  \\ gvs [])

/- HOL4: ∀s t m m_old m_prev cnt ns vals.
    state_rel s t m m_old m_prev cnt ∧ OPT_MMAP (read_local s.locals) ns = SOME vals ⇒ OPT_MMAP (read_local t.locals) (MAP (lookup m) ns) = SOME vals -/
theorem opt_mmap_read_local (s : state) (t : state) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (ns : List mlstring) (vals : List value) :
    state_rel s t m m_old m_prev cnt ∧ OPT_MMAP (read_local (state.locals s)) ns = some vals →
      OPT_MMAP (read_local (state.locals t)) (MAP (lookup m) ns) = some vals := by
  hol4 ⟨s t m m_old m_prev cnt ns vals⟩ ((gen_tac
                                          \\ gen_tac
                                          \\ gen_tac
                                          \\ gen_tac
                                          \\ gen_tac
                                          \\ gen_tac
                                          \\ gen_tac)
  \\ Induct_on ns
  \\ gvs [OPT_MMAP_def, state_rel_def]
  \\ rpt strip_tac
  \\ gvs [AllCaseEqs]
  \\ drule_all locals_rel_read_local
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: add_fresh m cnt old = (cnt',m') ∧ map_inv m cnt ⇒ map_inv m' cnt' -/
theorem add_fresh_map_inv (m : List (mlstring × Nat)) (cnt : Nat) (old : mlstring) (cnt' : Nat) (m' : List (mlstring × Nat)) :
    add_fresh m cnt old = (cnt', m') ∧ map_inv m cnt → map_inv m' cnt' := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [add_fresh_def]
  \\ gvs [map_inv_def]
  \\ drule every_less_weaken
  \\ disch_then (qspecl_then [cnt + 1] assume_tac)
  \\ gvs [greater_sorted_eq, EVERY_MEM])

/- HOL4: ∀m cnt ns cnt' m'. map_add_fresh m cnt ns = (cnt',m') ∧ map_inv m cnt ⇒ map_inv m' cnt' -/
theorem map_add_fresh_map_inv (m : List (mlstring × Nat)) (cnt : Nat) (ns : List mlstring) (cnt' : Nat) (m' : List (mlstring × Nat)) :
    map_add_fresh m cnt ns = (cnt', m') ∧ map_inv m cnt → map_inv m' cnt' := by
  hol4 ⟨m cnt ns cnt' m'⟩ (Induct_on ns
  \\ rpt strip_tac
  \\ gvs [map_add_fresh_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ drule add_fresh_map_inv
  \\ strip_tac
  \\ gvs []
  \\ first_x_assum drule
  \\ gvs [])

/- HOL4: ∀ns m m' cnt cnt'. map_add_fresh m cnt ns = (cnt',m') ⇒ cnt ≤ cnt' -/
theorem map_add_fresh_mono (ns : List mlstring) (m : List (mlstring × Nat)) (m' : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) :
    map_add_fresh m cnt ns = (cnt', m') → cnt ≤ cnt' := by
  hol4 ⟨ns m m' cnt cnt'⟩ (Induct
  \\ gvs [map_add_fresh_def]
  \\ rpt strip_tac
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ res_tac
  \\ gvs [add_fresh_def])

/- HOL4: ∀m cnt ns cnt' m'. map_add_fresh m cnt ns = (cnt',m') ∧ ALL_DISTINCT (MAP FST m ++ ns) ⇒ ALL_DISTINCT (MAP FST m') -/
theorem map_add_fresh_distinct (m : List (mlstring × Nat)) (cnt : Nat) (ns : List mlstring) (cnt' : Nat) (m' : List (mlstring × Nat)) :
    map_add_fresh m cnt ns = (cnt', m') ∧ ALL_DISTINCT (APPEND (MAP Prod.fst m) ns) → ALL_DISTINCT (MAP Prod.fst m') := by
  hol4 ⟨m cnt ns cnt' m'⟩ (Induct_on ns
  \\ rpt strip_tac
  \\ gvs [map_add_fresh_def, add_fresh_def]
  \\ first_x_assum drule
  \\ impl_tac
  \\ gvs []
  \\ (rename1 (map_add_fresh ((n,_)::_)))
  \\ gvs [ALL_DISTINCT_APPEND]
  \\ (CCONTR_TAC
      \\ pop_assum assume_tac)
  \\ first_x_assum drule
  \\ gvs [])

/- HOL4: ∀m cnt ns cnt' ms' m'. map_add_fresh m cnt ns = (cnt',m') ⇒ LENGTH m' = LENGTH m + LENGTH ns -/
theorem map_add_fresh_len {α : Type} [Nonempty α] (m : List (mlstring × Nat)) (cnt : Nat) (ns : List mlstring) (cnt' : Nat) (ms' : α) (m' : List (mlstring × Nat)) :
    map_add_fresh m cnt ns = (cnt', m') → LENGTH m' = LENGTH m + LENGTH ns := by
  hol4 ⟨m cnt ns cnt' ms' m'⟩ (Induct_on ns
  \\ rpt strip_tac
  \\ gvs [map_add_fresh_def, add_fresh_def]
  \\ res_tac
  \\ gvs [])

/- HOL4: ∀m cnt ns cnt' m'. map_add_fresh m cnt ns = (cnt',m') ⇒ ∃m₁. m' = m₁ ++ m ∧ MAP FST m₁ = REVERSE ns -/
theorem map_add_fresh_exists (m : List (mlstring × Nat)) (cnt : Nat) (ns : List mlstring) (cnt' : Nat) (m' : List (mlstring × Nat)) :
    map_add_fresh m cnt ns = (cnt', m') → ∃ m₁, m' = APPEND m₁ m ∧ MAP Prod.fst m₁ = REVERSE ns := by
  hol4 ⟨m cnt ns cnt' m'⟩ (Induct_on ns
  \\ rpt strip_tac
  \\ gvs [map_add_fresh_def, add_fresh_def]
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs []
  \\ qexists_tac (m₁ ++ [(h, cnt)])
  \\ gvs [])

/- HOL4: map_add_fresh m₀ cnt ns = (cnt',m') ∧ map_inv m₀ cnt ⇒ ∃m₁. m' = m₁ ++ m₀ ∧ MAP FST m₁ = REVERSE ns ∧ ALL_DISTINCT (MAP SND m₀ ++ MAP SND m₁) -/
theorem map_add_fresh_imp (m₀ : List (mlstring × Nat)) (cnt : Nat) (ns : List mlstring) (cnt' : Nat) (m' : List (mlstring × Nat)) :
    map_add_fresh m₀ cnt ns = (cnt', m') ∧ map_inv m₀ cnt →
      ∃ m₁, m' = APPEND m₁ m₀ ∧ MAP Prod.fst m₁ = REVERSE ns ∧ ALL_DISTINCT (APPEND (MAP Prod.snd m₀) (MAP Prod.snd m₁)) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule map_add_fresh_map_inv
  \\ impl_tac
  >- (gvs [map_inv_def])
  \\ strip_tac
  \\ drule map_add_fresh_exists
  \\ rpt strip_tac
  \\ gvs []
  \\ drule map_inv_distinct
  \\ strip_tac
  \\ gvs [ALL_DISTINCT_APPEND_COMM])

/- HOL4: ∀names m m' cnt cnt'. map_add_fresh m cnt names = (cnt',m') ∧ map_inv m cnt ∧ ALL_DISTINCT names ⇒ ALL_DISTINCT (MAP (lookup m') names) -/
theorem map_add_fresh_all_distinct (names : List mlstring) (m : List (mlstring × Nat)) (m' : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) :
    map_add_fresh m cnt names = (cnt', m') ∧ map_inv m cnt ∧ ALL_DISTINCT names → ALL_DISTINCT (MAP (lookup m') names) := by
  hol4 ⟨names m m' cnt cnt'⟩ (rpt strip_tac
  \\ drule_all map_add_fresh_imp
  \\ rpt strip_tac
  \\ gvs [map_inv_def]
  \\ gvs [map_lookup_map_tostring]
  \\ gvs [ALL_DISTINCT_APPEND, MAP_REVERSE, distinct_nums_names])

/- HOL4: helper -/
theorem REVERSE_REPLICATE {α : Type} (n : Nat) (x : α) : REVERSE (REPLICATE n x) = REPLICATE n x := by
  have z : ∀ k, REPLICATE k x = List.replicate k x := by
    intro k; induction k <;> simp [REPLICATE, List.replicate_succ, *]
  simp only [z]; exact List.reverse_replicate

/- HOL4: helper -/
theorem REVERSE_ZIP {β α : Type} (l1 : List α) (l2 : List β) (h : LENGTH l1 = LENGTH l2) :
    REVERSE (ZIP (l1, l2)) = ZIP (REVERSE l1, REVERSE l2) := by
  have z : ∀ (a : List α) (b : List β), ZIP (a, b) = List.zip a b := by
    intro a; induction a <;> intro b <;> cases b <;> simp [ZIP, *]
  simp only [z]; exact List.reverse_zipWith h

/- HOL4: ∀ins in_vs cnt m.
    map_add_fresh [] 0 (MAP FST ins) = (cnt,m) ∧ ALL_DISTINCT (MAP FST ins) ∧ LENGTH ins = LENGTH in_vs ⇒
    locals_rel (REVERSE (ZIP (MAP FST ins,MAP SOME in_vs))) m (REVERSE (ZIP (MAP (lookup m) (MAP FST ins),MAP SOME in_vs))) -/
theorem map_add_fresh_ins_locals_rel {α : Type} [Nonempty α] (ins : List (mlstring × α)) (in_vs : List value) (cnt : Nat) (m : List (mlstring × Nat)) :
    map_add_fresh [] 0 (MAP Prod.fst ins) = (cnt, m) ∧ ALL_DISTINCT (MAP Prod.fst ins) ∧ LENGTH ins = LENGTH in_vs →
      locals_rel (REVERSE (ZIP (MAP Prod.fst ins, MAP some in_vs))) m
        (REVERSE (ZIP (MAP (lookup m) (MAP Prod.fst ins), MAP some in_vs))) := by
  hol4 ⟨ins in_vs cnt m⟩ (rpt strip_tac
  \\ (drule map_add_fresh_distinct
      \\ disch_then assume_tac)
  \\ gvs []
  \\ drule map_add_fresh_len
  \\ strip_tac
  \\ gvs []
  \\ drule locals_rel_from_map
  \\ disch_then (qspecl_then [(REVERSE (MAP some in_vs))] mp_tac)
  \\ strip_tac
  \\ gvs []
  \\ drule map_add_fresh_exists
  \\ rpt strip_tac
  \\ gvs []
  \\ gvs [MAP_REVERSE, REVERSE_ZIP])

/- HOL4: ∀ins in_vs cnt₁ m outs cnt₂ m'.
    map_add_fresh [] 0 (MAP FST ins) = (cnt₁,m) ∧ map_add_fresh m cnt₁ (MAP FST outs) = (cnt₂,m') ∧ ALL_DISTINCT (MAP FST ins ++ MAP FST outs) ∧
    LENGTH ins = LENGTH in_vs ⇒
    locals_rel (REVERSE (ZIP (MAP FST ins,MAP SOME in_vs) ++ ZIP (MAP FST outs,REPLICATE (LENGTH outs) NONE))) m'
      (REVERSE (ZIP (MAP (lookup m) (MAP FST ins),MAP SOME in_vs) ++ ZIP (MAP (lookup m') (MAP FST outs),REPLICATE (LENGTH outs) NONE))) -/
theorem map_add_fresh_ins_outs_locals_rel {β α : Type} [Nonempty β] [Nonempty α] (ins : List (mlstring × α)) (in_vs : List value) (cnt₁ : Nat) (m : List (mlstring × Nat)) (outs : List (mlstring × β)) (cnt₂ : Nat) (m' : List (mlstring × Nat)) :
    map_add_fresh [] 0 (MAP Prod.fst ins) = (cnt₁, m) ∧
        map_add_fresh m cnt₁ (MAP Prod.fst outs) = (cnt₂, m') ∧
          ALL_DISTINCT (APPEND (MAP Prod.fst ins) (MAP Prod.fst outs)) ∧ LENGTH ins = LENGTH in_vs →
      locals_rel
        (REVERSE
          (APPEND (ZIP (MAP Prod.fst ins, MAP some in_vs)) (ZIP (MAP Prod.fst outs, REPLICATE (LENGTH outs) none))))
        m'
        (REVERSE
          (APPEND (ZIP (MAP (lookup m) (MAP Prod.fst ins), MAP some in_vs))
            (ZIP (MAP (lookup m') (MAP Prod.fst outs), REPLICATE (LENGTH outs) none)))) := by
  hol4 ⟨ins in_vs cnt₁ m outs cnt₂ m'⟩ (rpt strip_tac
  \\ gvs [ALL_DISTINCT_APPEND]
  \\ drule_all map_add_fresh_ins_locals_rel
  \\ strip_tac
  \\ drule map_add_fresh_exists
  \\ rpt strip_tac
  \\ (rename1 (m' = m₁ ++ m))
  \\ hol_have (LENGTH m₁ = LENGTH outs) by_ metis_tac [List.length_map, List.length_reverse]
  \\ with_thm locals_rel_from_map (qspecl_then [(REPLICATE (LENGTH outs) none), m₁] mp_tac)
  \\ strip_tac
  \\ gvs []
  \\ qpat_x_assum (locals_rel _ m _) mp_tac
  \\ drule locals_rel_append
  \\ rpt strip_tac
  \\ first_x_assum drule
  \\ strip_tac
  \\ gvs [List.reverse_append, REVERSE_REPLICATE, MAP_REVERSE, REVERSE_ZIP]
  \\ (drule map_fst_reverse_imp
      \\ disch_then assume_tac)
  \\ drule map_lookup_append_eq
  \\ disch_then (qspecl_then [m] assume_tac)
  \\ gvs [])

/- HOL4: ∀xs m m' cnt cnt'. map_add_fresh m cnt xs = (cnt',m') ⇒ m = DROP (LENGTH xs) m' -/
theorem map_add_fresh_drop (xs : List mlstring) (m : List (mlstring × Nat)) (m' : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) :
    map_add_fresh m cnt xs = (cnt', m') → m = DROP (LENGTH xs) m' := by
  hol4 ⟨xs m m' cnt cnt'⟩ (Induct
  \\ gvs [map_add_fresh_def, add_fresh_def]
  \\ qx_gen_tac h
  \\ rpt strip_tac
  \\ drule map_add_fresh_exists
  \\ rpt strip_tac
  \\ gvs []
  \\ hol_have (LENGTH xs = LENGTH m₁) by_ metis_tac [List.length_map, List.length_reverse]
  \\ gvs [List.drop_append])

/- HOL4: (∀m m_old m_prev cnt e cnt' e'. freshen_exp m m_old m_prev cnt e = (cnt',e') ⇒ cnt ≤ cnt') ∧
  ∀m m_old m_prev cnt es cnt' es'. freshen_exps m m_old m_prev cnt es = (cnt',es') ⇒ cnt ≤ cnt' -/
theorem freshen_exp_mono :
    (∀ (m m_old m_prev : List (mlstring × Nat)) (cnt : Nat) (e : exp) (cnt' : Nat) (e' : exp),
        freshen_exp m m_old m_prev cnt e = (cnt', e') → cnt ≤ cnt') ∧
      ∀ (m m_old m_prev : List (mlstring × Nat)) (cnt : Nat) (es : List exp) (cnt' : Nat) (es' : List exp),
        freshen_exps m m_old m_prev cnt es = (cnt', es') → cnt ≤ cnt' := by
  hol4 ⟨⟩ (recInduct freshen_exp_ind
  \\ rpt strip_tac
  \\ gvs [freshen_exp_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ imp_res_tac map_add_fresh_mono
  \\ gvs [add_fresh_def, List.attach_map_val, UNZIP_MAP]
  \\ imp_res_tac map_add_fresh_mono
  \\ simp_ [])

/- HOL4: ∀m m_old m_prev cnt lhs cnt' lhs'. freshen_lhs_exp m m_old m_prev cnt lhs = (cnt',lhs') ⇒ cnt ≤ cnt' -/
theorem freshen_lhs_exp_mono (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (lhs : lhs_exp) (cnt' : Nat) (lhs' : lhs_exp) :
    freshen_lhs_exp m m_old m_prev cnt lhs = (cnt', lhs') → cnt ≤ cnt' := by
  hol4 ⟨m m_old m_prev cnt lhs cnt' lhs'⟩ (Cases_on lhs
  \\ rpt strip_tac
  \\ gvs [freshen_lhs_exp_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ imp_res_tac freshen_exp_mono
  \\ gvs [])

/- HOL4: ∀m m_old m_prev cnt lhss cnt' lhss'. freshen_lhs_exps m m_old m_prev cnt lhss = (cnt',lhss') ⇒ cnt ≤ cnt' -/
theorem freshen_lhs_exps_mono (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (lhss : List lhs_exp) (cnt' : Nat) (lhss' : List lhs_exp) :
    freshen_lhs_exps m m_old m_prev cnt lhss = (cnt', lhss') → cnt ≤ cnt' := by
  hol4 ⟨m m_old m_prev cnt lhss cnt' lhss'⟩ (Induct_on lhss
  \\ rpt strip_tac
  \\ gvs [freshen_lhs_exps_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ imp_res_tac freshen_lhs_exp_mono
  \\ res_tac
  \\ gvs [])

/- HOL4: ∀m m_old m_prev cnt rhs cnt' rhs'. freshen_rhs_exp m m_old m_prev cnt rhs = (cnt',rhs') ⇒ cnt ≤ cnt' -/
theorem freshen_rhs_exp_mono (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (rhs : rhs_exp) (cnt' : Nat) (rhs' : rhs_exp) :
    freshen_rhs_exp m m_old m_prev cnt rhs = (cnt', rhs') → cnt ≤ cnt' := by
  hol4 ⟨m m_old m_prev cnt rhs cnt' rhs'⟩ (Cases_on rhs
  \\ rpt strip_tac
  \\ gvs [freshen_rhs_exp_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ imp_res_tac freshen_exp_mono
  \\ gvs [])

/- HOL4: ∀m m_old m_prev cnt rhss cnt' rhss'. freshen_rhs_exps m m_old m_prev cnt rhss = (cnt',rhss') ⇒ cnt ≤ cnt' -/
theorem freshen_rhs_exps_mono (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (rhss : List rhs_exp) (cnt' : Nat) (rhss' : List rhs_exp) :
    freshen_rhs_exps m m_old m_prev cnt rhss = (cnt', rhss') → cnt ≤ cnt' := by
  hol4 ⟨m m_old m_prev cnt rhss cnt' rhss'⟩ (Induct_on rhss
  \\ rpt strip_tac
  \\ gvs [freshen_rhs_exps_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ imp_res_tac freshen_rhs_exp_mono
  \\ res_tac
  \\ gvs [])

/- HOL4: ∀m m_old m_prev cnt stmt cnt' stmt'. freshen_stmt m m_old m_prev cnt stmt = (cnt',stmt') ⇒ cnt ≤ cnt' -/
theorem freshen_stmt_mono (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (stmt : statement) (cnt' : Nat) (stmt' : statement) :
    freshen_stmt m m_old m_prev cnt stmt = (cnt', stmt') → cnt ≤ cnt' := by
  hol4 ⟨m m_old m_prev cnt stmt cnt' stmt'⟩ (Induct_on stmt
  \\ rpt strip_tac
  \\ gvs [freshen_stmt_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ res_tac
  \\ imp_res_tac freshen_exp_mono
  \\ imp_res_tac freshen_rhs_exps_mono
  \\ imp_res_tac freshen_lhs_exps_mono
  \\ gvs [add_fresh_def])

/- HOL4: state_rel s t m m_old m_prev cnt ∧ cnt ≤ cnt' ⇒ state_rel s t m m_old m_prev cnt' -/
theorem state_rel_mono (s : state) (t : state) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) :
    state_rel s t m m_old m_prev cnt ∧ cnt ≤ cnt' → state_rel s t m m_old m_prev cnt' := by
  hol4 ⟨⟩ (gvs [state_rel_def]
  \\ rpt strip_tac
  \\ imp_res_tac map_inv_mono)

/- HOL4: state_rel s t m m_old m_prev cnt ⇒ state_rel (dec_clock s) (dec_clock t) m m_old m_prev cnt -/
theorem state_rel_dec_clock (s : state) (t : state) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) :
    state_rel s t m m_old m_prev cnt → state_rel (dec_clock s) (dec_clock t) m m_old m_prev cnt := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [state_rel_def, dec_clock_def])

/- HOL4: state_rel s t m m_old m_prev cnt ∧ state_rel s' t' m m_old m_prev cnt' ⇒ state_rel s' t' m m_old m_prev cnt -/
theorem state_rel_same_map_imp (s : state) (t : state) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (s' : state) (t' : state) (cnt' : Nat) :
    state_rel s t m m_old m_prev cnt ∧ state_rel s' t' m m_old m_prev cnt' → state_rel s' t' m m_old m_prev cnt := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [state_rel_def])

/- HOL4: ∀names s t m m' m_old m_prev cnt cnt₂ cnt₃ vs.
    state_rel s t m m_old m_prev cnt ∧ map_add_fresh m cnt₂ names = (cnt₃,m') ∧ ALL_DISTINCT names ∧ LENGTH vs = LENGTH names ∧ cnt ≤ cnt₂ ⇒
    state_rel (push_locals s (ZIP (names,vs))) (push_locals t (ZIP (MAP (lookup m') names,vs))) m' m_old m_prev cnt₃ -/
theorem state_rel_push_locals (names : List mlstring) (s : state) (t : state) (m : List (mlstring × Nat)) (m' : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (cnt₂ : Nat) (cnt₃ : Nat) (vs : List value) :
    state_rel s t m m_old m_prev cnt ∧
        map_add_fresh m cnt₂ names = (cnt₃, m') ∧ ALL_DISTINCT names ∧ LENGTH vs = LENGTH names ∧ cnt ≤ cnt₂ →
      state_rel (push_locals s (ZIP (names, vs))) (push_locals t (ZIP (MAP (lookup m') names, vs))) m' m_old m_prev cnt₃ := by
  hol4 ⟨names s t m m' m_old m_prev cnt cnt₂ cnt₃ vs⟩ (Induct
  >- (rpt strip_tac
      \\ gvs [push_locals_def, map_add_fresh_def]
      \\ irule state_rel_mono
      \\ qexists_tac cnt
      \\ gvs [])
  \\ qx_gen_tac name
  \\ rpt strip_tac
  \\ gvs [map_add_fresh_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ drule add_fresh_map_inv
  \\ impl_tac
  >- (irule map_inv_mono
      \\ fs [state_rel_def]
      \\ qexists_tac cnt
      \\ gvs [])
  \\ gvs [add_fresh_def]
  \\ namedCases_on (vs) ["", "v vs'"]
  \\ gvs []
  \\ strip_tac
  \\ gvs [push_locals_cons]
  \\ first_x_assum irule
  \\ simp_ []
  \\ qexists_tac ((name, cnt₂) :: m)
  \\ qexists_tac (cnt₂ + 1)
  \\ reverse conj_tac
  >- (qexists_tac (cnt₂ + 1)
      \\ gvs [])
  \\ drule map_add_fresh_exists
  \\ rpt strip_tac
  \\ gvs []
  \\ hol_have (lookup (m₁ ++ (name, cnt₂) :: m) name = strcat (implode (lit "v")) (num_to_str cnt₂)) by_
       (mp_tac_spec not_mem_lookup_append_eq [name, m₁, cnt₂, m] mp_tac
        \\ gvs [])
  \\ gvs [locals_rel_def, state_rel_def, push_local_def, lookup_def]
  \\ conj_tac
  \\ irule map_inv_mono
  \\ qexists_tac cnt
  \\ gvs [])

/- HOL4: state_rel s₁ t₁ m m_old m_prev cnt ∧ state_rel s₂ t₂ m' m_old m_prev cnt₁ ∧ map_add_fresh m cnt₂ names = (cnt₃,m') ∧ n = LENGTH names ∧ cnt ≤ cnt₁ ⇒
  state_rel (s₂ with locals := DROP n s₂.locals) (t₂ with locals := DROP n t₂.locals) m m_old m_prev cnt₁ -/
theorem state_rel_drop (s₁ : state) (t₁ : state) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (s₂ : state) (t₂ : state) (m' : List (mlstring × Nat)) (cnt₁ : Nat) (cnt₂ : Nat) (names : List mlstring) (cnt₃ : Nat) (n : Nat) :
    state_rel s₁ t₁ m m_old m_prev cnt ∧
        state_rel s₂ t₂ m' m_old m_prev cnt₁ ∧ map_add_fresh m cnt₂ names = (cnt₃, m') ∧ n = LENGTH names ∧ cnt ≤ cnt₁ →
      state_rel { s₂ with locals := DROP n (state.locals s₂) } { t₂ with locals := DROP n (state.locals t₂) } m m_old
        m_prev cnt₁ := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [state_rel_def]
  \\ conj_tac
  >- (imp_res_tac map_add_fresh_drop
      \\ simp_ []
      \\ irule locals_rel_drop
      \\ simp_ [])
  \\ irule map_inv_mono
  \\ first_x_assum irule_at
  \\ simp_ [])

/- HOL4: ∀name members member. get_member_aux name members = SOME member ⇒ get_member_aux name (MAP freshen_member members) = SOME (freshen_member member) -/
theorem get_member_aux_some (name : mlstring) (members : List member_decl) (member : member_decl) :
    get_member_aux name members = some member →
      get_member_aux name (MAP freshen_member members) = some (freshen_member member) := by
  hol4 ⟨name members member⟩ (Induct_on members
  \\ rpt strip_tac
  \\ gvs [get_member_aux_def]
  \\ (rename1 (freshen_member m))
  \\ Cases_on m
  \\ gvs []
  \\ pop_mp
  \\ CASE_TAC
  \\ rpt strip_tac
  \\ gvs [freshen_member_def]
  \\ rpt (pairarg_tac
          \\ gvs []))

/- HOL4: ∀name env member env'. get_member name env.prog = SOME member ∧ env_rel env env' ⇒ get_member name env'.prog = SOME (freshen_member member) -/
theorem get_member_some (name : mlstring) (env : sem_env) (member : member_decl) (env' : sem_env) :
    get_member name (sem_env.prog env) = some member ∧ env_rel env env' →
      get_member name (sem_env.prog env') = some (freshen_member member) := by
  hol4 ⟨name env member env'⟩ (gvs [env_rel_def]
  \\ namedCases_on (env.prog) ["members"]
  \\ namedCases_on (env'.prog) ["members'"]
  \\ rpt strip_tac
  \\ gvs [get_member_def, freshen_program_def]
  \\ drule get_member_aux_some
  \\ gvs [])

/- HOL4: ∀m m_old m_prev cnt es cnt' es'. freshen_exps m m_old m_prev cnt es = (cnt',es') ⇒ LENGTH es = LENGTH es' -/
theorem freshen_exps_len_eq (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (es : List exp) (cnt' : Nat) (es' : List exp) :
    freshen_exps m m_old m_prev cnt es = (cnt', es') → LENGTH es = LENGTH es' := by
  hol4 ⟨m m_old m_prev cnt es cnt' es'⟩ (Induct_on es
  \\ rpt strip_tac
  \\ gvs [freshen_exp_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ res_tac)

/- HOL4: ∀m m_old m_prev cnt rhss cnt' rhss'. freshen_rhs_exps m m_old m_prev cnt rhss = (cnt',rhss') ⇒ LENGTH rhss' = LENGTH rhss -/
theorem freshen_rhs_exp_len_eq (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (rhss : List rhs_exp) (cnt' : Nat) (rhss' : List rhs_exp) :
    freshen_rhs_exps m m_old m_prev cnt rhss = (cnt', rhss') → LENGTH rhss' = LENGTH rhss := by
  hol4 ⟨m m_old m_prev cnt rhss cnt' rhss'⟩ (Induct_on rhss
  \\ rpt strip_tac
  \\ gvs [freshen_rhs_exps_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ res_tac)

/- HOL4: ∀m m_old m_prev cnt lhss cnt' lhss'. freshen_lhs_exps m m_old m_prev cnt lhss = (cnt',lhss') ⇒ LENGTH lhss' = LENGTH lhss -/
theorem freshen_lhs_exp_len_eq (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (lhss : List lhs_exp) (cnt' : Nat) (lhss' : List lhs_exp) :
    freshen_lhs_exps m m_old m_prev cnt lhss = (cnt', lhss') → LENGTH lhss' = LENGTH lhss := by
  hol4 ⟨m m_old m_prev cnt lhss cnt' lhss'⟩ (Induct_on lhss
  \\ rpt strip_tac
  \\ gvs [freshen_lhs_exps_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ res_tac)

/- HOL4: map_add_fresh [] 0 ns = (cnt,m) ∧ ALL_DISTINCT ns ⇒ ALL_DISTINCT (MAP (lookup m) ns) -/
theorem distinct_ins_lookup (ns : List mlstring) (cnt : Nat) (m : List (mlstring × Nat)) :
    map_add_fresh [] 0 ns = (cnt, m) ∧ ALL_DISTINCT ns → ALL_DISTINCT (MAP (lookup m) ns) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule map_add_fresh_imp
  \\ rpt strip_tac
  \\ gvs [map_inv_def]
  \\ gvs [map_lookup_map_tostring]
  \\ drule map_lookup_map_tostring
  \\ disch_then (qspecl_then [[]] assume_tac)
  \\ gvs []
  \\ gvs [MAP_REVERSE, distinct_nums_names])

/- HOL4: helper (HOL4 does this case analysis in each proof about eval_forall) -/
theorem eval_forall_cong {α β γ : Type} (dom : α → Prop) (f : α → β × exp_result value) (g : α → γ × exp_result value) :
    (∀ v, IN v dom → Prod.snd (f v) ≠ exp_result.Rerr error_result.Rfail → Prod.snd (g v) = Prod.snd (f v)) →
      dafny_semanticPrimitives.eval_forall dom f ≠ exp_result.Rerr error_result.Rfail →
        dafny_semanticPrimitives.eval_forall dom g = dafny_semanticPrimitives.eval_forall dom f := by
  intro h hf
  have h' : ∀ v, IN v dom → Prod.snd (g v) = Prod.snd (f v) :=
    fun v hv => h v hv fun e => hf (by unfold dafny_semanticPrimitives.eval_forall; rw [if_pos ⟨v, hv, e⟩])
  have ex : ∀ r, (∃ v, IN v dom ∧ Prod.snd (g v) = r) = (∃ v, IN v dom ∧ Prod.snd (f v) = r) :=
    fun r => propext (exists_congr fun v => and_congr_right fun hv => by rw [h' v hv])
  have al : ∀ r, (∀ v, IN v dom → Prod.snd (g v) = r) = (∀ v, IN v dom → Prod.snd (f v) = r) :=
    fun r => propext (forall_congr' fun v => imp_congr_right fun hv => by rw [h' v hv])
  unfold dafny_semanticPrimitives.eval_forall
  simp only [ex, al]

/- HOL4: (∀s env e s' res t m m_old m_prev cnt cnt' e' env'.
     evaluate_exp s env e = (s',res) ∧ state_rel s t m m_old m_prev cnt ∧ freshen_exp m m_old m_prev cnt e = (cnt',e') ∧
     env_rel env env' ∧ res ≠ Rerr Rfail ⇒
     ∃t'. evaluate_exp t env' e' = (t',res) ∧ state_rel s' t' m m_old m_prev cnt') ∧
  ∀s env es s' res t m m_old m_prev cnt cnt' es' env'.
    evaluate_exps s env es = (s',res) ∧ state_rel s t m m_old m_prev cnt ∧
    freshen_exps m m_old m_prev cnt es = (cnt',es') ∧ env_rel env env' ∧ res ≠ Rerr Rfail ⇒
    ∃t'. evaluate_exps t env' es' = (t',res) ∧ state_rel s' t' m m_old m_prev cnt' -/
theorem correct_freshen_exp :
    (∀ (s : state) (env : sem_env) (e : exp) (s' : state) (res : exp_result value) (t : state)
        (m m_old m_prev : List (mlstring × Nat)) (cnt cnt' : Nat) (e' : exp) (env' : sem_env),
        evaluate_exp s env e = (s', res) ∧
            state_rel s t m m_old m_prev cnt ∧
              freshen_exp m m_old m_prev cnt e = (cnt', e') ∧
                env_rel env env' ∧ ¬res = exp_result.Rerr error_result.Rfail →
          ∃ t', evaluate_exp t env' e' = (t', res) ∧ state_rel s' t' m m_old m_prev cnt') ∧
      ∀ (s : state) (env : sem_env) (es : List exp) (s' : state) (res : exp_result (List value)) (t : state)
        (m m_old m_prev : List (mlstring × Nat)) (cnt cnt' : Nat) (es' : List exp) (env' : sem_env),
        evaluate_exps s env es = (s', res) ∧
            state_rel s t m m_old m_prev cnt ∧
              freshen_exps m m_old m_prev cnt es = (cnt', es') ∧
                env_rel env env' ∧ ¬res = exp_result.Rerr error_result.Rfail →
          ∃ t', evaluate_exps t env' es' = (t', res) ∧ state_rel s' t' m m_old m_prev cnt' := by
  hol4 ⟨⟩ (ho_match_mp_tac evaluate_exp_ind
  \\ rpt strip_tac
  >~ [(Lit l)]
  >- (gvs [evaluate_exp_def, freshen_exp_def])
  >~ [(Var v)]
  >- (gvs [evaluate_exp_def, freshen_exp_def, AllCaseEqs]
      \\ fs [state_rel_def]
      \\ imp_res_tac locals_rel_read_local
      \\ gvs [])
  >~ [(exp.Exp_If tst thn els)]
  >- (gvs [evaluate_exp_def, freshen_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac freshen_exp_mono
      \\ gvs [evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₀ env tst) ["s₁ r"]
      \\ gvs []
      \\ reverse (namedCases_on (r) ["tst_v", "err"])
      \\ gvs []
      \\ gvs []
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      >- (irule state_rel_mono
          \\ qexists_tac (cnt'')
          \\ gvs []
          \\ decide_tac)
      \\ (rename1 (evaluate_exp t _ _ = (t₁, exp_result.Rval tst_v)))
      \\ namedCases_on (tst_v) ["b", "", "", ""]
      \\ gvs [do_cond_def]
      \\ CASE_TAC
      \\ gvs []
      >- (first_x_assum drule
          \\ disch_then drule_all
          \\ rpt strip_tac
          \\ gvs []
          \\ irule state_rel_mono
          \\ asm_exists_tac
          \\ gvs [])
      \\ imp_res_tac state_rel_mono
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs [])
  >~ [(exp.UnOp uop e)]
  >- (gvs [evaluate_exp_def, freshen_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₀ env e) ["s₁ r"]
      \\ gvs []
      \\ namedCases_on (r) ["v", "err"]
      \\ gvs []
      \\ gvs []
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      \\ namedCases_on (do_uop uop v) ["", "r"]
      \\ gvs [])
  >~ [(exp.BinOp bop e₀ e₁)]
  >- (gvs [evaluate_exp_def, freshen_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ (rename1 (freshen_exp m _ _ cnt e₀ = (cnt₁, e₀')))
      \\ (rename1 (freshen_exp m _ _ cnt₁ e₁ = (cnt₂, e₁')))
      \\ gvs [evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₀ env e₀) ["s₁ r"]
      \\ gvs []
      \\ reverse (namedCases_on (r) ["v₀", "err"])
      \\ gvs []
      \\ gvs []
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      >- (imp_res_tac freshen_exp_mono
          \\ imp_res_tac state_rel_mono)
      \\ namedCases_on (do_sc bop v₀) ["r", "", ""]
      \\ gvs []
      >- (imp_res_tac freshen_exp_mono
          \\ imp_res_tac state_rel_mono)
      \\ namedCases_on (evaluate_exp s₁ env e₁) ["s₂ r"]
      \\ gvs []
      \\ reverse (namedCases_on (r) ["v₁", "err"])
      \\ gvs []
      \\ gvs []
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      \\ namedCases_on (do_bop bop v₀ v₁) ["", "r"]
      \\ gvs [])
  >~ [(exp.ArrLen arr)]
  >- (gvs [evaluate_exp_def, freshen_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₀ env arr) ["s₁ r"]
      \\ namedCases_on (r) ["arr_v", "err"]
      \\ gvs []
      \\ gvs []
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      \\ namedCases_on (get_array_len arr_v) ["", "len"]
      \\ gvs [])
  >~ [(exp.ArrSel arr idx)]
  >- (gvs [evaluate_exp_def, freshen_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₀ env arr) ["s₁ r"]
      \\ reverse (namedCases_on (r) ["arr_v", "err"])
      \\ gvs []
      \\ gvs []
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      >- (imp_res_tac freshen_exp_mono
          \\ imp_res_tac state_rel_mono)
      \\ (rename1 (evaluate_exp t _ _ = (ta, _)))
      \\ (rename1 (evaluate_exp s₁ _ idx = (sb, rb)))
      \\ namedCases_on (rb) ["idx_v", "err"]
      \\ gvs []
      \\ gvs []
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      \\ (rename1 (evaluate_exp ta env _ = (tb, _)))
      \\ namedCases_on (index_array sb arr_v idx_v) ["", "v"]
      \\ gvs []
      \\ namedCases_on (index_array tb arr_v idx_v) ["", "v'"]
      \\ gvs []
      \\ gvs [index_array_def, state_rel_def, AllCaseEqs])
  >~ [(exp.FunCall name args)]
  >- (gvs [freshen_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ (rename1 (freshen_exps _ _ _ _ _ = (cn, args')))
      \\ gvs [evaluate_exp_def]
      \\ namedCases_on (get_member name env.prog) ["", "member"]
      \\ gvs []
      \\ drule_all get_member_some
      \\ rpt strip_tac
      \\ gvs []
      \\ (rename1 (get_member _ env.prog = some called_member))
      \\ Cases_on (called_member)
      \\ gvs [freshen_member_def, UNZIP_MAP]
      \\ rpt pairarg_tac
      \\ (rename1 (evaluate_exps st₀ _ args = (sc, rc)))
      \\ reverse (namedCases_on (rc) ["in_vs", "err"])
      \\ rveq
      \\ fs []
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      >- gvs []
      \\ fs []
      \\ (rename1 (evaluate_exps t _ args' = (tc, _)))
      \\ fs [set_up_call_def, MAP_ZIP]
      \\ reverse (Cases_on (ALL_DISTINCT (List.map Prod.fst l)))
      >- gvs []
      \\ fs []
      \\ drule distinct_ins_lookup
      \\ (disch_then drule
          \\ strip_tac)
      \\ reverse (Cases_on (LENGTH l = LENGTH in_vs))
      >- gvs [safe_zip_def]
      \\ fs [safe_zip_def]
      \\ hol_have (sc.clock = tc.clock) by_ fs [state_rel_def]
      \\ Cases_on (sc.clock = 0)
      \\ gvs []
      >- (gvs [restore_caller_def, state_rel_def])
      \\ pairarg_tac
      \\ pairarg_tac
      \\ fs []
      \\ hol_have (v2' ≠ exp_result.Rerr error_result.Rfail) by_
           (CCONTR_TAC
            \\ gvs [])
      \\ qmatch_asmsub_abbrev_tac (evaluate_exp call_t env' body)
      \\ first_x_assum (qspecl_then [call_t, m'', m'', m'', cnt'''', fst, body, env'] mp_tac)
      \\ unabbrev call_t
      \\ impl_tac
      >- (gvs [state_rel_def, dec_clock_def, ZIP, REPLICATE]
          \\ drule map_add_fresh_map_inv
          \\ impl_tac
          >- gvs [map_inv_def]
          \\ strip_tac
          \\ drule_all map_add_fresh_ins_locals_rel
          \\ strip_tac
          \\ gvs []
          \\ imp_res_tac freshen_exp_mono
          \\ irule map_inv_mono
          \\ qexists_tac (cnt')
          \\ gvs []
          \\ decide_tac)
      \\ rpt strip_tac
      \\ gvs []
      \\ Cases_on (v2')
      \\ gvs []
      \\ gvs [state_rel_def, restore_caller_def])
  >~ [(exp.Forall (vn, vt) e)]
  >- (qpat_x_assum (evaluate_exp _ _ _ = _) mp_tac
      \\ gvs [freshen_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ (rename1 (freshen_exp mf _ _ cf e = (cg, ef)))
      \\ hol_have (state_rel st t m m_old m_prev cg) by_
           (irule state_rel_mono
            \\ asm_exists_tac
            \\ imp_res_tac freshen_exp_mono
            \\ gvs [add_fresh_def]
            \\ decide_tac)
      \\ hol_have (∀ val, state_rel (push_local st vn val) (push_local t (lookup mf vn) val) mf m_old m_prev cf) by_
           (strip_tac
            \\ fs [state_rel_def]
            \\ drule add_fresh_map_inv
            \\ (disch_then drule
                \\ strip_tac)
            \\ gvs [dafny_semanticPrimitives.push_local, add_fresh_def, locals_rel_def]
            \\ conj_tac
            \\ irule map_inv_mono
            \\ qexists_tac (cnt)
            \\ gvs [])
      \\ simp_ [evaluate_exp_def]
      \\ strip_tac
      \\ gvs []
      \\ irule eval_forall_cong
      \\ gvs []
      \\ rpt strip_tac
      \\ namedCases_on (evaluate_exp (push_local s' vn v) env e) ["s₁ r₁"]
      \\ first_x_assum (qspecl_then [v] assume_tac)
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs [])
  >~ [(exp.Old e)]
  >- (gvs [evaluate_exp_def, freshen_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [evaluate_exp_def]
      \\ namedCases_on (evaluate_exp (use_old st) env e) ["s₁ r"]
      \\ gvs []
      \\ hol_have (state_rel (use_old st) (use_old t) m_old m_old m_prev cnt) by_ gvs [state_rel_def, use_old_def]
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ simp_ []
      \\ gvs [state_rel_def, unuse_old_def]
      \\ irule map_inv_mono
      \\ asm_exists_tac
      \\ imp_res_tac freshen_exp_mono)
  >~ [(exp.OldHeap e)]
  >- (gvs [evaluate_exp_def, freshen_exp_def, AllCaseEqs]
      \\ pairarg_tac
      \\ gvs []
      \\ hol_have (state_rel (use_old_heap st) (use_old_heap t) m m_old m_prev cnt) by_ gvs [state_rel_def, use_old_heap_def]
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ simp_ [evaluate_exp_def]
      \\ gvs [state_rel_def, unuse_old_heap_def])
  >~ [(exp.Prev e)]
  >- (gvs [evaluate_exp_def, freshen_exp_def, AllCaseEqs]
      \\ pairarg_tac
      \\ gvs []
      \\ hol_have (state_rel (use_prev st) (use_prev t) m_prev m_old m_prev cnt) by_ gvs [state_rel_def, use_prev_def]
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ simp_ [evaluate_exp_def]
      \\ gvs [state_rel_def, unuse_prev_def]
      \\ irule map_inv_mono
      \\ asm_exists_tac
      \\ imp_res_tac freshen_exp_mono)
  >~ [(exp.PrevHeap e)]
  >- (gvs [evaluate_exp_def, freshen_exp_def, AllCaseEqs]
      \\ pairarg_tac
      \\ gvs []
      \\ hol_have (state_rel (use_prev_heap st) (use_prev_heap t) m m_old m_prev cnt) by_ gvs [state_rel_def, use_prev_heap_def]
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ simp_ [evaluate_exp_def]
      \\ gvs [state_rel_def, unuse_prev_heap_def])
  >~ [(exp.SetPrev e)]
  >- (gvs [evaluate_exp_def, freshen_exp_def, AllCaseEqs]
      \\ pairarg_tac
      \\ gvs []
      \\ hol_have (state_rel (set_prev st) (set_prev t) m m_old m cnt) by_ gvs [state_rel_def, set_prev_def]
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ simp_ [evaluate_exp_def]
      \\ gvs [state_rel_def, unset_prev_def]
      \\ irule map_inv_mono
      \\ asm_exists_tac
      \\ imp_res_tac freshen_exp_mono)
  >~ [(exp.Let vars body)]
  >- (gvs [evaluate_exp_def, freshen_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ reverse (Cases_on (ALL_DISTINCT names))
      >- gvs []
      \\ fs []
      \\ hol_have (map_inv m cnt'') by_
           (fs [state_rel_def]
            \\ irule map_inv_mono
            \\ qexists_tac (cnt)
            \\ imp_res_tac freshen_exp_mono
            \\ gvs [])
      \\ drule map_add_fresh_all_distinct
      \\ disch_then drule_all
      \\ strip_tac
      \\ hol_have (v1 ≠ exp_result.Rerr error_result.Rfail) by_
           (CCONTR_TAC
            \\ gvs [])
      \\ imp_res_tac UNZIP_LENGTH
      \\ imp_res_tac freshen_exps_len_eq
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ reverse (namedCases_on (v1) ["vs", "err"])
      \\ gvs []
      >- (gvs [evaluate_exp_def, UNZIP_MAP, MAP_ZIP]
          \\ irule state_rel_mono
          \\ qexists_tac (cnt'')
          \\ imp_res_tac map_add_fresh_mono
          \\ imp_res_tac freshen_exp_mono
          \\ gvs []
          \\ decide_tac)
      \\ pairarg_tac
      \\ fs []
      \\ (rename1 (evaluate_exp (push_locals st₁ _) env body = (se, _)))
      \\ imp_res_tac evaluate_exps_len_eq
      \\ hol_have (LENGTH (ZIP (names, vs)) = LENGTH names ∧ LENGTH (ZIP (MAP (lookup m') names, vs)) = LENGTH names) by_ (gvs [LENGTH_ZIP])
      \\ hol_have (LENGTH (ZIP (names, vs)) ≤ LENGTH se.locals) by_
           (imp_res_tac evaluate_exp_with_clock
            \\ gvs [push_locals_len])
      \\ gvs [dafny_semanticPrimitives.pop_locals, dafny_semanticPrimitives.safe_drop, push_locals_len]
      \\ with_thm state_rel_push_locals (qspecl_then [names, st₁, t', m, m', m_old, m_prev, cnt'', cnt'', cnt''', vs] mp_tac)
      \\ impl_tac
      >- gvs []
      \\ strip_tac
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs [evaluate_exp_def, UNZIP_MAP, MAP_ZIP]
      \\ (rename1 (evaluate_exp _ env' body' = (te, _)))
      \\ hol_have (LENGTH te.locals = LENGTH se.locals) by_
           (gvs [state_rel_def]
            \\ imp_res_tac locals_rel_length
            \\ gvs [])
      \\ gvs [dafny_semanticPrimitives.pop_locals, dafny_semanticPrimitives.safe_drop, push_locals_len]
      \\ with_thm state_rel_drop (qspecl_then [st₁, t', m, m_old, m_prev, cnt'', se, te, m', cnt'''', cnt'', List.map Prod.fst vars, cnt''', rhss'.length] mp_tac)
      \\ impl_tac
      >- (imp_res_tac freshen_exp_mono
          \\ imp_res_tac map_add_fresh_mono
          \\ gvs []
          \\ decide_tac)
      \\ gvs [])
  >~ [(exp.ForallHeap mods body)]
  >- (gvs [freshen_exp_def]
   \\ rpt (pairarg_tac \\ gvs [])
   \\ gvs [evaluate_exp_def]
   \\ namedCases_on (evaluate_exps st env mods) ["s₁ r₁"]
   \\ gvs []
   \\ hol_have (r₁ ≠ exp_result.Rerr error_result.Rfail) by_ (CCONTR_TAC \\ gvs [])
   \\ first_x_assum drule
   \\ disch_then drule_all
   \\ rpt strip_tac
   \\ gvs []
   \\ reverse (namedCases_on (r₁) ["vs", "err"])
   \\ gvs []
   >- (imp_res_tac freshen_exp_mono
    \\ imp_res_tac state_rel_mono)
   \\ namedCases_on (get_locs vs) ["", "locs"]
   \\ gvs []
   \\ (rename1 (evaluate_exps t _ mods' = (th, _)))
   \\ reverse conj_tac
   >- (imp_res_tac freshen_exp_mono
    \\ imp_res_tac state_rel_mono)
   \\ hol_have (t.heap = st.heap) by_ gvs [state_rel_def]
   \\ gvs []
   \\ irule eval_forall_cong
   \\ gvs []
   \\ qx_gen_tac hs
   \\ rpt strip_tac
   \\ hol_have (state_rel { s₁ with heap := hs } { th with heap := hs } m m_old m_prev cnt'') by_ gvs [state_rel_def]
   \\ namedCases_on (evaluate_exp { s₁ with heap := hs } env body) ["s₂ r₂"]
   \\ first_x_assum drule
   \\ disch_then drule_all
   \\ rpt strip_tac
   \\ gvs [])
  >~ [(freshen_exps _ _ _ _ [] = _)]
  >- gvs [evaluate_exp_def, freshen_exp_def]
  >~ [(freshen_exps _ _ _ _ (e :: es) = _)]
  >- (gvs [evaluate_exp_def, freshen_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₀ env e) ["s₁ r"]
      \\ reverse (namedCases_on (r) ["v", "err"])
      \\ gvs []
      \\ gvs []
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      >- (imp_res_tac freshen_exp_mono
          \\ imp_res_tac state_rel_mono)
      \\ namedCases_on (evaluate_exps s₁ env es) ["s₂ r"]
      \\ namedCases_on (r) ["vs", "err"]
      \\ gvs []
      \\ gvs []
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []))

/- HOL4: ∀ss var val ss' m ts cnt.
    update_local_aux ss var val = SOME ss' ∧ locals_rel ss m ts ∧ map_inv m cnt ⇒ ∃ts'. update_local_aux ts (lookup m var) val = SOME ts' ∧ locals_rel ss' m ts' -/
theorem update_local_aux_locals_rel {α : Type} [Nonempty α] (ss : List (mlstring × Option α)) (var : mlstring) (val : α) (ss' : List (mlstring × Option α)) (m : List (mlstring × Nat)) (ts : List (mlstring × Option α)) (cnt : Nat) :
    update_local_aux ss var val = some ss' ∧ locals_rel ss m ts ∧ map_inv m cnt →
      ∃ ts', update_local_aux ts (lookup m var) val = some ts' ∧ locals_rel ss' m ts' := by
  hol4 ⟨ss var val ss' m ts cnt⟩ (Induct_on ss
  \\ namedCases_on (m) ["", "ml ms"]
  \\ namedCases_on (ts) ["", "tl ts"]
  \\ rpt strip_tac
  \\ gvs [update_local_aux_def]
  \\ (rename1 (update_local_aux (sl::ss)))
  \\ namedCases_on (sl) ["snam sval"]
  \\ gvs [locals_rel_def]
  \\ (rename1 (update_local_aux (tl::ts)))
  \\ namedCases_on (tl) ["tnam tval"]
  \\ gvs [locals_rel_def]
  \\ (rename1 (lookup (ml::ms) var))
  \\ namedCases_on (ml) ["snam' tnum"]
  \\ gvs [update_local_aux_def, locals_rel_def]
  \\ Cases_on (snam' = var)
  \\ gvs []
  >- (drule_all locals_rel_push
      \\ gvs [lookup_def])
  \\ (drule map_inv_pair_pop
      \\ disch_then assume_tac)
  \\ drule map_inv_lookup_neq
  \\ disch_then (qspecl_then [var] assume_tac)
  \\ gvs []
  \\ namedCases_on (update_local_aux ss var val) ["", "new_ss"]
  \\ gvs []
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs []
  \\ drule_all locals_rel_push
  \\ gvs [lookup_def])

/- HOL4: ∀s var rhs s' t m m_old m_prev cnt.
    update_local s var rhs = SOME s' ∧ state_rel s t m m_old m_prev cnt ⇒ ∃t'. update_local t (lookup m var) rhs = SOME t' ∧ state_rel s' t' m m_old m_prev cnt -/
theorem update_local_state_rel (s : state) (var : mlstring) (rhs : value) (s' : state) (t : state) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) :
    update_local s var rhs = some s' ∧ state_rel s t m m_old m_prev cnt →
      ∃ t', update_local t (lookup m var) rhs = some t' ∧ state_rel s' t' m m_old m_prev cnt := by
  hol4 ⟨s var rhs s' t m m_old m_prev cnt⟩ (rpt strip_tac
  \\ gvs [update_local_def]
  \\ namedCases_on (update_local_aux s.locals var rhs) ["", "slocals'"]
  \\ gvs [state_rel_def]
  \\ drule_all update_local_aux_locals_rel
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: ∀s env lhs rhs s' res t m m_old m_prev cnt cnt' lhs' env'.
    assign_value s env lhs rhs = (s',res) ∧ state_rel s t m m_old m_prev cnt ∧ freshen_lhs_exp m m_old m_prev cnt lhs = (cnt',lhs') ∧ env_rel env env' ∧
    res ≠ Rstop (Serr Rfail) ⇒
    ∃t'. assign_value t env' lhs' rhs = (t',res) ∧ state_rel s' t' m m_old m_prev cnt' -/
theorem assign_value_state_rel (s : state) (env : sem_env) (lhs : lhs_exp) (rhs : value) (s' : state) (res : stmt_result) (t : state) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) (lhs' : lhs_exp) (env' : sem_env) :
    assign_value s env lhs rhs = (s', res) ∧
        state_rel s t m m_old m_prev cnt ∧
          freshen_lhs_exp m m_old m_prev cnt lhs = (cnt', lhs') ∧
            env_rel env env' ∧ ¬res = stmt_result.Rstop (stop.Serr error_result.Rfail) →
      ∃ t', assign_value t env' lhs' rhs = (t', res) ∧ state_rel s' t' m m_old m_prev cnt' := by
  hol4 ⟨s env lhs rhs s' res t m m_old m_prev cnt cnt' lhs' env'⟩ (Cases_on lhs
  \\ rpt strip_tac
  >~ [(VarLhs var)]
  >- (gvs [assign_value_def, freshen_lhs_exp_def, AllCaseEqs]
      \\ imp_res_tac update_local_state_rel
      \\ gvs [])
  >~ [(ArrSelLhs arr idx)]
  >- (gvs [assign_value_def, freshen_lhs_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ namedCases_on (evaluate_exp s env arr) ["s₁ r"]
      \\ reverse (namedCases_on (r) ["arr_v", "err"])
      \\ gvs []
      \\ (rename1 (evaluate_exp _ _ _ = (s₁, _)))
      \\ with_thm correct_freshen_exp (qspecl_then [s, env, arr] mp_tac)
      \\ gvs []
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs [assign_value_def]
      >- (imp_res_tac freshen_exp_mono
          \\ imp_res_tac state_rel_mono)
      \\ namedCases_on (evaluate_exp s₁ env idx) ["s₂ r"]
      \\ reverse (namedCases_on (r) ["idx_v", "err"])
      \\ gvs []
      \\ with_thm correct_freshen_exp (qspecl_then [s₁, env, idx] mp_tac)
      \\ gvs []
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      \\ gvs [update_array_def, state_rel_def, AllCaseEqs]))

/- HOL4: ∀s env lhss rhss s' res t m m_old m_prev cnt lhss' cnt' env'.
    assign_values s env lhss rhss = (s',res) ∧ state_rel s t m m_old m_prev cnt ∧ freshen_lhs_exps m m_old m_prev cnt lhss = (cnt',lhss') ∧ env_rel env env' ∧
    res ≠ Rstop (Serr Rfail) ⇒
    ∃t'. assign_values t env' lhss' rhss = (t',res) ∧ state_rel s' t' m m_old m_prev cnt' -/
theorem assign_values_state_rel (s : state) (env : sem_env) (lhss : List lhs_exp) (rhss : List value) (s' : state) (res : stmt_result) (t : state) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (lhss' : List lhs_exp) (cnt' : Nat) (env' : sem_env) :
    assign_values s env lhss rhss = (s', res) ∧
        state_rel s t m m_old m_prev cnt ∧
          freshen_lhs_exps m m_old m_prev cnt lhss = (cnt', lhss') ∧
            env_rel env env' ∧ ¬res = stmt_result.Rstop (stop.Serr error_result.Rfail) →
      ∃ t', assign_values t env' lhss' rhss = (t', res) ∧ state_rel s' t' m m_old m_prev cnt' := by
  hol4 ⟨s env lhss rhss s' res t m m_old m_prev cnt lhss' cnt' env'⟩ (Induct_on lhss
  \\ Cases_on rhss
  \\ rpt strip_tac
  \\ gvs [assign_values_def, freshen_lhs_exps_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ (rename1 (assign_value s env lhs rhs))
  \\ namedCases_on (assign_value s env lhs rhs) ["s₁ r"]
  \\ reverse (namedCases_on (r) ["", "err"])
  \\ gvs []
  \\ (rename1 (assign_value _ _ _ _ = (s₁, _)))
  \\ with_thm assign_value_state_rel (qspecl_then [s, env, lhs, rhs, s₁] mp_tac)
  \\ gvs []
  \\ disch_then drule_all
  \\ rpt strip_tac
  \\ gvs [assign_values_def]
  >- (imp_res_tac freshen_lhs_exps_mono
      \\ imp_res_tac state_rel_mono)
  \\ first_x_assum drule
  \\ disch_then drule_all
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: ∀s env rhs_e s' res t m m_old m_prev cnt cnt' rhs_e' env'.
    evaluate_rhs_exp s env rhs_e = (s',res) ∧ state_rel s t m m_old m_prev cnt ∧
    freshen_rhs_exp m m_old m_prev cnt rhs_e = (cnt',rhs_e') ∧ env_rel env env' ∧ res ≠ Rerr Rfail ⇒
    ∃t'. evaluate_rhs_exp t env' rhs_e' = (t',res) ∧ state_rel s' t' m m_old m_prev cnt' -/
theorem correct_freshen_rhs_exp (s : state) (env : sem_env) (rhs_e : rhs_exp) (s' : state) (res : exp_result value) (t : state) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) (rhs_e' : rhs_exp) (env' : sem_env) :
    evaluate_rhs_exp s env rhs_e = (s', res) ∧
        state_rel s t m m_old m_prev cnt ∧
          freshen_rhs_exp m m_old m_prev cnt rhs_e = (cnt', rhs_e') ∧
            env_rel env env' ∧ ¬res = exp_result.Rerr error_result.Rfail →
      ∃ t', evaluate_rhs_exp t env' rhs_e' = (t', res) ∧ state_rel s' t' m m_old m_prev cnt' := by
  hol4 ⟨s env rhs_e s' res t m m_old m_prev cnt cnt' rhs_e' env'⟩ (Induct_on rhs_e
  \\ rpt strip_tac
  >~ [(ExpRhs e)]
  >- (gvs [evaluate_rhs_exp_def, freshen_rhs_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [evaluate_rhs_exp_def]
      \\ with_thm correct_freshen_exp (qspecl_then [s, env, e, s'] mp_tac)
      \\ disch_then drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs [])
  >~ [(ArrAlloc len init)]
  >- (gvs [evaluate_rhs_exp_def, freshen_rhs_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [evaluate_rhs_exp_def]
      \\ namedCases_on (evaluate_exp s env len) ["s₁ r"]
      \\ reverse (namedCases_on (r) ["len_v", "err"])
      \\ gvs []
      \\ (rename1 (evaluate_exp s env len = (s₁, _)))
      \\ with_thm correct_freshen_exp (qspecl_then [s, env, len, s₁] mp_tac)
      \\ gvs []
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      >- (imp_res_tac freshen_exp_mono
          \\ imp_res_tac state_rel_mono)
      \\ (rename1 (evaluate_exp s₁ env init = (s₂, r)))
      \\ reverse (namedCases_on (r) ["init_v", "err"])
      \\ gvs []
      \\ with_thm correct_freshen_exp (qspecl_then [s₁, env, init, s₂] mp_tac)
      \\ gvs []
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs [alloc_array_def, state_rel_def, AllCaseEqs]))

/- HOL4: ∀s env rhs_es s' res t m m_old m_prev cnt cnt' rhs_es' env'.
    evaluate_rhs_exps s env rhs_es = (s',res) ∧ state_rel s t m m_old m_prev cnt ∧
    freshen_rhs_exps m m_old m_prev cnt rhs_es = (cnt',rhs_es') ∧ env_rel env env' ∧ res ≠ Rerr Rfail ⇒
    ∃t'. evaluate_rhs_exps t env' rhs_es' = (t',res) ∧ state_rel s' t' m m_old m_prev cnt' -/
theorem correct_freshen_rhs_exps (s : state) (env : sem_env) (rhs_es : List rhs_exp) (s' : state) (res : exp_result (List value)) (t : state) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) (rhs_es' : List rhs_exp) (env' : sem_env) :
    evaluate_rhs_exps s env rhs_es = (s', res) ∧
        state_rel s t m m_old m_prev cnt ∧
          freshen_rhs_exps m m_old m_prev cnt rhs_es = (cnt', rhs_es') ∧
            env_rel env env' ∧ ¬res = exp_result.Rerr error_result.Rfail →
      ∃ t', evaluate_rhs_exps t env' rhs_es' = (t', res) ∧ state_rel s' t' m m_old m_prev cnt' := by
  hol4 ⟨s env rhs_es s' res t m m_old m_prev cnt cnt' rhs_es' env'⟩ (Induct_on rhs_es
  \\ rpt strip_tac
  \\ gvs [evaluate_rhs_exps_def, freshen_rhs_exps_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ (rename1 (evaluate_rhs_exp s env rhs_e))
  \\ namedCases_on (evaluate_rhs_exp s env rhs_e) ["s₁ r"]
  \\ reverse (namedCases_on (r) ["rhs_v", "err"])
  \\ gvs []
  \\ (rename1 (evaluate_rhs_exp _ _ _ = (s₁,_)))
  \\ with_thm correct_freshen_rhs_exp (qspecl_then [s, env, rhs_e, s₁] mp_tac)
  \\ gvs []
  \\ disch_then drule_all
  \\ rpt strip_tac
  \\ gvs [evaluate_rhs_exps_def]
  >- (imp_res_tac freshen_rhs_exps_mono
      \\ imp_res_tac state_rel_mono)
  \\ namedCases_on (evaluate_rhs_exps s₁ env rhs_es) ["s₂ r"]
  \\ reverse (namedCases_on (r) ["rhs_vs", "err"])
  \\ gvs []
  \\ first_x_assum drule
  \\ gvs []
  \\ disch_then drule_all
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: map_add_fresh [] 0 (MAP FST ins) = (cnt,m₀) ∧ map_add_fresh m₀ cnt (MAP FST outs) = (cnt',m₁) ∧ ALL_DISTINCT (MAP FST ins ++ MAP FST outs) ⇒
  ALL_DISTINCT (MAP (lookup m₀) (MAP FST ins) ++ MAP (lookup m₁) (MAP FST outs)) -/
theorem distinct_ins_out_lookup {β α : Type} [Nonempty β] [Nonempty α] (ins : List (mlstring × α)) (cnt : Nat) (m₀ : List (mlstring × Nat)) (outs : List (mlstring × β)) (cnt' : Nat) (m₁ : List (mlstring × Nat)) :
    map_add_fresh [] 0 (MAP Prod.fst ins) = (cnt, m₀) ∧
        map_add_fresh m₀ cnt (MAP Prod.fst outs) = (cnt', m₁) ∧
          ALL_DISTINCT (APPEND (MAP Prod.fst ins) (MAP Prod.fst outs)) →
      ALL_DISTINCT (APPEND (MAP (lookup m₀) (MAP Prod.fst ins)) (MAP (lookup m₁) (MAP Prod.fst outs))) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ qpat_x_assum (map_add_fresh [] _ _ = _) assume_tac
  \\ drule map_add_fresh_imp
  \\ impl_tac
  >- gvs [map_inv_def]
  \\ rpt strip_tac
  \\ gvs []
  \\ qpat_x_assum (map_add_fresh [] _ _ = _) assume_tac
  \\ drule map_add_fresh_map_inv
  \\ impl_tac
  >- gvs [map_inv_def]
  \\ rpt strip_tac
  \\ gvs []
  \\ (rename1 (map_add_fresh ma cnt _ = _))
  \\ qpat_x_assum (map_add_fresh _ cnt _ = _) assume_tac
  \\ drule map_add_fresh_imp
  \\ impl_tac
  >- gvs [map_inv_def]
  \\ rpt strip_tac
  \\ gvs []
  \\ drule map_lookup_map_tostring
  \\ disch_then (qspecl_then [ma] mp_tac)
  \\ impl_tac
  >- gvs [ALL_DISTINCT_APPEND]
  \\ strip_tac
  \\ with_thm map_lookup_map_tostring (qspecl_then [ma, (MAP Prod.fst ins), []] mp_tac)
  \\ impl_tac
  >- gvs [ALL_DISTINCT_APPEND]
  \\ strip_tac
  \\ gvs [MAP_REVERSE, distinct_reverse_append, distinct_nums_names_append])

/- HOL4: xs = ys ⇒ LENGTH xs = LENGTH ys -/
theorem IMP_LENGTH_EQ {α : Type} [Nonempty α] (xs : List α) (ys : List α) : xs = ys → LENGTH xs = LENGTH ys := by
  hol4 ⟨⟩ (gvs [])

/- HOL4: ∀s env stmt s' res t m m_old m_prev cnt cnt' stmt' env'.
    evaluate_stmt s env stmt = (s',res) ∧ state_rel s t m m_old m_prev cnt ∧
    freshen_stmt m m_old m_prev cnt stmt = (cnt',stmt') ∧ env_rel env env' ∧ res ≠ Rstop (Serr Rfail) ⇒
    ∃t'. evaluate_stmt t env' stmt' = (t',res) ∧ state_rel s' t' m m_old m_prev cnt' -/
theorem correct_freshen_stmt (s : state) (env : sem_env) (stmt : statement) (s' : state) (res : stmt_result) (t : state) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) (stmt' : statement) (env' : sem_env) :
    evaluate_stmt s env stmt = (s', res) ∧
        state_rel s t m m_old m_prev cnt ∧
          freshen_stmt m m_old m_prev cnt stmt = (cnt', stmt') ∧
            env_rel env env' ∧ ¬res = stmt_result.Rstop (stop.Serr error_result.Rfail) →
      ∃ t', evaluate_stmt t env' stmt' = (t', res) ∧ state_rel s' t' m m_old m_prev cnt' := by
  hol4 ⟨s env stmt s' res t m m_old m_prev cnt cnt' stmt' env'⟩ (ho_match_mp_tac evaluate_stmt_ind
  \\ rpt strip_tac
  >~ [(statement.MetCall lhss name args)]
  >- (gvs [evaluate_stmt_def, freshen_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ fs [evaluate_stmt_def]
      \\ namedCases_on (get_member name env.prog) ["", "member"]
      \\ fs []
      \\ rveq
      \\ fs []
      \\ drule_all get_member_some
      \\ rpt strip_tac
      \\ fs []
      \\ (rename1 (get_member _ env.prog = some called_member))
      \\ Cases_on (called_member)
      \\ fs [freshen_member_def, UNZIP_MAP]
      \\ rveq
      \\ fs []
      \\ rpt pairarg_tac
      \\ fs []
      \\ (rename1 (evaluate_exps st₀ env args = (sc, rc)))
      \\ reverse (namedCases_on (rc) ["in_vs", "err"])
      \\ rveq
      \\ fs []
      \\ drule correct_freshen_exp
      \\ disch_then drule
      \\ disch_then drule
      \\ simp_ []
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ fs []
      \\ rveq
      \\ fs []
      \\ gvs []
      \\ imp_res_tac freshen_lhs_exps_mono
      \\ hol_have (state_rel sc t' m m_old m_prev cnt''') by_
           (irule state_rel_mono
            \\ asm_exists_tac
            \\ decide_tac)
      >- gvs []
      \\ fs [MAP_ZIP, set_up_call_def]
      \\ reverse (Cases_on (ALL_DISTINCT (List.map Prod.fst l ++ List.map Prod.fst l''''')))
      >- gvs []
      \\ fs []
      \\ drule_all distinct_ins_out_lookup
      \\ rpt strip_tac
      \\ fs []
      \\ reverse (Cases_on (LENGTH l = LENGTH in_vs))
      >- gvs [safe_zip_def]
      \\ fs [safe_zip_def]
      \\ rveq
      \\ fs []
      \\ hol_have (t'.clock = sc.clock) by_ fs [state_rel_def]
      \\ fs []
      \\ Cases_on (sc.clock = 0)
      \\ fs []
      >- (gvs [restore_caller_def, state_rel_def])
      \\ pairarg_tac
      \\ pairarg_tac
      \\ fs []
      \\ (rename1 (evaluate_stmt _ env s = (sm, rm)))
      \\ hol_have (rm ≠ stmt_result.Rstop (stop.Serr error_result.Rfail)) by_
           (CCONTR_TAC
            \\ gvs [])
      \\ qmatch_asmsub_abbrev_tac (evaluate_stmt call_t env' body)
      \\ first_x_assum (qspecl_then [call_t, m''', m''', m''', cnt''''''''', fst, body, env'] mp_tac)
      \\ unabbrev call_t
      \\ impl_tac
      >- (gvs [state_rel_def, dec_clock_def, ZIP, REPLICATE]
          \\ hol_have (map_inv m'' cnt') by_
               (with_thm map_add_fresh_map_inv (qspecl_then [[], 0, List.map Prod.fst l, cnt', m''] mp_tac)
                \\ gvs [map_inv_def])
          \\ hol_have (map_inv m''' cnt'''') by_
               (with_thm map_add_fresh_map_inv (qspecl_then [m'', cnt', List.map Prod.fst l''''', cnt'''', m'''] mp_tac)
                \\ gvs [])
          \\ drule_all map_add_fresh_ins_outs_locals_rel
          \\ strip_tac
          \\ gvs []
          \\ imp_res_tac freshen_exp_mono
          \\ irule map_inv_mono
          \\ qexists_tac (cnt'''')
          \\ gvs []
          \\ decide_tac)
      \\ rpt strip_tac
      \\ gvs []
      \\ fs []
      \\ reverse (namedCases_on (rm) ["", "stp"])
      \\ fs []
      >- (reverse (Cases_on (stp))
          \\ fs []
          >- gvs [restore_caller_def, state_rel_def]
          \\ Cases_on (OPT_MMAP (read_local sm.locals) (List.map Prod.fst l'''''))
          \\ fs []
          \\ drule_all opt_mmap_read_local
          \\ strip_tac
          \\ fs []
          \\ imp_res_tac freshen_lhs_exp_len_eq
          \\ fs []
          \\ reverse CASE_TAC
          \\ fs []
          \\ (rename1 (OPT_MMAP (read_local sm.locals) _ = some out_vs))
          \\ (rename1 (evaluate_exps st₀ env args = (s1x, _)))
          \\ with_thm assign_values_state_rel (qspecl_then [dafny_semanticPrimitives.restore_caller sm s1x, env, lhss, out_vs, s', res, dafny_semanticPrimitives.restore_caller t'' t', m, m_old, m_prev, cnt'', lhss', cnt''', env'] mp_tac)
          \\ impl_tac
          >- gvs [restore_caller_def, state_rel_def]
          \\ rpt strip_tac
          \\ gvs []))
  >~ [(statement.Dec loc scope)]
  >- (gvs [evaluate_stmt_def, freshen_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [evaluate_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ (rename1 (evaluate_stmt (dafny_semanticPrimitives.declare_local st₀ old) env scope = (sd, rd)))
      \\ (rename1 (evaluate_stmt (dafny_semanticPrimitives.declare_local t (lookup m' old)) _ _ = (td, rt)))
      \\ imp_res_tac evaluate_stmt_locals
      \\ gvs []
      \\ hol_have (sd.locals ≠ []) by_ (CCONTR_TAC
                                        \\ gvs [dafny_semanticPrimitives.declare_local])
      \\ hol_have (td.locals ≠ []) by_ (CCONTR_TAC
                                        \\ gvs [dafny_semanticPrimitives.declare_local])
      \\ imp_res_tac pop_local_some
      \\ gvs []
      \\ hol_have (state_rel (dafny_semanticPrimitives.declare_local st₀ old) (dafny_semanticPrimitives.declare_local t (lookup m' old)) m' m_old m_prev cnt'') by_
           (gvs [state_rel_def]
            \\ imp_res_tac add_fresh_map_inv
            \\ gvs [dafny_semanticPrimitives.declare_local, add_fresh_def]
            \\ imp_res_tac locals_rel_push
            \\ gvs []
            \\ conj_tac
            \\ irule map_inv_mono
            \\ asm_exists_tac
            \\ decide_tac)
      \\ first_x_assum (qspecl_then [dafny_semanticPrimitives.declare_local t (lookup m' old), m', m_old, m_prev, cnt'', cnt''', scope', env'] mp_tac)
      \\ impl_tac
      >- gvs []
      \\ rpt strip_tac
      \\ gvs []
      \\ gvs [dafny_semanticPrimitives.pop_locals, dafny_semanticPrimitives.safe_drop]
      \\ Cases_on (sd.locals)
      \\ gvs []
      \\ (rename1 (evaluate_stmt _ env' scope' = (tp, _)))
      \\ Cases_on (tp.locals)
      \\ gvs []
      \\ gvs [state_rel_def, add_fresh_def]
      \\ imp_res_tac locals_rel_pop
      \\ imp_res_tac map_inv_pop
      \\ gvs [])
  >~ [(statement.Then stmt₀ stmt₁)]
  >- (gvs [evaluate_stmt_def, freshen_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [evaluate_stmt_def]
      \\ namedCases_on (evaluate_stmt st₀ env stmt₀) ["s₁ r"]
      \\ reverse (namedCases_on (r) ["", "stp"])
      \\ gvs []
      \\ gvs []
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      >- (imp_res_tac freshen_stmt_mono
          \\ imp_res_tac state_rel_mono)
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs [])
  >~ [(statement.If tst thn els)]
  >- (gvs [evaluate_stmt_def, freshen_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac freshen_exp_mono
      \\ imp_res_tac freshen_stmt_mono
      \\ gvs [evaluate_stmt_def]
      \\ namedCases_on (evaluate_exp st₀ env tst) ["s₁ r"]
      \\ gvs []
      \\ hol_have (r ≠ exp_result.Rerr error_result.Rfail) by_
           (CCONTR_TAC
            \\ gvs [])
      \\ with_thm correct_freshen_exp (qspecl_then [st₀, env, tst, s₁, r] mp_tac)
      \\ disch_then drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      \\ reverse (namedCases_on (r) ["tst_v", "err"])
      \\ gvs []
      >- (irule state_rel_mono
          \\ asm_exists_tac
          \\ decide_tac)
      \\ namedCases_on (tst_v) ["b", "", "", ""]
      \\ gvs [do_cond_def]
      \\ CASE_TAC
      \\ gvs []
      >- (first_x_assum drule
          \\ disch_then drule_all
          \\ rpt strip_tac
          \\ gvs []
          \\ irule state_rel_mono
          \\ asm_exists_tac
          \\ gvs [])
      \\ imp_res_tac state_rel_mono
      \\ first_x_assum drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs [])
  >~ [(statement.Assign ass)]
  >- (gvs [evaluate_stmt_def, freshen_stmt_def, UNZIP_MAP]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [evaluate_stmt_def]
      \\ imp_res_tac freshen_rhs_exp_len_eq
      \\ imp_res_tac freshen_lhs_exp_len_eq
      \\ gvs [MAP_ZIP]
      \\ reverse (namedCases_on (v1) ["vals", "err"])
      \\ gvs []
      \\ gvs []
      \\ drule correct_freshen_rhs_exps
      \\ disch_then drule
      \\ simp_ []
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      >- (imp_res_tac freshen_lhs_exps_mono
          \\ imp_res_tac state_rel_mono)
      \\ drule assign_values_state_rel
      \\ disch_then drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs [])
  >~ [(statement.While grd invs decrs mods body)]
  >- (gvs [evaluate_stmt_def, freshen_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [evaluate_stmt_def]
      \\ hol_have (t.clock = st₀.clock) by_ gvs [state_rel_def]
      \\ gvs []
      \\ imp_res_tac freshen_exp_mono
      \\ imp_res_tac freshen_stmt_mono
      \\ Cases_on (st₀.clock = 0)
      \\ gvs []
      >- (irule state_rel_mono
          \\ asm_exists_tac
          \\ decide_tac)
      \\ hol_have (v2 ≠ exp_result.Rerr error_result.Rfail) by_
           (CCONTR_TAC
            \\ gvs [])
      \\ hol_have (state_rel (dec_clock st₀) (dec_clock t) m m_old m_prev cnt) by_ (imp_res_tac state_rel_dec_clock)
      \\ with_thm correct_freshen_exp (qspecl_then [dec_clock st₀, env, grd, st₁, v2, dec_clock t] mp_tac)
      \\ disch_then drule
      \\ disch_then drule
      \\ simp_ []
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      \\ reverse (namedCases_on (v2) ["grd_v", "err"])
      \\ gvs []
      >- (irule state_rel_mono
          \\ asm_exists_tac
          \\ decide_tac)
      \\ CASE_TAC
      \\ gvs []
      >- (irule state_rel_mono
          \\ asm_exists_tac
          \\ decide_tac)
      \\ CASE_TAC
      \\ gvs []
      \\ (rename1 (evaluate_exp (dec_clock t) _ _ = (tw, _)))
      \\ hol_have (state_rel st₁ tw m m_old m_prev cnt''''') by_
           (irule state_rel_mono
            \\ asm_exists_tac
            \\ decide_tac)
      \\ first_x_assum (qspecl_then [tw, m, m_old, m_prev, cnt''''', cnt'''''', body', env'] mp_tac)
      \\ reverse (namedCases_on (v1) ["", "stp"])
      \\ gvs []
      \\ rpt strip_tac
      \\ gvs [dafny_evaluate.STOP]
      \\ (rename1 (evaluate_stmt tw _ body' = (tv, _)))
      \\ hol_have (state_rel st₂ tv m m_old m_prev cnt) by_
           (irule state_rel_same_map_imp
            \\ conj_tac
            >- (qexistsl_tac [st₀, t]
                \\ gvs [])
            \\ (qexists_tac cnt'''''')
            \\ gvs [])
      \\ first_x_assum (qspecl_then [tv, m, m_old, m_prev, cnt, cnt'''''', statement.While grd' invs' decrs' mods' body', env'] mp_tac)
      \\ impl_tac
      >- gvs [freshen_stmt_def]
      \\ rpt strip_tac
      \\ gvs [])
  >~ [(statement.Print e ty)]
  >- (gvs [evaluate_stmt_def, freshen_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [evaluate_stmt_def]
      \\ namedCases_on (evaluate_exp st₀ env e) ["s₁ r"]
      \\ gvs []
      \\ hol_have (r ≠ exp_result.Rerr error_result.Rfail) by_
           (CCONTR_TAC
            \\ gvs [])
      \\ with_thm correct_freshen_exp (qspecl_then [st₀, env, e, s₁, r] mp_tac)
      \\ disch_then drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ gvs []
      \\ reverse (namedCases_on (r) ["v", "err"])
      \\ gvs []
      \\ CASE_TAC
      \\ gvs [])
  >~ [(statement.Assert e)]
  >- (gvs [evaluate_stmt_def, freshen_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [evaluate_stmt_def]
      \\ namedCases_on (evaluate_exp st₀ env e) ["s₁ r"]
      \\ gvs []
      \\ hol_have (r ≠ exp_result.Rerr error_result.Rfail) by_
           (CCONTR_TAC
            \\ gvs [])
      \\ with_thm correct_freshen_exp (qspecl_then [st₀, env, e, s₁, r] mp_tac)
      \\ disch_then drule
      \\ disch_then drule_all
      \\ rpt strip_tac
      \\ qexists_tac (t)
      \\ imp_res_tac freshen_exp_mono
      \\ imp_res_tac state_rel_mono
      \\ Cases_on (r)
      \\ gvs []
      \\ CASE_TAC
      \\ gvs [])
  \\ gvs [evaluate_stmt_def, freshen_stmt_def])

/- HOL4: ∀members. MAP member_name (MAP freshen_member members) = MAP member_name members -/
theorem MAP_member_name_MAP_freshen_member_eq (members : List member_decl) :
    MAP member_name (MAP freshen_member members) = MAP member_name members := by
  hol4 ⟨members⟩ (Induct
  \\ simp_ []
  \\ Cases
  \\ simp_ [freshen_member_def]
  \\ rpt (pairarg_tac
          \\ gvs []))

/- HOL4: locals_rel xs [] ys ⇒ xs = [] ∧ ys = [] -/
theorem locals_rel_nil_eq {β α : Type} [Nonempty β] [Nonempty α] (xs : List (α × β)) (ys : List (mlstring × β)) :
    locals_rel xs [] ys → xs = [] ∧ ys = [] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ namedCases_on (xs) ["", "x xs"]
  \\ namedCases_on (ys) ["", "y ys"]
  \\ gvs [locals_rel_def])

/- HOL4: ∀ck is_running prog s r.
    evaluate_program ck prog = (s,r) ∧ r ≠ Rstop (Serr Rfail) ⇒ evaluate_program ck (freshen_program prog) = (s,r) -/
theorem correct_freshen_program {α : Type} [Nonempty α] (ck : Nat) (is_running : α) (prog : program) (s : state) (r : stmt_result) :
    evaluate_program ck prog = (s, r) ∧ ¬r = stmt_result.Rstop (stop.Serr error_result.Rfail) →
      evaluate_program ck (freshen_program prog) = (s, r) := by
  hol4 ⟨ck is_running prog s r⟩ (rpt strip_tac
  \\ namedCases_on (prog) ["members"]
  \\ gvs [evaluate_program_def, freshen_program_def, MAP_member_name_MAP_freshen_member_eq]
  \\ CASE_TAC
  \\ gvs []
  \\ hol_have (state_rel (init_state ck) (init_state ck) [] [] [] 0) by_ gvs [state_rel_def, init_state_def, locals_rel_def, map_inv_def]
  \\ hol_have (freshen_stmt [] [] [] 0 (MetCall [] (implode (lit "Main")) []) = (0, MetCall [] (implode (lit "Main")) [])) by_ gvs [freshen_stmt_def, freshen_lhs_exps_def, freshen_exp_def]
  \\ hol_have (env_rel (mk_env (Program members)) (mk_env (Program (List.map freshen_member members)))) by_ (gvs [freshen_program_def, env_rel_def, mk_env_def])
  \\ drule correct_freshen_stmt
  \\ disch_then drule_all
  \\ rpt strip_tac
  \\ gvs []
  \\ imp_res_tac evaluate_stmt_locals
  \\ fs [state_rel_def]
  \\ imp_res_tac locals_rel_nil_eq
  \\ gvs [init_state_def, state_component_equality])

/- HOL4: add_fresh m cnt v = (cnt',m') ⇒ is_fresh (lookup m' v) -/
theorem add_fresh_is_fresh {α : Type} [Nonempty α] (m : List (α × Nat)) (cnt : Nat) (v : α) (cnt' : Nat) (m' : List (α × Nat)) :
    add_fresh m cnt v = (cnt', m') → is_fresh (lookup m' v) := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [add_fresh_def, lookup_def, is_fresh_def, isprefix_strcat])

/- HOL4: ∀ns m cnt cnt' m'. map_add_fresh m cnt ns = (cnt',m') ⇒ EVERY (λn. is_fresh n) (MAP (lookup m') ns) -/
theorem map_add_fresh_every_is_fresh (ns : List mlstring) (m : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) (m' : List (mlstring × Nat)) :
    map_add_fresh m cnt ns = (cnt', m') → EVERY (fun n => is_fresh n) (MAP (lookup m') ns) := by
  hol4 ⟨ns m cnt cnt' m'⟩ (Induct
  \\ simp_ []
  \\ qx_gen_tac n
  \\ rpt strip_tac
  >- (drule map_add_fresh_exists
      \\ rpt strip_tac
      \\ gvs []
      \\ hol_have (MEM n (MAP Prod.fst m₁)) by_ gvs []
      \\ drule lookup_append_eq
      \\ simp_ []
      \\ disch_then kall_tac
      \\ simp_ [lookup_def]
      \\ CASE_TAC
      >- (gvs [ALOOKUP_NONE])
      \\ simp_ [is_fresh_def, isprefix_strcat])
  \\ gvs [map_add_fresh_def, add_fresh_def]
  \\ first_x_assum irule
  \\ first_x_assum irule_at)

/- HOL4: (∀m m_old m_prev cnt e cnt' e'. freshen_exp m m_old m_prev cnt e = (cnt',e') ⇒ is_fresh_exp e') ∧
  ∀m m_old m_prev cnt es cnt' es'. freshen_exps m m_old m_prev cnt es = (cnt',es') ⇒ EVERY (λe. is_fresh_exp e) es' -/
theorem freshen_exp_is_fresh :
    (∀ (m m_old m_prev : List (mlstring × Nat)) (cnt : Nat) (e : exp) (cnt' : Nat) (e' : exp),
        freshen_exp m m_old m_prev cnt e = (cnt', e') → is_fresh_exp e') ∧
      ∀ (m m_old m_prev : List (mlstring × Nat)) (cnt : Nat) (es : List exp) (cnt' : Nat) (es' : List exp),
        freshen_exps m m_old m_prev cnt es = (cnt', es') → EVERY (fun e => is_fresh_exp e) es' := by
  hol4 ⟨⟩ (recInduct freshen_exp_ind
  \\ rpt strip_tac
  >~ [(Let vars body)]
  >- (gvs [freshen_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [is_fresh_exp_def]
      \\ imp_res_tac freshen_exps_len_eq
      \\ imp_res_tac map_add_fresh_every_is_fresh
      \\ gvs [GSYM MAP_MAP_o, MAP_ZIP, UNZIP_MAP, List.attach_map_val])
  >~ [(Var v)]
  >- (gvs [freshen_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [is_fresh_exp_def, is_fresh_def, lookup_def]
      \\ CASE_TAC
      >- (simp_ [isprefix_strcat]
          \\ qexists_tac (implode [])
          \\ simp_ [strcat_nil])
      \\ simp_ [isprefix_strcat]
      \\ metis_tac [])
  >~ [(Forall x e)]
  >- (gvs [freshen_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac add_fresh_is_fresh
      \\ gvs [is_fresh_exp_def])
  \\ gvs [freshen_exp_def]
  \\ rpt (pairarg_tac
          \\ gvs [is_fresh_exp_def]))

/- HOL4: freshen_lhs_exp m m_old m_prev cnt lhs = (cnt',lhs') ⇒ is_fresh_lhs_exp lhs' -/
theorem freshen_lhs_exp_is_fresh (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (lhs : lhs_exp) (cnt' : Nat) (lhs' : lhs_exp) :
    freshen_lhs_exp m m_old m_prev cnt lhs = (cnt', lhs') → is_fresh_lhs_exp lhs' := by
  hol4 ⟨⟩ (Cases_on lhs
  >~ [(VarLhs var)]
  >- (rpt strip_tac
      \\ gvs [is_fresh_lhs_exp, freshen_lhs_exp_def, lookup_def, is_fresh_def]
      \\ CASE_TAC
      >- simp_ [isprefix_thm]
      \\ simp_ [isprefix_strcat])
  >~ [(ArrSelLhs arr idx)]
  >- (rpt strip_tac
      \\ gvs [freshen_lhs_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac freshen_exp_is_fresh
      \\ simp_ [is_fresh_lhs_exp]))

/- HOL4: ∀lhss m m_old m_prev cnt cnt' lhss'. freshen_lhs_exps m m_old m_prev cnt lhss = (cnt',lhss') ⇒ EVERY (λe. is_fresh_lhs_exp e) lhss' -/
theorem freshen_lhs_exps_is_fresh (lhss : List lhs_exp) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) (lhss' : List lhs_exp) :
    freshen_lhs_exps m m_old m_prev cnt lhss = (cnt', lhss') → EVERY (fun e => is_fresh_lhs_exp e) lhss' := by
  hol4 ⟨lhss m m_old m_prev cnt cnt' lhss'⟩ (Induct
  \\ simp_ [freshen_lhs_exps_def]
  \\ rpt strip_tac
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ imp_res_tac freshen_lhs_exp_is_fresh
  \\ simp_ []
  \\ res_tac)

/- HOL4: freshen_rhs_exp m m_old m_prev cnt rhs = (cnt',rhs') ⇒ is_fresh_rhs_exp rhs' -/
theorem freshen_rhs_exp_is_fresh (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (rhs : rhs_exp) (cnt' : Nat) (rhs' : rhs_exp) :
    freshen_rhs_exp m m_old m_prev cnt rhs = (cnt', rhs') → is_fresh_rhs_exp rhs' := by
  hol4 ⟨⟩ (Cases_on rhs
  >~ [(ExpRhs e)]
  >- (simp_ [freshen_rhs_exp_def]
      \\ rpt strip_tac
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac freshen_exp_is_fresh
      \\ simp_ [is_fresh_rhs_exp])
  >~ [(ArrAlloc len init)]
  >- (simp_ [freshen_rhs_exp_def]
      \\ rpt strip_tac
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac freshen_exp_is_fresh
      \\ simp_ [is_fresh_rhs_exp]))

/- HOL4: ∀rhss m m_old m_prev cnt cnt' rhss'. freshen_rhs_exps m m_old m_prev cnt rhss = (cnt',rhss') ⇒ EVERY (λe. is_fresh_rhs_exp e) rhss' -/
theorem freshen_rhs_exps_is_fresh (rhss : List rhs_exp) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) (rhss' : List rhs_exp) :
    freshen_rhs_exps m m_old m_prev cnt rhss = (cnt', rhss') → EVERY (fun e => is_fresh_rhs_exp e) rhss' := by
  hol4 ⟨rhss m m_old m_prev cnt cnt' rhss'⟩ (Induct
  \\ simp_ [freshen_rhs_exps_def]
  \\ rpt strip_tac
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ imp_res_tac freshen_rhs_exp_is_fresh
  \\ simp_ []
  \\ res_tac)

/- HOL4: ∀stmt m m_old m_prev cnt cnt' stmt'. freshen_stmt m m_old m_prev cnt stmt = (cnt',stmt') ⇒ is_fresh_stmt stmt' -/
theorem freshen_stmt_is_fresh (stmt : statement) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) (stmt' : statement) :
    freshen_stmt m m_old m_prev cnt stmt = (cnt', stmt') → is_fresh_stmt stmt' := by
  hol4 ⟨stmt m m_old m_prev cnt cnt' stmt'⟩ (Induct
  \\ rpt gen_tac
  >~ [(MetCall lhss name args)]
  >- (simp_ [freshen_stmt_def]
      \\ rpt strip_tac
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac freshen_lhs_exps_is_fresh
      \\ imp_res_tac freshen_exp_is_fresh
      \\ gvs [is_fresh_stmt])
  >~ [(Dec loc scope)]
  >- (simp_ [freshen_stmt_def]
      \\ rpt strip_tac
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac add_fresh_is_fresh
      \\ res_tac
      \\ gvs [is_fresh_stmt])
  >~ [(Then stmt₀ stmt₁)]
  >- (simp_ [freshen_stmt_def]
      \\ rpt strip_tac
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ res_tac
      \\ gvs [is_fresh_stmt])
  >~ [(If tst thn els)]
  >- (simp_ [freshen_stmt_def]
      \\ rpt strip_tac
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac freshen_exp_is_fresh
      \\ res_tac
      \\ gvs [is_fresh_stmt])
  >~ [(Assign ass)]
  >- (simp_ [freshen_stmt_def]
      \\ rpt strip_tac
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac freshen_rhs_exp_len_eq
      \\ imp_res_tac freshen_lhs_exp_len_eq
      \\ imp_res_tac freshen_rhs_exps_is_fresh
      \\ imp_res_tac freshen_lhs_exps_is_fresh
      \\ gvs [is_fresh_stmt, MAP_ZIP, UNZIP_MAP])
  >~ [(While grd invs decrs mods body)]
  >- (simp_ [freshen_stmt_def]
      \\ rpt strip_tac
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac freshen_exp_is_fresh
      \\ res_tac
      \\ gvs [is_fresh_stmt])
  >~ [(Print e ty)]
  >- (simp_ [freshen_stmt_def]
      \\ rpt strip_tac
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac freshen_exp_is_fresh
      \\ gvs [is_fresh_stmt])
  \\ rpt strip_tac
  \\ gvs [freshen_stmt_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ imp_res_tac freshen_exp_is_fresh
  \\ gvs [is_fresh_stmt])

/- HOL4: is_fresh_member (freshen_member member_decl) -/
theorem is_fresh_member_freshen_member (member_decl : dafny_ast.member_decl) :
    is_fresh_member (freshen_member member_decl) := by
  hol4 ⟨member_decl⟩ (namedCases_on member_decl ["name ins reqs ens rds decrs outs mods body", "name ins res_t reqs rds decrs body"]
  \\ gvs [freshen_member_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ imp_res_tac freshen_exp_is_fresh
  \\ imp_res_tac UNZIP_LENGTH
  \\ imp_res_tac map_add_fresh_every_is_fresh
  \\ imp_res_tac freshen_stmt_is_fresh
  \\ gvs [is_fresh_member, MAP_ZIP, UNZIP_MAP, ALL_DISTINCT_APPEND])

/- HOL4: EVERY is_fresh_member (MAP freshen_member members) -/
theorem every_is_fresh_member_map_freshen_member (members : List member_decl) :
    EVERY is_fresh_member (MAP freshen_member members) := by
  hol4 ⟨⟩ (Induct_on members
  >- (simp_ [])
  \\ simp_ [is_fresh_member_freshen_member])

/- HOL4: ∀stmt m cnt cnt' stmt'. freshen_stmt m m_old m_prev cnt stmt = (cnt',stmt') ∧ map_inv m cnt ⇒ no_shadow (set (MAP (λi. «v» ^ toString i) (MAP SND m))) stmt' -/
theorem freshen_stmt_no_shadow (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (stmt : statement) (m : List (mlstring × Nat)) (cnt : Nat) (cnt' : Nat) (stmt' : statement) :
    freshen_stmt m m_old m_prev cnt stmt = (cnt', stmt') ∧ map_inv m cnt →
      no_shadow (LIST_TO_SET (MAP (fun i => strcat (implode (lit "v")) (num_to_str i)) (MAP Prod.snd m))) stmt' := by
  hol4 ⟨stmt m cnt cnt' stmt'⟩ (Induct
  \\ rpt gen_tac
  >~ [(Dec loc scope)]
  >- (rpt strip_tac
      \\ gvs [freshen_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ drule_all add_fresh_map_inv
      \\ strip_tac
      \\ gvs [add_fresh_def, lookup_def, no_shadow_def]
      \\ conj_tac
      >- (simp_ [IN, LIST_TO_SET, MEM_MAP]
          \\ rpt strip_tac
          \\ gvs [num_to_str_11, map_inv_def, EVERY_MEM]
          \\ imp_res_tac SORTED_DESC_EVERY
          \\ fs [EVERY_MEM]
          \\ first_x_assum (qspecl_then [x] mp_tac)
          \\ simp_ [MEM_MAP]
          \\ first_x_assum irule_at
          \\ simp_ [])
      \\ first_x_assum drule
      \\ gvs []
      \\ fs [])
  >~ [(Then stmt₀ stmt₁)]
  >- (rpt strip_tac
      \\ gvs [freshen_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac freshen_stmt_mono
      \\ imp_res_tac map_inv_mono
      \\ res_tac
      \\ gvs [no_shadow_def])
  >~ [(If tst thn els)]
  >- (rpt strip_tac
      \\ gvs [freshen_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac freshen_exp_mono
      \\ imp_res_tac map_inv_mono
      \\ imp_res_tac freshen_stmt_mono
      \\ imp_res_tac map_inv_mono
      \\ res_tac
      \\ gvs [no_shadow_def])
  >~ [(While grd invs decrs mods body)]
  >- (rpt strip_tac
      \\ gvs [freshen_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac freshen_exp_mono
      \\ imp_res_tac map_inv_mono
      \\ imp_res_tac map_inv_mono
      \\ imp_res_tac map_inv_mono
      \\ imp_res_tac map_inv_mono
      \\ res_tac
      \\ gvs [no_shadow_def])
  \\ rpt strip_tac
  \\ gvs [freshen_stmt_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ gvs [no_shadow_def])

/- HOL4: ∀xs stmt ys. no_shadow xs stmt ∧ ys ⊆ xs ⇒ no_shadow ys stmt -/
theorem no_shadow_subset (xs : mlstring → Prop) (stmt : statement) (ys : mlstring → Prop) :
    no_shadow xs stmt ∧ SUBSET ys xs → no_shadow ys stmt := by
  hol4 ⟨xs stmt ys⟩ (recInduct no_shadow_ind
  \\ rpt gen_tac
  \\ simp_ [no_shadow_def]
  \\ rpt strip_tac
  >- (fs [SUBSET_DEF, IN]
      \\ res_tac)
  \\ first_x_assum irule_at
  \\ fs [SUBSET_DEF, IN, INSERT])

/- HOL4: helper -/
theorem ALOOKUP_MEM {β α : Type} [Nonempty β] (al : List (α × β)) (k : α) (v : β) :
    ALOOKUP al k = some v → MEM (k, v) al := by
  hol4 ⟨al k v⟩ (Induct_on al
  \\ gvs [ALOOKUP_def, AllCaseEqs]
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: ∀m. set (MAP (lookup m) (MAP FST m)) ⊆ set (MAP (λi. «v» ^ toString i) (MAP SND m)) -/
theorem lookup_subset {α : Type} [Nonempty α] (m : List (α × Nat)) :
    SUBSET (LIST_TO_SET (MAP (lookup m) (MAP Prod.fst m)))
      (LIST_TO_SET (MAP (fun i => strcat (implode (lit "v")) (num_to_str i)) (MAP Prod.snd m))) := by
  hol4 ⟨m⟩ (rw_ [SUBSET_DEF, MEM_MAP]
  \\ (rename1 (lookup m snam))
  \\ simp_ [lookup_def]
  \\ Cases_on (ALOOKUP m snam)
  \\ gvs []
  >- (gvs [ALOOKUP_NONE])
  \\ (drule ALOOKUP_MEM
      \\ disch_then assume_tac)
  \\ metis_tac [])

/- HOL4: ∀m₁ m₀ cnt. map_inv (m₁ ++ m₀) cnt ⇒ map_inv m₁ cnt -/
theorem map_inv_append (m₁ : List (mlstring × Nat)) (m₀ : List (mlstring × Nat)) (cnt : Nat) :
    map_inv (APPEND m₁ m₀) cnt → map_inv m₁ cnt := by
  hol4 ⟨m₁ m₀ cnt⟩ (Induct
  >- (simp_ [map_inv_def])
  \\ namedCases ["snam tnum"]
  \\ rpt strip_tac
  \\ gvs [map_inv_def, greater_sorted_eq, SORTED_APPEND_GEN])

/- HOL4: no_shadow_method (freshen_member member_decl) -/
theorem no_shadow_method_freshen_member (member_decl : dafny_ast.member_decl) :
    no_shadow_method (freshen_member member_decl) := by
  hol4 ⟨member_decl⟩ (namedCases_on member_decl ["name ins reqs ens rds decrs outs mods body", "name ins res_t reqs rds decrs body"]
  \\ simp_ [freshen_member_def]
  \\ rpt (pairarg_tac
          \\ simp_ [])
  \\ imp_res_tac UNZIP_LENGTH
  \\ gvs [MAP_ZIP, UNZIP_MAP, no_shadow_method]
  \\ hol_have (map_inv [] 0) by_ (simp_ [map_inv_def])
  \\ drule_all map_add_fresh_map_inv
  \\ strip_tac
  \\ drule_all map_add_fresh_map_inv
  \\ strip_tac
  \\ drule freshen_stmt_no_shadow
  \\ impl_tac
  >- (imp_res_tac freshen_exp_mono
      \\ imp_res_tac freshen_stmt_mono
      \\ imp_res_tac map_inv_mono)
  \\ rpt strip_tac
  \\ imp_res_tac map_add_fresh_exists
  \\ gvs []
  \\ rename1 (map_inv (m₁ ++ m) cnt')
  \\ hol_have (MAP (lookup (m₁ ++ m)) (MAP Prod.fst outs) = MAP (lookup m₁) (MAP Prod.fst outs)) by_
       (irule map_lookup_append_eq
        \\ gvs [REVERSE])
  \\ hol_have (MAP Prod.fst ins = REVERSE (MAP Prod.fst m) ∧ MAP Prod.fst outs = REVERSE (MAP Prod.fst m₁)) by_ gvs [REVERSE, List.reverse_reverse]
  \\ qpat_x_assum (List.map Prod.fst m = bbb) kall_tac
  \\ qpat_x_assum (List.map Prod.fst m₁ = ccc) kall_tac
  \\ drule no_shadow_subset
  \\ disch_then irule
  \\ mp_tac_spec lookup_subset [m] assume_tac
  \\ mp_tac_spec lookup_subset [m₁] assume_tac
  \\ fs [SUBSET_DEF, LIST_TO_SET_IN, List.mem_append, List.map_reverse, List.mem_reverse]
  \\ metis_tac [])

/- HOL4: EVERY no_shadow_method (MAP freshen_member members) -/
theorem every_no_shadow_method_freshen_member (members : List member_decl) :
    EVERY no_shadow_method (MAP freshen_member members) := by
  hol4 ⟨⟩ (Induct_on members
  >- (simp_ [])
  \\ simp_ [no_shadow_method_freshen_member])

end dafny_freshenProof
