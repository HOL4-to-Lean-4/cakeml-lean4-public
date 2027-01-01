import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.Proofs.DafnyCompilerProofDefs
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluateProps
import CakeML.Compiler.Dafny.DafnyFreshen
import CakeML.Compiler.Dafny.Proofs.DafnyFreshenProof
import CakeML.Compiler.Dafny.DafnyRemoveAssert
import CakeML.Compiler.Dafny.Proofs.DafnyRemoveAssertProof
import CakeML.Compiler.Dafny.DafnyToCakeml
import CakeML.Compiler.Dafny.Proofs.DafnyToCakemlProof
import CakeML.Compiler.Dafny.DafnyCompiler
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Namespace
import CakeML.Compiler.Dafny.Vcg.DafnyVcg
import CakeML.Compiler.Dafny.Vcg.DafnyVcgProof
import CakeML.Semantics.Ast
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Compiler.Dafny.Semantics.DafnyEvalRel
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluate
import CakeML.Compiler.Dafny.Vcg.DafnyWpCalc
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Dafny.ResultMonad
import CakeML.Hol4.Facts
import CakeML.Hol4.Lists
import CakeML.Hol4.Maps

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors dafny_semanticPrimitives dafny_evaluateProps dafny_freshen dafny_freshenProof dafny_remove_assert dafny_remove_assertProof dafny_to_cakeml dafny_to_cakemlProof dafny_compiler mlstring primTypes evaluate semanticPrimitives «namespace» dafny_vcg dafny_vcgProof alist dafny_ast dafny_misc dafnyProps dafny_evaluate mlint ast result_monad evaluateProps ffi namespaceProps integer ast_sexp mlsexp sexp_to_dafny misc toto mllist typeSystem fpSem machine_ieee dafny_wp_calc mlvector gcd words string semanticPrimitivesProps alignment arithmetic blast bitstring bag byte combin container list pred_set finite_map rich_list llist option pair sorting relation comparison bit sptree set_sep indexedLists integer_word address path res_quan lprefix_lub mergesort topological_sort dafny_eval_rel regexp_compiler
hol4_simps dafny_eval_rel.eval_true_true dafny_eval_rel.conj_empty dafny_eval_rel.value_same_type_same_value semanticPrimitivesProps.with_same_v semanticPrimitivesProps.unchanged_env semanticPrimitivesProps.Boolv_11 semanticPrimitivesProps.extend_dec_env_assoc semanticPrimitivesProps.shift_lookup_def semanticPrimitivesProps.do_shift_def semanticPrimitivesProps.do_word_op_def semanticPrimitivesProps.do_word_to_int_def semanticPrimitivesProps.do_word_from_int_def semanticPrimitivesProps.lit_same_type_refl semanticPrimitivesProps.map_error_result_def semanticPrimitivesProps.map_error_result_Rtype_error semanticPrimitivesProps.map_error_result_I semanticPrimitivesProps.map_result_def semanticPrimitivesProps.map_result_Rval semanticPrimitivesProps.map_result_Rerr semanticPrimitivesProps.exc_rel_def semanticPrimitivesProps.exc_rel_raise1 semanticPrimitivesProps.exc_rel_raise2 semanticPrimitivesProps.exc_rel_type_error1 semanticPrimitivesProps.exc_rel_type_error2 semanticPrimitivesProps.exc_rel_refl semanticPrimitivesProps.result_rel_def semanticPrimitivesProps.result_rel_Rval semanticPrimitivesProps.result_rel_Rerr1 semanticPrimitivesProps.result_rel_Rerr2 semanticPrimitivesProps.result_rel_refl semanticPrimitivesProps.every_error_result_def semanticPrimitivesProps.every_result_def semanticPrimitivesProps.map_sv_def semanticPrimitivesProps.dest_Refv_def semanticPrimitivesProps.is_Refv_def semanticPrimitivesProps.sv_every_def semanticPrimitivesProps.sv_rel_def semanticPrimitivesProps.sv_rel_refl semanticPrimitivesProps.store_v_vs_def semanticPrimitivesProps.map_match_def semanticPrimitivesProps.ctors_of_tdef_def semanticPrimitivesProps.ctors_of_dec_def semanticPrimitivesProps.FV_def semanticPrimitivesProps.FV_dec_def semanticPrimitivesProps.nat_to_v_11 mlvector.toList_11 mlvector.toList_fromList dafny_wp_calc.False_thm dafny_wp_calc.conditions_hold_sing_conj dafny_wp_calc.eval_true_False dafny_wp_calc.locals_rel_same dafny_wp_calc.get_loc_def typeSystem.t_of_def typeSystem.supported_test_def typeSystem.supported_arith_def typeSystem.supported_conversion_def mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def sexp_to_dafny.dest_fail_def sexp_to_dafny.bad_con_def namespaceProps.mk_id_11 namespaceProps.id_to_mods_mk_id namespaceProps.id_to_namemods_mk_id namespaceProps.nsLookup_nsEmpty namespaceProps.nsLookupMod_nsEmpty namespaceProps.nsOpen_nil namespaceProps.nsOpen_cons namespaceProps.nsAppend_nsEmpty namespaceProps.alist_to_ns_nil namespaceProps.nsSub_nsEmpty namespaceProps.nsAll_nsEmpty namespaceProps.nsAll2_nsEmpty namespaceProps.nsDom_nsEmpty namespaceProps.nsDomMod_nsEmpty namespaceProps.nsMap_nsEmpty namespaceProps.nsBind_nsEmpty namespaceProps.alist_to_ns_cons namespaceProps.nsAppend_nsBind namespaceProps.nsAppend_alist_to_ns namespaceProps.nsAppend_assoc namespaceProps.nsLookup_nsBind namespaceProps.nsAppend_nsSing namespaceProps.nsLookup_nsSing namespaceProps.nsAll_nsSing namespaceProps.nsAll2_nsSing namespaceProps.nsMap_nsSing namespaceProps.nsLookupMod_nsSing namespaceProps.nsBind_11 namespaceProps.nsDom_nsBind namespaceProps.nsDom_nsSing namespaceProps.nsDomMod_nsBind namespaceProps.nsDomMod_nsSing namespaceProps.nsLookupMod_alist_to_ns namespaceProps.alist_to_ns_11 namespaceProps.nsDom_alist_to_ns namespaceProps.nsLookup_nsLift_append namespaceProps.nsDom_nsAppend_alist namespaceProps.eALL_T namespaceProps.nsAll_nsLift namespaceProps.nsAll2_nsLift namespaceProps.nsMap_alist_to_ns namespaceProps.nsMap_I namespaceProps.nsDomMod_alist_to_ns evaluateProps.no_ptr_eq_def evaluateProps.dest_IO_event_def evaluateProps.io_events_mono_refl evaluateProps.list_result_eq_Rval evaluateProps.list_result_eq_Rerr evaluateProps.result_rel_list_result evaluateProps.evaluate_nil evaluateProps.evaluate_decs_nil evaluateProps.do_eval_NONE ast.every_exp_def mlint.fromString_int_to_string mlint.fromString_toString mlint.fromNatString_toString dafnyProps.with_same_locals dafnyProps.with_same_clock dafnyProps.declare_local_clock dafnyProps.restore_caller_clock dafny_ast.member_name_def dafny_ast.get_param_names_def dafny_vcg.dest_met_def semanticPrimitives.one_con_check_def semanticPrimitives.dest_Litv_def semanticPrimitives.the_Litv_IntLit_def semanticPrimitives.the_Litv_Word8_def semanticPrimitives.the_Litv_Word64_def semanticPrimitives.the_Litv_Float64_def semanticPrimitives.the_Litv_Char_def semanticPrimitives.the_Boolv_def semanticPrimitives.num_cmp_def semanticPrimitives.int_cmp_def semanticPrimitives.str_cmp_def evaluate.list_result_def mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def dafny_to_cakemlProof.with_same_refs_ffi dafny_to_cakemlProof.with_same_ffi dafny_to_cakemlProof.with_same_ffi1 dafny_to_cakemlProof.with_same_clock dafny_to_cakemlProof.with_same_refs dafny_to_cakemlProof.nsAppend_empty dafny_to_cakemlProof.value_has_type_bool dafny_to_cakemlProof.value_has_type_str dafny_to_cakemlProof.value_has_type_int dafny_to_cakemlProof.is_fresh_neq dafny_to_cakemlProof.nsOptBind_some_simp dafny_to_cakemlProof.nsOptBind_none_simp dafny_to_cakemlProof.is_ret_exn_def dafny_to_cakemlProof.val_rel_simp dafny_to_cakemlProof.cml_state_preserved_refl dafny_to_cakemlProof.exp_res_rel_def dafny_to_cakemlProof.exp_res_rel_rval dafny_to_cakemlProof.exp_res_rel_rerr dafny_to_cakemlProof.exp_ress_rel_def dafny_to_cakemlProof.exp_ress_rel_rerr dafny_to_cakemlProof.exp_ress_rel_rval dafny_to_cakemlProof.stmt_res_rel_def dafny_to_cakemlProof.stmt_res_rel_simp dafny_to_cakemlProof.nslookup_nsbind dafny_to_cakemlProof.store_preserve_same dafny_to_cakemlProof.store_preserve_all_same dafny_to_cakemlProof.gen_arg_names_len dafny_to_cakemlProof.map_from_exp_empty dafny_to_cakemlProof.member_get_ins_def dafny_to_cakemlProof.FST_enumerate_from dafny_to_cakemlProof.lambda_SUC dafny_to_cakemlProof.FST_o_n_Loc dafny_to_cakemlProof.is_extension_same dafny_to_cakemlProof.base_at_most_lupdate dafny_to_cakeml.cml_dec_to_string_name_def dafny_to_cakeml.cml_dec_to_string_param_def dafny_to_cakeml.cml_nat_to_string_name_def dafny_to_cakeml.cml_nat_to_string_param_def dafny_to_cakeml.cml_int_to_string_name_def dafny_to_cakeml.cml_int_to_string_param_def dafny_freshenProof.lookup_not_head dafny_freshenProof.lookup_head dafny_freshenProof.not_mem_map_lookup dafny_freshenProof.is_fresh_exp_def dafny_freshenProof.is_fresh_lhs_exp dafny_freshenProof.is_fresh_rhs_exp dafny_freshenProof.is_fresh_stmt_def dafny_freshenProof.is_fresh_member_def dafny_freshenProof.no_shadow_def dafny_freshenProof.no_shadow_method_def dafny_semanticPrimitives.value_same_type_def dafny_semanticPrimitives.value_has_type_def dafny_semanticPrimitives.lit_to_val_def
set_option hol4.v2 true
set_option hol4.v3 true
attribute [-simp] List.mem_map List.map_inj_left List.map_map

namespace dafny_compilerProof
set_option autoImplicit false
open HOL
open ast (dec)
open dafny_ast (member_decl member_name program statement type)
open dafny_compiler (compile)
open dafny_eval_rel (eval_stmt)
open dafny_evaluate (evaluate_program)
open dafny_freshen (freshen_member freshen_program freshen_stmt)
open dafny_freshenProof (is_fresh_stmt no_shadow)
open dafny_remove_assert (remove_assert remove_assert_member remove_assert_stmt)
open dafny_semanticPrimitives (get_member get_member_aux has_main heap_value read_local stmt_result stop valid_mod value value_inv)
open dafny_to_cakeml (from_stmt)
open dafny_to_cakemlProof (base_at_most cml_state_preserved env_rel has_basic_cons is_extension no_assert_member no_assert_stmt ret_stamp state_rel stmt_res_rel store_preserve)
open dafny_vcg (dependencies rank_methods to_mets to_mets_aux top_sorted_deps)
open dafny_wp_calc (compatible_env conditions_hold get_loc met met_spec state_inv wrap_Old)
open evaluate (evaluate evaluate_decs)
open ffi (ffi_state)
open mlstring (mlstring)
open result_monad (result_mmap)
open semanticPrimitives (Conv ExnStamp Rerr Rraise error_result result stamp store_v v)
open topological_sort (top_sort_any)

/- HOL4: ∀xs ys zs. UNZIP xs = (ys,zs) ⇒ LENGTH ys = LENGTH zs -/
theorem UNZIP_LENGTH {β α : Type} [Nonempty β] [Nonempty α] (xs : List (α × β)) (ys : List α) (zs : List β) :
    UNZIP xs = (ys, zs) → LENGTH ys = LENGTH zs := by
  hol4 ⟨xs ys zs⟩ (Induct
  \\ gvs [])

/- HOL4: UNZIP l = ([],[]) ⇔ l = [] -/
theorem UNZIP_EQ_NIL {β α : Type} [Nonempty β] [Nonempty α] (l : List (α × β)) :
    (UNZIP l = ([], [])) = (l = []) := by
  hol4 ⟨⟩ (Cases_on l
  \\ gvs [])

/- HOL4: helper -/
theorem ZIP_EQ_NIL {α β : Type} (l₁ : List α) (l₂ : List β) :
    LENGTH l₁ = LENGTH l₂ → (ZIP (l₁, l₂) = []) = (l₁ = [] ∧ l₂ = []) := by
  cases l₁ <;> cases l₂ <;> simp [ZIP, LENGTH]

/- HOL4: helper -/
theorem ALL_DISTINCT_MAP {α β : Type} (f : α → β) (l : List α) : ALL_DISTINCT (MAP f l) → ALL_DISTINCT l := by
  induction l with
  | nil => simp [ALL_DISTINCT]
  | cons a l ih => simp only [MAP, List.map_cons, ALL_DISTINCT, List.mem_map] at *; exact fun h => ⟨fun m => h.1 ⟨a, m, rfl⟩, ih h.2⟩

/- HOL4: has_main (freshen_program prog) ⇔ has_main prog -/
theorem has_main_freshen (prog : program) : has_main (freshen_program prog) = has_main prog := by
  hol4 ⟨⟩ (simp_ [oneline freshen_program_def]
  \\ CASE_TAC
  \\ (rename1 (MAP freshen_member members))
  \\ Induct_on members
  \\ simp_ []
  \\ qx_gen_tac member
  \\ gvs [has_main_def, get_member_def, get_member_aux_def]
  \\ Cases_on member
  \\ simp_ [freshen_member_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ imp_res_tac UNZIP_LENGTH
  \\ CASE_TAC
  \\ gvs []
  \\ eq_tac
  \\ rpt strip_tac
  \\ gvs [ZIP_EQ_NIL, UNZIP_EQ_NIL])

/- HOL4: has_main (remove_assert prog) ⇔ has_main prog -/
theorem has_main_remove_assert (prog : program) : has_main (remove_assert prog) = has_main prog := by
  hol4 ⟨⟩ (namedCases_on (prog) ["members"]
  \\ simp_ [remove_assert_def]
  \\ Induct_on members
  >- (simp_ [remove_assert_member_def])
  \\ qx_gen_tac member
  \\ gvs [has_main_def, get_member_def, get_member_aux_def]
  \\ Cases_on member
  \\ simp_ [remove_assert_member_def]
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: helper -/
theorem nsLookup_nsBind_Short {α β γ : Type} (n k : β) (x : γ) (e : «namespace».namespace α β γ) :
    «namespace».nsLookup («namespace».nsBind n x e) («namespace».Short k) =
      if n = k then some x else «namespace».nsLookup e («namespace».Short k) := by
  cases e; simp [«namespace».nsBind, «namespace».nsLookup, ALOOKUP]

/- HOL4: helper -/
theorem nsLookup_nsSing_Short {α β γ : Type} (n k : β) (x : γ) :
    «namespace».nsLookup («namespace».nsSing n x : «namespace».namespace α β γ) («namespace».Short k) =
      if n = k then some x else none := by
  simp [«namespace».nsSing, «namespace».nsLookup, ALOOKUP]

/- HOL4: has_basic_cons (cml_init_env ffi) -/
theorem has_basic_cons_cml_init_env {α : Type} [Nonempty α] (ffi : ffi_state α) :
    has_basic_cons (cml_init_env ffi) := by
  hol4 ⟨⟩ (gvs [cml_init_env_def, prim_sem_env_def, prim_types_program_def, add_to_sem_env_def, evaluate_decs_def, check_dup_ctors_def, combine_dec_result_def, has_basic_cons_def, build_tdefs_def, build_constrs_def, extend_dec_env_def, list_type_num_def]
  \\ simp_ [nsLookup_nsBind_Short, nsLookup_nsSing_Short])

/- HOL4: ExnStamp (cml_init_state ffi ck).next_exn_stamp = ret_stamp -/
theorem cml_init_state_next_exn_stamp {α : Type} [Nonempty α] (ffi : ffi_state α) (ck : Nat) :
    ExnStamp (semanticPrimitives.state.next_exn_stamp (cml_init_state ffi ck)) = ret_stamp := by
  hol4 ⟨⟩ (gvs [cml_init_state_def, prim_sem_env_def, prim_types_program_def, add_to_sem_env_def, evaluate_decs_def, check_dup_ctors_def, combine_dec_result_def, has_basic_cons_def, build_tdefs_def, build_constrs_def, extend_dec_env_def]
  \\ rewrite_tac [ret_stamp_def]
  \\ simp_ [])

/- HOL4: (cml_init_state ffi ck).clock = ck -/
theorem cml_init_state_clock {α : Type} [Nonempty α] (ffi : ffi_state α) (ck : Nat) :
    semanticPrimitives.state.clock (cml_init_state ffi ck) = ck := by
  hol4 ⟨⟩ (gvs [cml_init_state_def])

/- HOL4: cml_init_state ffi (dfy_ck + ck) = cml_init_state ffi dfy_ck with clock := (cml_init_state ffi dfy_ck).clock + ck -/
theorem cml_init_state_extra_clock {α : Type} [Nonempty α] (ffi : ffi_state α) (dfy_ck : Nat) (ck : Nat) :
    cml_init_state ffi (dfy_ck + ck) =
      { cml_init_state ffi dfy_ck with clock := semanticPrimitives.state.clock (cml_init_state ffi dfy_ck) + ck } := by
  hol4 ⟨⟩ (gvs [cml_init_state_def])

/- HOL4: ∀stmt. no_assert_stmt (remove_assert_stmt stmt) -/
theorem no_assert_stmt_remove_assert_stmt (stmt : statement) : no_assert_stmt (remove_assert_stmt stmt) := by
  hol4 ⟨stmt⟩ (recInduct remove_assert_stmt_ind
  \\ simp_ [no_assert_stmt_def, remove_assert_stmt_def])

/- HOL4: no_assert_member (remove_assert_member member) -/
theorem no_assert_member_remove_assert_member (member : member_decl) :
    no_assert_member (remove_assert_member member) := by
  hol4 ⟨⟩ (Cases_on member
  \\ simp_ [no_assert_member_def, remove_assert_member_def]
  \\ simp_ [no_assert_stmt_remove_assert_stmt])

/- HOL4: ∀prog. no_assert (remove_assert prog) -/
theorem no_assert_remove_assert (prog : program) : no_assert (remove_assert prog) := by
  hol4 ⟨prog⟩ (namedCases ["members"]
  \\ simp_ [no_assert_def, remove_assert_def]
  \\ Induct_on members
  >- (simp_ [])
  \\ simp_ [no_assert_member_remove_assert_member])

/- HOL4: ∀stmt₀ m₀ m₁ m₂ cnt₀ cnt₁ stmt₁. no_assert_stmt stmt₀ ∧ freshen_stmt m₀ m₁ m₂ cnt₀ stmt₀ = (cnt₁,stmt₁) ⇒ no_assert_stmt stmt₁ -/
theorem no_assert_member_freshen_member (stmt₀ : statement) (m₀ : List (mlstring × Nat)) (m₁ : List (mlstring × Nat)) (m₂ : List (mlstring × Nat)) (cnt₀ : Nat) (cnt₁ : Nat) (stmt₁ : statement) :
    no_assert_stmt stmt₀ ∧ freshen_stmt m₀ m₁ m₂ cnt₀ stmt₀ = (cnt₁, stmt₁) → no_assert_stmt stmt₁ := by
  hol4 ⟨stmt₀ m₀ m₁ m₂ cnt₀ cnt₁ stmt₁⟩ (Induct
  \\ rpt strip_tac
  \\ gvs [freshen_stmt_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ gvs [no_assert_stmt_def]
  \\ res_tac
  \\ simp_ [])

/- HOL4: no_assert_member member ⇒ no_assert_member (freshen_member member) -/
theorem no_assert_member_freshen_member_2 (member : member_decl) :
    no_assert_member member → no_assert_member (freshen_member member) := by
  hol4 ⟨⟩ (strip_tac
  \\ Cases_on member
  \\ simp_ [freshen_member_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ gvs [no_assert_member_def]
  \\ drule_all no_assert_member_freshen_member
  \\ simp_ [])

/- HOL4: no_assert prog ⇒ no_assert (freshen_program prog) -/
theorem no_assert_freshen (prog : program) : no_assert prog → no_assert (freshen_program prog) := by
  hol4 ⟨⟩ (namedCases_on (prog) ["members"]
  \\ simp_ [no_assert_def, freshen_program_def]
  \\ Induct_on members
  >- (simp_ [])
  \\ rpt strip_tac
  \\ fs []
  \\ drule no_assert_member_freshen_member_2
  \\ simp_ [])

/- HOL4: ∀dfy_ck prog s cml_decs ffi.
    evaluate_program dfy_ck prog = (s,Rcont) ∧ compile prog = INR cml_decs ⇒
    ∃ck t' m' r_cml.
      evaluate_decs (cml_init_state ffi (dfy_ck + ck)) (cml_init_env ffi) cml_decs = (t',r_cml) ∧
      state_rel m' FEMPTY s t' (cml_init_env ffi) ∧ stmt_res_rel Rcont r_cml -/
theorem correct_compile {ffiT : Type} [Nonempty ffiT] (dfy_ck : Nat) (prog : program) (s : dafny_semanticPrimitives.state) (cml_decs : List dec) (ffi : ffi_state ffiT) :
    evaluate_program dfy_ck prog = (s, stmt_result.Rcont) ∧ compile prog = Sum.inr cml_decs →
      ∃ ck t' m' r_cml,
        evaluate_decs (cml_init_state ffi (dfy_ck + ck)) (cml_init_env ffi) cml_decs = (t', r_cml) ∧
          state_rel m' FEMPTY s t' (cml_init_env ffi) ∧ stmt_res_rel stmt_result.Rcont r_cml := by
  hol4 ⟨dfy_ck prog s cml_decs ffi⟩ (rpt strip_tac
  \\ rewrite_tac [cml_init_state_extra_clock]
  \\ irule correct_from_program
  \\ simp_ []
  \\ irule_at has_basic_cons_cml_init_env
  \\ irule_at cml_init_state_next_exn_stamp
  \\ simp_ [cml_init_state_clock]
  \\ fs [compile_def]
  \\ first_x_assum irule_at
  >- (irule correct_freshen_program
      \\ simp_ []
      \\ irule correct_remove_assert
      \\ simp_ [])
  >- ((drule evaluate_program_rcont_has_main
       \\ disch_then assume_tac)
      \\ with_thm has_main_freshen (qspecl_then [remove_assert prog] assume_tac)
      \\ fs [has_main_remove_assert]
      \\ with_thm no_assert_remove_assert (qspecl_then [prog] assume_tac)
      \\ (drule no_assert_freshen
          \\ disch_then assume_tac)
      \\ namedCases_on (prog) ["members"]
      \\ gvs [valid_prog_def, freshen_program_def, remove_assert_def]
      \\ rpt strip_tac
      >- (simp_ [every_is_fresh_member_map_freshen_member])
      >- (simp_ [every_no_shadow_method_freshen_member])
      >- (fs [no_assert_def])))

/- HOL4: ∀members deps. result_mmap (dependencies members') members = INR deps ⇒ MAP FST deps = members -/
theorem result_mmap_dependencies_map_fst (members' : List member_decl) (members : List member_decl) (deps : List (member_decl × List member_decl)) :
    result_mmap (dependencies members') members = Sum.inr deps → MAP Prod.fst deps = members := by
  hol4 ⟨members deps⟩ (Induct
  >- (simp_ [result_mmap_def])
  \\ rpt strip_tac
  \\ gvs [result_mmap_def, oneline bind_def, dependencies_def, AllCaseEqs])

/- HOL4: result_mmap (dependencies members) members = INR deps ⇒ (MEM member (MAP FST deps) ⇔ MEM member members) -/
theorem mem_result_mmap_dependencies (members : List member_decl) (deps : List (member_decl × List member_decl)) (member : member_decl) :
    result_mmap (dependencies members) members = Sum.inr deps →
      MEM member (MAP Prod.fst deps) = MEM member members := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ (drule result_mmap_dependencies_map_fst
      \\ disch_then assume_tac)
  \\ gvs [])

/- HOL4: result_mmap (dependencies members₁) members = INR deps ⇒ (ALL_DISTINCT (MAP FST deps) ⇔ ALL_DISTINCT members) -/
theorem distinct_result_mmap_dependencies (members₁ : List member_decl) (members : List member_decl) (deps : List (member_decl × List member_decl)) :
    result_mmap (dependencies members₁) members = Sum.inr deps → ALL_DISTINCT (MAP Prod.fst deps) = ALL_DISTINCT members := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ (drule result_mmap_dependencies_map_fst
      \\ disch_then assume_tac)
  \\ gvs [])

/- HOL4: helper -/
theorem partition_mem (n : Nat) (reach) (k : Nat) (ks : List Nat) : ∀ acc : List Nat × List Nat × List Nat,
    (k ∈ (topological_sort.partition n ks reach acc).1 ∨ k ∈ (topological_sort.partition n ks reach acc).2.1 ∨ k ∈ (topological_sort.partition n ks reach acc).2.2) ↔
      k ∈ ks ∨ k ∈ acc.1 ∨ k ∈ acc.2.1 ∨ k ∈ acc.2.2 := by
  induction ks with
  | nil => intro acc; simp [topological_sort.partition]
  | cons a ks ih =>
    rintro ⟨xs, ys, zs⟩
    unfold topological_sort.partition
    repeat' split
    all_goals (rw [ih]; simp only [List.mem_cons]; grind)

/- HOL4: helper -/
theorem top_sort_aux_mem (k : Nat) (l : List Nat) (reach) (acc : List (List Nat)) :
    k ∈ (topological_sort.top_sort_aux l reach acc).flatten ↔ k ∈ l ∨ k ∈ acc.flatten := by
  induction l, reach, acc using topological_sort.top_sort_aux.induct with
  | case1 => simp [topological_sort.top_sort_aux]
  | case2 n ns reach acc ih1 ih2 =>
    have h := partition_mem n reach k ns ([], [], [])
    rw [topological_sort.top_sort_aux]; simp only []; rw [ih2]
    simp only [List.flatten_cons, List.mem_append, ih1, List.mem_cons] at h ⊢
    simp at h; grind

/- HOL4: helper -/
theorem MAPi_mapIdx {α β : Type} (l : List α) : ∀ f : Nat → α → β, MAPi f l = l.mapIdx f := by
  induction l with
  | nil => intro f; simp [MAPi]
  | cons a l ih => intro f; simp [MAPi, ih, List.mapIdx_cons]; try rfl

/- HOL4: helper -/
theorem ALOOKUP_index {α : Type} (l : List α) (k : Nat) : ∀ m, ALOOKUP (l.mapIdx fun i n => (m + i, n)) (m + k) = l[k]? := by
  induction l generalizing k with
  | nil => intro m; simp [ALOOKUP]
  | cons a l ih =>
    intro m; rw [List.mapIdx_cons, ALOOKUP]
    cases k with
    | zero => simp
    | succ k =>
      have h := ih k (m + 1)
      have e : (fun i n => (m + (i + 1), n)) = fun i (n : α) => (m + 1 + i, n) := by funext i n; congr 1; omega
      rw [e, show m + (k + 1) = m + 1 + k by omega, h]; simp; omega

/- HOL4: helper -/
theorem FLAT_flatten {α : Type} (l : List (List α)) : FLAT l = l.flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [FLAT, ih]

/- HOL4: helper -/
theorem top_sort_any_mem {α : Type} [Nonempty α] (lets : List (α × List α)) (x : α) :
    MEM x (FLAT (top_sort_any lets)) = MEM x (MAP Prod.fst lets) := by
  cases lets with
  | nil => simp [top_sort_any, NULL, FLAT]
  | cons a lets =>
    generalize e : a :: lets = l
    have hn : NULL l = False := by subst e; simp [NULL]
    simp only [top_sort_any, hn, if_false, topological_sort.top_sort, MAPi_mapIdx, Hol4Facts.lookup_fromAList, FLAT_flatten, MAP, MEM, eq_iff_iff]
    show x ∈ (List.map (List.map _) _).flatten ↔ _
    rw [← List.map_flatten, List.mem_map]
    simp only [top_sort_aux_mem]
    have hl : ∀ k, ALOOKUP (List.mapIdx (fun i n => (i, n)) (l.map Prod.fst)) k = (l.map Prod.fst)[k]? := by
      intro k; have := ALOOKUP_index (l.map Prod.fst) k 0; simpa using this
    have hr : ∀ {σ : Type} (g : List α → σ), (l.mapIdx fun i x => (i, g x.snd)).map Prod.fst = List.range l.length := by
      intro σ g; apply List.ext_getElem <;> simp
    simp only [hl, hr (topological_sort.to_nums _), List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk := hk.resolve_right (by simp)
      rw [List.getElem?_eq_getElem (by simpa using hk)]
      exact List.getElem_mem _
    · intro h
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
      exact ⟨k, .inl (by simpa using hk), by rw [List.getElem?_eq_getElem hk]⟩

/- HOL4: ALL_DISTINCT (MAP FST deps) ⇒ (MEM member (FLAT (top_sort_any deps)) ⇔ MEM member (MAP FST deps)) -/
theorem mem_flat_top_sort_any {α : Type} [Nonempty α] (deps : List (α × List α)) (member : α) :
    ALL_DISTINCT (MAP Prod.fst deps) →
      MEM member (FLAT (top_sort_any deps)) = MEM member (MAP Prod.fst deps) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ [top_sort_any_mem])

/- HOL4: top_sorted_deps members = INR top_sorted_methods ∧ ALL_DISTINCT members ⇒ (MEM member (FLAT top_sorted_methods) ⇔ MEM member members) -/
theorem mem_top_sorted_deps (members : List member_decl) (top_sorted_methods : List (List member_decl)) (member : member_decl) :
    top_sorted_deps members = Sum.inr top_sorted_methods ∧ ALL_DISTINCT members →
      MEM member (FLAT top_sorted_methods) = MEM member members := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [top_sorted_deps_def, oneline bind_def, AllCaseEqs]
  \\ (drule distinct_result_mmap_dependencies
      \\ disch_then assume_tac)
  \\ (drule mem_result_mmap_dependencies
      \\ disch_then assume_tac)
  \\ gvs []
  \\ (drule mem_flat_top_sort_any
      \\ disch_then assume_tac)
  \\ gvs [])

/- HOL4: ∀top_sorted_methods rank mets.
    MEM (Method name ins reqs ens reads decreases outs mods body) (FLAT top_sorted_methods) ∧ to_mets_aux rank top_sorted_methods = INR mets ⇒
    ∃rank'.
      MEM (Method name <|ins := ins; reqs := reqs; ens := ens; reads := reads; decreases := decreases; outs := outs; mods := mods; rank := rank'|> body) mets -/
theorem mem_to_mets_aux_lr (name : mlstring) (ins : List (mlstring × type)) (reqs : List dafny_ast.exp) (ens : List dafny_ast.exp) (reads : List dafny_ast.exp) (decreases : List dafny_ast.exp) (outs : List (mlstring × type)) (mods : List dafny_ast.exp) (body : statement) (top_sorted_methods : List (List member_decl)) (rank : Nat) (mets : List met) :
    MEM (member_decl.Method name ins reqs ens reads decreases outs mods body) (FLAT top_sorted_methods) ∧
        to_mets_aux rank top_sorted_methods = Sum.inr mets →
      ∃ rank',
        IN
          (met.Method name
            {
              ins := ins, reqs := reqs, ens := ens, reads := reads, decreases := decreases, outs := outs, mods := mods,
              rank := rank' : met_spec }
            body)
          (LIST_TO_SET mets) := by
  hol4 ⟨top_sorted_methods rank mets⟩ (Induct
  >- (simp_ [])
  \\ rpt strip_tac
  \\ gvs [to_mets_aux_def, oneline bind_def, AllCaseEqs]
  >- (drule_all mem_result_mmap_lr
      \\ simp_ [to_met_def, oneline bind_def, AllCaseEqs]
      \\ strip_tac
      \\ (rename1 (result_mmap (to_met rank)))
      \\ qexists_tac (rank)
      \\ simp_ [])
  \\ last_x_assum drule
  \\ disch_then (choose rank' assume_tac)
  \\ qexists_tac (rank')
  \\ simp_ [])

/- HOL4: MEM (Method name ins reqs ens reads decreases outs mods body) (FLAT top_sorted_methods) ∧ to_mets top_sorted_methods = INR mets ⇒
  ∃rank. MEM (Method name <|ins := ins; reqs := reqs; ens := ens; reads := reads; decreases := decreases; outs := outs; mods := mods; rank := rank|> body) mets -/
theorem mem_to_mets_lr (name : mlstring) (ins : List (mlstring × type)) (reqs : List dafny_ast.exp) (ens : List dafny_ast.exp) (reads : List dafny_ast.exp) (decreases : List dafny_ast.exp) (outs : List (mlstring × type)) (mods : List dafny_ast.exp) (body : statement) (top_sorted_methods : List (List member_decl)) (mets : List met) :
    MEM (member_decl.Method name ins reqs ens reads decreases outs mods body) (FLAT top_sorted_methods) ∧
        to_mets top_sorted_methods = Sum.inr mets →
      ∃ rank,
        IN
          (met.Method name
            {
              ins := ins, reqs := reqs, ens := ens, reads := reads, decreases := decreases, outs := outs, mods := mods,
              rank := rank : met_spec }
            body)
          (LIST_TO_SET mets) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [to_mets_def]
  \\ drule_all mem_to_mets_aux_lr
  \\ simp_ [])

/- HOL4: ∀top_sorted_methods rank mets.
    MEM (Method name mspec body) mets ∧ to_mets_aux rank top_sorted_methods = INR mets ⇒
    MEM (Method name mspec.ins mspec.reqs mspec.ens mspec.reads mspec.decreases mspec.outs mspec.mods body) (FLAT top_sorted_methods) -/
theorem mem_to_mets_aux_rl (name : mlstring) (mspec : met_spec) (body : statement) (top_sorted_methods : List (List member_decl)) (rank : Nat) (mets : List met) :
    MEM (met.Method name mspec body) mets ∧ to_mets_aux rank top_sorted_methods = Sum.inr mets →
      IN
        (member_decl.Method name (met_spec.ins mspec) (met_spec.reqs mspec) (met_spec.ens mspec) (met_spec.reads mspec)
          (met_spec.decreases mspec) (met_spec.outs mspec) (met_spec.mods mspec) body)
        (LIST_TO_SET (FLAT top_sorted_methods)) := by
  hol4 ⟨top_sorted_methods rank mets⟩ (Induct
  >- (simp_ [to_mets_aux_def])
  \\ rpt strip_tac
  \\ gvs [to_mets_aux_def, oneline bind_def, AllCaseEqs]
  >- (drule_all mem_result_mmap_rl
      \\ simp_ [oneline to_met_def, oneline bind_def, AllCaseEqs]
      \\ strip_tac
      \\ gvs [])
  \\ last_x_assum drule_all
  \\ simp_ [])

/- HOL4: MEM (Method name mspec body) mets ∧ to_mets top_sorted_methods = INR mets ⇒
  MEM (Method name mspec.ins mspec.reqs mspec.ens mspec.reads mspec.decreases mspec.outs mspec.mods body) (FLAT top_sorted_methods) -/
theorem mem_to_mets_rl (name : mlstring) (mspec : met_spec) (body : statement) (mets : List met) (top_sorted_methods : List (List member_decl)) :
    MEM (met.Method name mspec body) mets ∧ to_mets top_sorted_methods = Sum.inr mets →
      IN
        (member_decl.Method name (met_spec.ins mspec) (met_spec.reqs mspec) (met_spec.ens mspec) (met_spec.reads mspec)
          (met_spec.decreases mspec) (met_spec.outs mspec) (met_spec.mods mspec) body)
        (LIST_TO_SET (FLAT top_sorted_methods)) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [to_mets_def]
  \\ drule_all mem_to_mets_aux_rl
  \\ simp_ [])

/- HOL4: MEM (Method name ins reqs ens reads decreases outs mods body) members ∧ rank_methods members = INR mets ∧ ALL_DISTINCT members ⇒
  ∃rank. MEM (Method name <|ins := ins; reqs := reqs; ens := ens; reads := reads; decreases := decreases; outs := outs; mods := mods; rank := rank|> body) mets -/
theorem mem_rank_methods_lr (name : mlstring) (ins : List (mlstring × type)) (reqs : List dafny_ast.exp) (ens : List dafny_ast.exp) (reads : List dafny_ast.exp) (decreases : List dafny_ast.exp) (outs : List (mlstring × type)) (mods : List dafny_ast.exp) (body : statement) (members : List member_decl) (mets : List met) :
    MEM (member_decl.Method name ins reqs ens reads decreases outs mods body) members ∧
        rank_methods members = Sum.inr mets ∧ ALL_DISTINCT members →
      ∃ rank,
        IN
          (met.Method name
            {
              ins := ins, reqs := reqs, ens := ens, reads := reads, decreases := decreases, outs := outs, mods := mods,
              rank := rank : met_spec }
            body)
          (LIST_TO_SET mets) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [rank_methods_def, oneline bind_def, AllCaseEqs]
  \\ (drule_all mem_top_sorted_deps
      \\ disch_then (qspecl_then [member_decl.Method name ins reqs ens reads decreases outs mods body] assume_tac))
  \\ gvs []
  \\ drule_all mem_to_mets_lr
  \\ simp_ [])

/- HOL4: MEM (Method name mspec body) mets ∧ rank_methods members = INR mets ∧ ALL_DISTINCT members ⇒
  MEM (Method name mspec.ins mspec.reqs mspec.ens mspec.reads mspec.decreases mspec.outs mspec.mods body) members -/
theorem mem_rank_methods_rl (name : mlstring) (mspec : met_spec) (body : statement) (mets : List met) (members : List member_decl) :
    MEM (met.Method name mspec body) mets ∧ rank_methods members = Sum.inr mets ∧ ALL_DISTINCT members →
      IN
        (member_decl.Method name (met_spec.ins mspec) (met_spec.reqs mspec) (met_spec.ens mspec) (met_spec.reads mspec)
          (met_spec.decreases mspec) (met_spec.outs mspec) (met_spec.mods mspec) body)
        (LIST_TO_SET members) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [rank_methods_def, oneline bind_def, AllCaseEqs]
  \\ (drule_all mem_to_mets_rl
      \\ disch_then assume_tac)
  \\ (drule_all mem_top_sorted_deps
      \\ disch_then assume_tac)
  \\ gvs [])

/- HOL4: get_member_aux name members = SOME (Method name' ins reqs ens reads decreases outs mods body) ∧ rank_methods members = INR mets ∧ ALL_DISTINCT members ⇒
  ∃rank. MEM (Method name' <|ins := ins; reqs := reqs; ens := ens; reads := reads; decreases := decreases; outs := outs; mods := mods; rank := rank|> body) mets -/
theorem get_member_aux_rank_methods (name : mlstring) (members : List member_decl) (name' : mlstring) (ins : List (mlstring × type)) (reqs : List dafny_ast.exp) (ens : List dafny_ast.exp) (reads : List dafny_ast.exp) (decreases : List dafny_ast.exp) (outs : List (mlstring × type)) (mods : List dafny_ast.exp) (body : statement) (mets : List met) :
    get_member_aux name members = some (member_decl.Method name' ins reqs ens reads decreases outs mods body) ∧
        rank_methods members = Sum.inr mets ∧ ALL_DISTINCT members →
      ∃ rank,
        IN
          (met.Method name'
            {
              ins := ins, reqs := reqs, ens := ens, reads := reads, decreases := decreases, outs := outs, mods := mods,
              rank := rank : met_spec }
            body)
          (LIST_TO_SET mets) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ (drule get_member_aux_some_mem
      \\ disch_then assume_tac)
  \\ drule_all mem_rank_methods_lr
  \\ simp_ [])

/- HOL4: ALL_DISTINCT (MAP member_name members) ∧ MEM member members ⇒ get_member_aux (member_name member) members = SOME member -/
theorem mem_get_member_aux (members : List member_decl) (member : member_decl) :
    ALL_DISTINCT (MAP member_name members) ∧ MEM member members →
      get_member_aux (member_name member) members = some member := by
  hol4 ⟨⟩ (Induct_on members
  >- (simp_ [get_member_aux_def])
  \\ rpt strip_tac
  \\ gvs []
  >- (simp_ [get_member_aux_def]
      \\ CASE_TAC
      \\ gvs [member_name_def])
  \\ simp_ [get_member_aux_def]
  \\ CASE_TAC
  \\ gvs [member_name_def]
  \\ CASE_TAC
  \\ gvs []
  \\ with_thm MEM_MAP_f (qspecl_then [member_name, members, member] assume_tac)
  \\ gvs [])

/- HOL4: dafny_env.prog = Program members ∧ rank_methods members = INR mets ∧ ALL_DISTINCT (MAP member_name members) ⇒ compatible_env dafny_env (set mets) -/
theorem rank_methods_compatible_env (dafny_env : dafny_semanticPrimitives.sem_env) (members : List member_decl) (mets : List met) :
    dafny_semanticPrimitives.sem_env.prog dafny_env = program.Program members ∧
        rank_methods members = Sum.inr mets ∧ ALL_DISTINCT (MAP member_name members) →
      compatible_env dafny_env (LIST_TO_SET mets) := by
  hol4 ⟨⟩ (gvs [compatible_env_def]
  \\ rpt strip_tac
  \\ (drule_all ALL_DISTINCT_MAP
      \\ disch_then assume_tac)
  \\ (drule_all mem_rank_methods_rl
      \\ disch_then assume_tac)
  \\ simp_ [get_member_def]
  \\ drule_all mem_get_member_aux
  \\ simp_ [])

/- HOL4: ∀names vs. OPT_MMAP (read_local s.locals) names = SOME vs ∧ state_inv s ⇒ EVERY (value_inv s.heap) vs -/
theorem opt_mmap_read_local_every_value_inv (s : dafny_semanticPrimitives.state) (names : List mlstring) (vs : List value) :
    OPT_MMAP (read_local (dafny_semanticPrimitives.state.locals s)) names = some vs ∧ state_inv s →
      EVERY (value_inv (dafny_semanticPrimitives.state.heap s)) vs := by
  hol4 ⟨names vs⟩ (Induct
  \\ simp_ [PULL_EXISTS]
  \\ rpt strip_tac
  \\ gvs []
  >- (gvs [OPT_MMAP])
  \\ gvs [OPT_MMAP, AllCaseEqs]
  \\ drule_all read_local_value_inv
  \\ simp_ [])

/- HOL4: eval_stmt s env stmt st' (Rstop Sret) ⇒ eval_stmt s env (remove_assert_stmt stmt) st' (Rstop Sret) -/
theorem eval_stmt_remove_assert_stmt (s : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (stmt : statement) (st' : dafny_semanticPrimitives.state) :
    eval_stmt s env stmt st' (stmt_result.Rstop stop.Sret) →
      eval_stmt s env (remove_assert_stmt stmt) st' (stmt_result.Rstop stop.Sret) := by
  hol4 ⟨⟩ (simp_ [eval_stmt_def]
  \\ rpt strip_tac
  \\ drule correct_remove_assert_stmt
  \\ simp_ []
  \\ disch_then irule_at)

/- HOL4: ∀stmt. is_fresh_stmt stmt ⇒ is_fresh_stmt (remove_assert_stmt stmt) -/
theorem is_fresh_stmt_remove_assert_stmt (stmt : statement) :
    is_fresh_stmt stmt → is_fresh_stmt (remove_assert_stmt stmt) := by
  hol4 ⟨stmt⟩ (recInduct remove_assert_stmt_ind
  \\ rpt strip_tac
  \\ gvs [is_fresh_stmt_def, remove_assert_stmt_def]
  >~ [(Dec lcl)]
  >- (Cases_on lcl
      \\ gvs [is_fresh_stmt_def, remove_assert_stmt_def]))

/- HOL4: ∀stmt xs. no_shadow xs stmt ⇒ no_shadow xs (remove_assert_stmt stmt) -/
theorem no_shadow_remove_assert_stmt (stmt : statement) (xs : mlstring → Prop) :
    no_shadow xs stmt → no_shadow xs (remove_assert_stmt stmt) := by
  hol4 ⟨stmt xs⟩ (recInduct remove_assert_stmt_ind
  \\ rpt strip_tac
  \\ gvs [no_shadow_def, remove_assert_stmt_def]
  >~ [(Dec lcl)]
  >- (Cases_on lcl
      \\ gvs [no_shadow_def, remove_assert_stmt_def]))

/- HOL4: ∀dafny_env name name' ins reqs ens reads decrs outs mods body s lvl body_cml m l t env_cml mod_vars mod_locs base.
    vc_ok dafny_env.prog ∧
    get_member name dafny_env.prog = SOME (Method name' ins reqs ens reads decrs outs mods body) ∧
    conditions_hold s dafny_env reqs ∧ from_stmt (remove_assert_stmt body) lvl = INR body_cml ∧
    state_rel m l s t env_cml ∧ ALL_DISTINCT (MAP FST ins ++ MAP FST outs) ∧ mods_ok s.locals mods mod_vars mod_locs ∧
    state_ok s ins outs ∧ no_overload dafny_env.prog ∧ stmt_ok s.locals body ∧ base_at_most base t.refs l ∧
    env_rel dafny_env env_cml ⇒
    ∃s' ck ck₁ t' m'.
      eval_stmt s dafny_env body s' (Rstop Sret) ∧ valid_mod s.heap (MAP get_loc mod_locs) s'.heap ∧
      conditions_hold s' dafny_env (MAP (wrap_Old (set (MAP FST ins))) ens) ∧ can_read_outs s' dafny_env outs ∧
      evaluate (t with clock := ck) env_cml [body_cml] = (t',Rerr (Rraise (Conv (SOME ret_stamp) []))) ∧
      store_preserve (FRANGE m) base t.refs t'.refs ∧ state_rel m' l (s' with clock := ck₁) t' env_cml ∧ m ⊑ m' ∧
      is_extension t.refs m m' ∧ cml_state_preserved t t' -/
theorem vc_ok_imp {ffi : Type} [Nonempty ffi] (dafny_env : dafny_semanticPrimitives.sem_env) (name : mlstring) (name' : mlstring) (ins : List (mlstring × type)) (reqs : List dafny_ast.exp) (ens : List dafny_ast.exp) (reads : List dafny_ast.exp) (decrs : List dafny_ast.exp) (outs : List (mlstring × type)) (mods : List dafny_ast.exp) (body : statement) (s : dafny_semanticPrimitives.state) (lvl : Nat) (body_cml : ast.exp) (m : fmap Nat Nat) (l : fmap mlstring Nat) (t : semanticPrimitives.state ffi) (env_cml : semanticPrimitives.sem_env v) (mod_vars : List mlstring) (mod_locs : List (Nat × Nat × type)) (base : Nat) :
    vc_ok (dafny_semanticPrimitives.sem_env.prog dafny_env) ∧
        get_member name (dafny_semanticPrimitives.sem_env.prog dafny_env) =
            some (member_decl.Method name' ins reqs ens reads decrs outs mods body) ∧
          conditions_hold s dafny_env reqs ∧
            from_stmt (remove_assert_stmt body) lvl = Sum.inr body_cml ∧
              state_rel m l s t env_cml ∧
                ALL_DISTINCT (APPEND (MAP Prod.fst ins) (MAP Prod.fst outs)) ∧
                  mods_ok (dafny_semanticPrimitives.state.locals s) mods mod_vars mod_locs ∧
                    state_ok s ins outs ∧
                      no_overload (dafny_semanticPrimitives.sem_env.prog dafny_env) ∧
                        stmt_ok (dafny_semanticPrimitives.state.locals s) body ∧
                          base_at_most base (semanticPrimitives.state.refs t) l ∧ env_rel dafny_env env_cml →
      ∃ s' ck ck₁ t' m',
        eval_stmt s dafny_env body s' (stmt_result.Rstop stop.Sret) ∧
          valid_mod (dafny_semanticPrimitives.state.heap s) (MAP get_loc mod_locs)
              (dafny_semanticPrimitives.state.heap s') ∧
            conditions_hold s' dafny_env (MAP (wrap_Old (LIST_TO_SET (MAP Prod.fst ins))) ens) ∧
              can_read_outs s' dafny_env outs ∧
                evaluate { t with clock := ck } env_cml [body_cml] = (t', Rerr (Rraise (Conv (some ret_stamp) []))) ∧
                  store_preserve (FRANGE m) base (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
                    state_rel m' l { s' with clock := ck₁ } t' env_cml ∧
                      SUBMAP m m' ∧ is_extension (semanticPrimitives.state.refs t) m m' ∧ cml_state_preserved t t' := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ namedCases_on (dafny_semanticPrimitives.sem_env.prog dafny_env) ["members"]
  \\ fs [no_overload_def]
  \\ (drule ALL_DISTINCT_MAP
      \\ disch_then assume_tac)
  \\ gvs [vc_ok_def, vcg_def, oneline bind_def, AllCaseEqs]
  \\ (drule_all rank_methods_compatible_env
      \\ disch_then assume_tac)
  \\ (drule_all mets_vcg_correct
      \\ disch_then assume_tac)
  \\ fs [get_member_def]
  \\ drule_all get_member_aux_rank_methods
  \\ rpt strip_tac
  \\ drule methods_correct
  \\ disch_then drule
  \\ simp_ []
  \\ disch_then (qspecl_then [s, mod_vars, mod_locs, dafny_env] mp_tac)
  \\ fs [mods_ok_def, state_ok_def]
  \\ rpt strip_tac
  \\ first_x_assum irule_at
  \\ simp_ [can_read_outs_def]
  >- (first_x_assum irule_at)
  \\ (drule eval_stmt_remove_assert_stmt
      \\ disch_then assume_tac)
  \\ gvs [eval_stmt_def]
  \\ drule correct_from_stmt
  \\ disch_then drule
  \\ (rename1 (dafny_evaluate.evaluate_stmt (dafny_semanticPrimitives.state.mk ck₁ _ _ _ _ _ _) _ _))
  \\ disch_then (qspecl_then [ffi, m, l, { t with clock := ck₁ }, env_cml, base] mp_tac)
  \\ simp_ []
  \\ impl_tac
  >- (gvs [dafny_to_cakemlProof.state_rel, stmt_ok_def]
      \\ simp_ [no_assert_stmt_remove_assert_stmt]
      \\ gvs [is_fresh_stmt_remove_assert_stmt, no_shadow_remove_assert_stmt])
  \\ rpt strip_tac
  \\ namedCases_on (r_cml) ["v", "err"]
  \\ gvs [stmt_res_rel_def]
  \\ Cases_on err
  \\ gvs [stmt_res_rel_def]
  \\ first_x_assum irule_at
  \\ simp_ []
  \\ first_x_assum irule_at
  \\ simp_ []
  \\ gvs [cml_state_preserved_def])

end dafny_compilerProof
