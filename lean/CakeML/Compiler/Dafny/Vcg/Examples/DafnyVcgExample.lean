import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.Vcg.Examples.DafnyVcgExampleDefs
import CakeML.Semantics.Ast
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Evaluate
import CakeML.Compiler.Dafny.Proofs.DafnyToCakemlProof
import CakeML.Semantics.Namespace
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluate
import CakeML.Compiler.Dafny.Semantics.DafnyEvalRel
import CakeML.Compiler.Dafny.DafnyFreshen
import CakeML.Compiler.Dafny.Vcg.DafnyWpCalc
import CakeML.Compiler.Dafny.Vcg.DafnyVcg
import CakeML.Compiler.Dafny.ResultMonad
import CakeML.Compiler.Dafny.Proofs.DafnyCompilerProof
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Translator.MlTranslator
import CakeML.Hol4.Facts
import CakeML.Hol4.Lists
import CakeML.Hol4.Maps
import CakeML.Hol4.Arith

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors dafny_semanticPrimitives dafny_evaluateProps dafny_freshen dafny_freshenProof dafny_remove_assert dafny_remove_assertProof dafny_to_cakeml dafny_to_cakemlProof dafny_compiler mlstring primTypes evaluate semanticPrimitives «namespace» dafny_vcg dafny_vcgProof alist dafny_ast dafny_misc dafnyProps dafny_evaluate mlint ast result_monad evaluateProps ffi namespaceProps integer ast_sexp mlsexp sexp_to_dafny misc toto mllist typeSystem fpSem machine_ieee dafny_wp_calc mlvector gcd words string semanticPrimitivesProps alignment arithmetic blast bitstring bag byte combin container list pred_set finite_map rich_list llist option pair sorting relation comparison bit sptree set_sep indexedLists integer_word address path res_quan lprefix_lub mergesort topological_sort dafny_eval_rel regexp_compiler dafny_compilerProof ml_translator
hol4_simps tokenUtils.isInt_def tokenUtils.isString_def tokenUtils.isAlphaT_def tokenUtils.isSymbolT_def tokenUtils.isAlphaSym_def tokenUtils.isTyvarT_def tokenUtils.isWhitespaceT_def tokenUtils.isCharT_def tokenUtils.isWordT_def tokenUtils.isLongidT_def tokenUtils.destLongidT_def tokenUtils.destLongidT_EQ_SOME tokenUtils.destTyvarPT_def tokenUtils.destLf_def tokenUtils.destTOK_def tokenUtils.destAlphaT_def tokenUtils.destAlphaT_EQ_SOME tokenUtils.destSymbolT_def tokenUtils.destSymbolT_EQ_SOME tokenUtils.destIntT_def tokenUtils.destCharT_def tokenUtils.destStringT_def tokenUtils.destWordT_def tokenUtils.destFFIT_def tokenUtils.destREPLIDT_def gram.isLongModidT_def weakening.weak_ns_mods_refl cmlPtreeConversion.destFFIop_def cmlPtreeConversion.ptree_ModPath_LongidT lexer_fun.read_while_EMPTY typeSound.v_unchanged typeSysProps.unchanged_tenv typeSysProps.union_decls_assoc typeSysProps.union_decls_mods typeSysProps.union_decls_empty typeSysProps.extend_dec_tenv_assoc typeSysProps.tenv_val_ok_nsEmpty typeSysProps.tenv_ctor_ok_nsEmpty typeSysProps.tenv_abbrev_ok_nsEmpty typeSysProps.tenv_ok_empty typeSysProps.tenv_ctor_ok_merge typeSysProps.bind_tvar_rewrites typeSysProps.bind_tvar0 typeSysProps.num_tvs_bind_var_list typeSysProps.num_tvs_db_merge typeSysProps.num_tvs_deBruijn_subst_tenvE typeSysProps.type_ds_empty typeSysProps.type_ds_sing typeSysProps.type_prog_empty typeSysProps.type_prog_sing typeSysProps.tenv_names_def typeSystem.t_of_def typeSystem.supported_test_def typeSystem.supported_arith_def typeSystem.supported_conversion_def mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set namespaceProps.mk_id_11 namespaceProps.id_to_mods_mk_id namespaceProps.id_to_namemods_mk_id namespaceProps.nsLookup_nsEmpty namespaceProps.nsLookupMod_nsEmpty namespaceProps.nsOpen_nil namespaceProps.nsOpen_cons namespaceProps.nsAppend_nsEmpty namespaceProps.alist_to_ns_nil namespaceProps.nsSub_nsEmpty namespaceProps.nsAll_nsEmpty namespaceProps.nsAll2_nsEmpty namespaceProps.nsDom_nsEmpty namespaceProps.nsDomMod_nsEmpty namespaceProps.nsMap_nsEmpty namespaceProps.nsBind_nsEmpty namespaceProps.alist_to_ns_cons namespaceProps.nsAppend_nsBind namespaceProps.nsAppend_alist_to_ns namespaceProps.nsAppend_assoc namespaceProps.nsLookup_nsBind namespaceProps.nsAppend_nsSing namespaceProps.nsLookup_nsSing namespaceProps.nsAll_nsSing namespaceProps.nsAll2_nsSing namespaceProps.nsMap_nsSing namespaceProps.nsLookupMod_nsSing namespaceProps.nsBind_11 namespaceProps.nsDom_nsBind namespaceProps.nsDom_nsSing namespaceProps.nsDomMod_nsBind namespaceProps.nsDomMod_nsSing namespaceProps.nsLookupMod_alist_to_ns namespaceProps.alist_to_ns_11 namespaceProps.nsDom_alist_to_ns namespaceProps.nsLookup_nsLift_append namespaceProps.nsDom_nsAppend_alist namespaceProps.eALL_T namespaceProps.nsAll_nsLift namespaceProps.nsAll2_nsLift namespaceProps.nsMap_alist_to_ns namespaceProps.nsMap_I namespaceProps.nsDomMod_alist_to_ns misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def evaluate_dec.no_ptr_eq_dec_def evaluate_dec.check_cons_dec_list_sing evaluate_dec.con_check_eqv_refl evaluate.list_result_def mlint.fromString_int_to_string mlint.fromString_toString mlint.fromNatString_toString mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def mlvector.toList_11 mlvector.toList_fromList evaluateProps.no_ptr_eq_def evaluateProps.dest_IO_event_def evaluateProps.io_events_mono_refl evaluateProps.list_result_eq_Rval evaluateProps.list_result_eq_Rerr evaluateProps.result_rel_list_result evaluateProps.evaluate_nil evaluateProps.evaluate_decs_nil evaluateProps.do_eval_NONE semanticPrimitivesProps.with_same_v semanticPrimitivesProps.unchanged_env semanticPrimitivesProps.Boolv_11 semanticPrimitivesProps.extend_dec_env_assoc semanticPrimitivesProps.shift_lookup_def semanticPrimitivesProps.do_shift_def semanticPrimitivesProps.do_word_op_def semanticPrimitivesProps.do_word_to_int_def semanticPrimitivesProps.do_word_from_int_def semanticPrimitivesProps.lit_same_type_refl semanticPrimitivesProps.map_error_result_def semanticPrimitivesProps.map_error_result_Rtype_error semanticPrimitivesProps.map_error_result_I semanticPrimitivesProps.map_result_def semanticPrimitivesProps.map_result_Rval semanticPrimitivesProps.map_result_Rerr semanticPrimitivesProps.exc_rel_def semanticPrimitivesProps.exc_rel_raise1 semanticPrimitivesProps.exc_rel_raise2 semanticPrimitivesProps.exc_rel_type_error1 semanticPrimitivesProps.exc_rel_type_error2 semanticPrimitivesProps.exc_rel_refl semanticPrimitivesProps.result_rel_def semanticPrimitivesProps.result_rel_Rval semanticPrimitivesProps.result_rel_Rerr1 semanticPrimitivesProps.result_rel_Rerr2 semanticPrimitivesProps.result_rel_refl semanticPrimitivesProps.every_error_result_def semanticPrimitivesProps.every_result_def semanticPrimitivesProps.map_sv_def semanticPrimitivesProps.dest_Refv_def semanticPrimitivesProps.is_Refv_def semanticPrimitivesProps.sv_every_def semanticPrimitivesProps.sv_rel_def semanticPrimitivesProps.sv_rel_refl semanticPrimitivesProps.store_v_vs_def semanticPrimitivesProps.map_match_def semanticPrimitivesProps.ctors_of_tdef_def semanticPrimitivesProps.ctors_of_dec_def semanticPrimitivesProps.FV_def semanticPrimitivesProps.FV_dec_def semanticPrimitivesProps.nat_to_v_11 semanticPrimitives.one_con_check_def semanticPrimitives.dest_Litv_def semanticPrimitives.the_Litv_IntLit_def semanticPrimitives.the_Litv_Word8_def semanticPrimitives.the_Litv_Word64_def semanticPrimitives.the_Litv_Float64_def semanticPrimitives.the_Litv_Char_def semanticPrimitives.the_Boolv_def semanticPrimitives.num_cmp_def semanticPrimitives.int_cmp_def semanticPrimitives.str_cmp_def ast.every_exp_def ml_translator.build_state_simp ml_translator.num_of_int_num ml_translator.do_arith_shift_count8 ml_translator.do_arith_shift_count64 ml_translator.do_app_shift_counts ml_translator.force_unit_type_def
set_option hol4.v2 true
set_option hol4.v3 true
attribute [-simp] List.mem_map List.map_inj_left List.map_map

namespace dafny_vcg_example
set_option autoImplicit false
open HOL
open dafny_ast (bin_op lhs_exp member_decl program rhs_exp statement type un_op)
open dafny_compilerProof (state_ok vc_ok)
open dafny_eval_rel (eval_stmt)
open dafny_evaluate (evaluate_exp)
open dafny_semanticPrimitives (eval_forall exp_result get_member stmt_result stop value)
open dafny_to_cakemlProof (base_at_most cml_state_preserved env_rel is_extension ret_stamp state_rel store_preserve)
open evaluate (evaluate)
open ml_translator (AppReturns INT)
open mlstring (implode mlstring)
open semanticPrimitives (Conv Recclosure Rerr Rraise error_result result stamp store_v v)

/- HOL4: helper -/
theorem int_succ_le (x : Int) : (x + 1 ≤ x) = False := by simp; omega

/- HOL4: helper -/
theorem int_lt_succ (x : Int) : (x < x + 1) = True := by simp; omega

/- HOL4: forall [(«v0»,IntT)]
    (imp True
       (Let [(«v1»,BinOp Add (Var «v0») (int_lit 1))]
          (BinOp And (int_lt (Old (Var «v0»)) (Var «v1»)) (dfy_eq (Var «v1») (Var «v1»))))) -/
theorem plus_one_correct :
    dafny_wp_calc.forall [(implode (lit "v0"), type.IntT)]
      (dafny_ast.exp.BinOp bin_op.Imp (dafny_ast.exp.Lit (dafny_ast.lit.BoolL True))
        (dafny_ast.exp.Let
          [(implode (lit "v1"),
              dafny_ast.exp.BinOp bin_op.Add (dafny_ast.exp.Var (implode (lit "v0")))
                (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 1))))]
          (dafny_ast.exp.BinOp bin_op.And
            (dafny_ast.exp.BinOp bin_op.Lt (dafny_ast.exp.Old (dafny_ast.exp.Var (implode (lit "v0"))))
              (dafny_ast.exp.Var (implode (lit "v1"))))
            (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v1")))
              (dafny_ast.exp.Var (implode (lit "v1"))))))) := by
  hol4 ⟨⟩ (simp_ [forall_def, strict_locals_ok_def, state_inv_def, eval_true_def, eval_exp_def, all_values_def]
  \\ rpt strip_tac
  \\ hol_have (ALOOKUP (dafny_semanticPrimitives.state.locals_old st) (implode (lit "v0")) = some (some val)) by_ (gvs [])
  \\ simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, int_succ_le, int_lt_succ]
  \\ simp_ [dafny_semanticPrimitives.state_component_equality])

/- HOL4: (∀v. v ∈ dom ⇒ SND (eval v) = Rval (BoolV T)) ⇒ eval_forall dom eval = Rval (BoolV T) -/
theorem eval_forall_True {β α : Type} [Nonempty β] [Nonempty α] (dom : α → Prop) (eval : α → β × exp_result value) :
    (∀ (v : α), IN v dom → Prod.snd (eval v) = exp_result.Rval (value.BoolV True)) →
      eval_forall dom eval = exp_result.Rval (value.BoolV True) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [eval_forall_def, AllCaseEqs]
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: helper -/
theorem holds_And (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (a b : dafny_ast.exp) :
    evaluate_exp st env a = (st, exp_result.Rval (value.BoolV True)) →
      evaluate_exp st env b = (st, exp_result.Rval (value.BoolV True)) →
        evaluate_exp st env (dafny_ast.exp.BinOp bin_op.And a b) = (st, exp_result.Rval (value.BoolV True)) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [evaluate_exp_def, do_sc_def, do_bop_def])

/- HOL4: helper -/
theorem holds_Imp (p : Prop) (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (a b : dafny_ast.exp) :
    evaluate_exp st env a = (st, exp_result.Rval (value.BoolV p)) →
      (p → evaluate_exp st env b = (st, exp_result.Rval (value.BoolV True))) →
        evaluate_exp st env (dafny_ast.exp.BinOp bin_op.Imp a b) = (st, exp_result.Rval (value.BoolV True)) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ Cases_on p
  \\ gvs [evaluate_exp_def, do_sc_def, do_bop_def])

/- HOL4: helper -/
theorem holds_Forall_int (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (vn : mlstring) (e : dafny_ast.exp) :
    (∀ i, evaluate_exp (dafny_semanticPrimitives.push_local st vn (value.IntV i)) env e =
        (dafny_semanticPrimitives.push_local st vn (value.IntV i), exp_result.Rval (value.BoolV True))) →
      evaluate_exp st env (dafny_ast.exp.Forall (vn, type.IntT) e) = (st, exp_result.Rval (value.BoolV True)) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ [evaluate_exp_def]
  \\ irule eval_forall_True
  \\ rpt strip_tac
  \\ gvs [all_values_def])

/- HOL4: helper -/
theorem holds_ForallHeap (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (e : dafny_ast.exp) :
    (∀ hs, evaluate_exp { st with heap := hs } env e = ({ st with heap := hs }, exp_result.Rval (value.BoolV True))) →
      evaluate_exp st env (dafny_ast.exp.ForallHeap [] e) = (st, exp_result.Rval (value.BoolV True)) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ [evaluate_exp_def, get_locs_def, OPT_MMAP]
  \\ irule eval_forall_True
  \\ gvs [])

/- HOL4: helper -/
theorem holds_SetPrev (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (e : dafny_ast.exp) :
    evaluate_exp { st with locals_prev := st.locals, heap_prev := st.heap } env e =
        ({ st with locals_prev := st.locals, heap_prev := st.heap }, exp_result.Rval (value.BoolV True)) →
      evaluate_exp st env (dafny_ast.exp.SetPrev e) = (st, exp_result.Rval (value.BoolV True)) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [evaluate_exp_def, set_prev_def, unset_prev_def])

/- HOL4: forall [(«v0»,IntT)]
    (imp True
       (BinOp And
          (dfy_eq (dfy_eq (int_le (Var «v0») (int_lit 100)) True) (dfy_eq (int_le (Var «v0») (int_lit 100)) True))
          (BinOp And
             (imp (int_le (Var «v0») (int_lit 100))
                (BinOp And (Let [(«v0»,BinOp Add (Var «v0») (int_lit 11))] True)
                   (BinOp And (dfy_eq (BinOp Add (Var «v0») (int_lit 11)) (BinOp Add (Var «v0») (int_lit 11)))
                      (BinOp And
                         (BinOp And
                            (int_le (int_lit 0)
                               (Let [(«v0»,BinOp Add (Var «v0») (int_lit 11))] (BinOp Sub (int_lit 111) (Var «v0»))))
                            (BinOp And (int_le (int_lit 0) (Old (BinOp Sub (int_lit 111) (Var «v0»))))
                               (If
                                  (dfy_eq
                                     (Let [(«v0»,BinOp Add (Var «v0») (int_lit 11))]
                                        (BinOp Sub (int_lit 111) (Var «v0»))) (Old (BinOp Sub (int_lit 111) (Var «v0»))))
                                  False
                                  (int_lt
                                     (Let [(«v0»,BinOp Add (Var «v0») (int_lit 11))]
                                        (BinOp Sub (int_lit 111) (Var «v0»))) (Old (BinOp Sub (int_lit 111) (Var «v0»)))))))
                         (SetPrev
                            (ForallHeap []
                               (Forall («v2»,IntT)
                                  (imp
                                     (Let [(«v0»,Prev (BinOp Add (Var «v0») (int_lit 11))); («v1»,Var «v2»)]
                                        (dfy_eq (Var «v1»)
                                           (If (int_le (Var «v0») (int_lit 100)) (int_lit 91)
                                              (BinOp Sub (Var «v0») (int_lit 10)))))
                                     (BinOp And (Let [(«v0»,Var «v2»)] True)
                                        (BinOp And (dfy_eq (Var «v2») (Var «v2»))
                                           (BinOp And
                                              (BinOp And
                                                 (int_le (int_lit 0)
                                                    (Let [(«v0»,Var «v2»)] (BinOp Sub (int_lit 111) (Var «v0»))))
                                                 (BinOp And
                                                    (int_le (int_lit 0) (Old (BinOp Sub (int_lit 111) (Var «v0»))))
                                                    (If
                                                       (dfy_eq
                                                          (Let [(«v0»,Var «v2»)] (BinOp Sub (int_lit 111) (Var «v0»)))
                                                          (Old (BinOp Sub (int_lit 111) (Var «v0»)))) False
                                                       (int_lt
                                                          (Let [(«v0»,Var «v2»)] (BinOp Sub (int_lit 111) (Var «v0»)))
                                                          (Old (BinOp Sub (int_lit 111) (Var «v0»)))))))
                                              (SetPrev
                                                 (ForallHeap []
                                                    (Forall («v1»,IntT)
                                                       (imp
                                                          (Let [(«v0»,Prev (Var «v2»)); («v1»,Var «v1»)]
                                                             (dfy_eq (Var «v1»)
                                                                (If (int_le (Var «v0») (int_lit 100)) (int_lit 91)
                                                                   (BinOp Sub (Var «v0») (int_lit 10)))))
                                                          (BinOp And
                                                             (dfy_eq (Var «v1»)
                                                                (If (int_le (Old (Var «v0»)) (int_lit 100)) (int_lit 91)
                                                                   (BinOp Sub (Old (Var «v0»)) (int_lit 10))))
                                                             (dfy_eq (Var «v1») (Var «v1»))))))))))))))))))
             (imp (not (int_le (Var «v0») (int_lit 100)))
                (Let [(«v1»,BinOp Sub (Var «v0») (int_lit 10))]
                   (BinOp And
                      (dfy_eq (Var «v1»)
                         (If (int_le (Old (Var «v0»)) (int_lit 100)) (int_lit 91)
                            (BinOp Sub (Old (Var «v0»)) (int_lit 10)))) (dfy_eq (Var «v1») (Var «v1»)))))))) -/
theorem mccarthy_prog_correct :
    dafny_wp_calc.forall [(implode (lit "v0"), type.IntT)]
      (dafny_ast.exp.BinOp bin_op.Imp (dafny_ast.exp.Lit (dafny_ast.lit.BoolL True))
        (dafny_ast.exp.BinOp bin_op.And
          (dafny_ast.exp.BinOp bin_op.Eq
            (dafny_ast.exp.BinOp bin_op.Eq
              (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
                (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
              (dafny_ast.exp.Lit (dafny_ast.lit.BoolL True)))
            (dafny_ast.exp.BinOp bin_op.Eq
              (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
                (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
              (dafny_ast.exp.Lit (dafny_ast.lit.BoolL True))))
          (dafny_ast.exp.BinOp bin_op.And
            (dafny_ast.exp.BinOp bin_op.Imp
              (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
                (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
              (dafny_ast.exp.BinOp bin_op.And
                (dafny_ast.exp.Let
                  [(implode (lit "v0"),
                      dafny_ast.exp.BinOp bin_op.Add (dafny_ast.exp.Var (implode (lit "v0")))
                        (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 11))))]
                  (dafny_ast.exp.Lit (dafny_ast.lit.BoolL True)))
                (dafny_ast.exp.BinOp bin_op.And
                  (dafny_ast.exp.BinOp bin_op.Eq
                    (dafny_ast.exp.BinOp bin_op.Add (dafny_ast.exp.Var (implode (lit "v0")))
                      (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 11))))
                    (dafny_ast.exp.BinOp bin_op.Add (dafny_ast.exp.Var (implode (lit "v0")))
                      (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 11)))))
                  (dafny_ast.exp.BinOp bin_op.And
                    (dafny_ast.exp.BinOp bin_op.And
                      (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
                        (dafny_ast.exp.Let
                          [(implode (lit "v0"),
                              dafny_ast.exp.BinOp bin_op.Add (dafny_ast.exp.Var (implode (lit "v0")))
                                (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 11))))]
                          (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                            (dafny_ast.exp.Var (implode (lit "v0"))))))
                      (dafny_ast.exp.BinOp bin_op.And
                        (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
                          (dafny_ast.exp.Old
                            (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                              (dafny_ast.exp.Var (implode (lit "v0"))))))
                        (dafny_ast.exp.Exp_If
                          (dafny_ast.exp.BinOp bin_op.Eq
                            (dafny_ast.exp.Let
                              [(implode (lit "v0"),
                                  dafny_ast.exp.BinOp bin_op.Add (dafny_ast.exp.Var (implode (lit "v0")))
                                    (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 11))))]
                              (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                                (dafny_ast.exp.Var (implode (lit "v0")))))
                            (dafny_ast.exp.Old
                              (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                                (dafny_ast.exp.Var (implode (lit "v0"))))))
                          (dafny_ast.exp.Lit (dafny_ast.lit.BoolL False))
                          (dafny_ast.exp.BinOp bin_op.Lt
                            (dafny_ast.exp.Let
                              [(implode (lit "v0"),
                                  dafny_ast.exp.BinOp bin_op.Add (dafny_ast.exp.Var (implode (lit "v0")))
                                    (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 11))))]
                              (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                                (dafny_ast.exp.Var (implode (lit "v0")))))
                            (dafny_ast.exp.Old
                              (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                                (dafny_ast.exp.Var (implode (lit "v0")))))))))
                    (dafny_ast.exp.SetPrev
                      (dafny_ast.exp.ForallHeap []
                        (dafny_ast.exp.Forall (implode (lit "v2"), type.IntT)
                          (dafny_ast.exp.BinOp bin_op.Imp
                            (dafny_ast.exp.Let
                              [(implode (lit "v0"),
                                  dafny_ast.exp.Prev
                                    (dafny_ast.exp.BinOp bin_op.Add (dafny_ast.exp.Var (implode (lit "v0")))
                                      (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 11))))),
                                (implode (lit "v1"), dafny_ast.exp.Var (implode (lit "v2")))]
                              (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v1")))
                                (dafny_ast.exp.Exp_If
                                  (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
                                    (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
                                  (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 91)))
                                  (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Var (implode (lit "v0")))
                                    (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 10)))))))
                            (dafny_ast.exp.BinOp bin_op.And
                              (dafny_ast.exp.Let [(implode (lit "v0"), dafny_ast.exp.Var (implode (lit "v2")))]
                                (dafny_ast.exp.Lit (dafny_ast.lit.BoolL True)))
                              (dafny_ast.exp.BinOp bin_op.And
                                (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v2")))
                                  (dafny_ast.exp.Var (implode (lit "v2"))))
                                (dafny_ast.exp.BinOp bin_op.And
                                  (dafny_ast.exp.BinOp bin_op.And
                                    (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
                                      (dafny_ast.exp.Let [(implode (lit "v0"), dafny_ast.exp.Var (implode (lit "v2")))]
                                        (dafny_ast.exp.BinOp bin_op.Sub
                                          (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                                          (dafny_ast.exp.Var (implode (lit "v0"))))))
                                    (dafny_ast.exp.BinOp bin_op.And
                                      (dafny_ast.exp.BinOp bin_op.Le
                                        (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
                                        (dafny_ast.exp.Old
                                          (dafny_ast.exp.BinOp bin_op.Sub
                                            (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                                            (dafny_ast.exp.Var (implode (lit "v0"))))))
                                      (dafny_ast.exp.Exp_If
                                        (dafny_ast.exp.BinOp bin_op.Eq
                                          (dafny_ast.exp.Let
                                            [(implode (lit "v0"), dafny_ast.exp.Var (implode (lit "v2")))]
                                            (dafny_ast.exp.BinOp bin_op.Sub
                                              (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                                              (dafny_ast.exp.Var (implode (lit "v0")))))
                                          (dafny_ast.exp.Old
                                            (dafny_ast.exp.BinOp bin_op.Sub
                                              (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                                              (dafny_ast.exp.Var (implode (lit "v0"))))))
                                        (dafny_ast.exp.Lit (dafny_ast.lit.BoolL False))
                                        (dafny_ast.exp.BinOp bin_op.Lt
                                          (dafny_ast.exp.Let
                                            [(implode (lit "v0"), dafny_ast.exp.Var (implode (lit "v2")))]
                                            (dafny_ast.exp.BinOp bin_op.Sub
                                              (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                                              (dafny_ast.exp.Var (implode (lit "v0")))))
                                          (dafny_ast.exp.Old
                                            (dafny_ast.exp.BinOp bin_op.Sub
                                              (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                                              (dafny_ast.exp.Var (implode (lit "v0")))))))))
                                  (dafny_ast.exp.SetPrev
                                    (dafny_ast.exp.ForallHeap []
                                      (dafny_ast.exp.Forall (implode (lit "v1"), type.IntT)
                                        (dafny_ast.exp.BinOp bin_op.Imp
                                          (dafny_ast.exp.Let
                                            [(implode (lit "v0"),
                                                dafny_ast.exp.Prev (dafny_ast.exp.Var (implode (lit "v2")))),
                                              (implode (lit "v1"), dafny_ast.exp.Var (implode (lit "v1")))]
                                            (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v1")))
                                              (dafny_ast.exp.Exp_If
                                                (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
                                                  (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
                                                (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 91)))
                                                (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Var (implode (lit "v0")))
                                                  (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 10)))))))
                                          (dafny_ast.exp.BinOp bin_op.And
                                            (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v1")))
                                              (dafny_ast.exp.Exp_If
                                                (dafny_ast.exp.BinOp bin_op.Le
                                                  (dafny_ast.exp.Old (dafny_ast.exp.Var (implode (lit "v0"))))
                                                  (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
                                                (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 91)))
                                                (dafny_ast.exp.BinOp bin_op.Sub
                                                  (dafny_ast.exp.Old (dafny_ast.exp.Var (implode (lit "v0"))))
                                                  (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 10))))))
                                            (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v1")))
                                              (dafny_ast.exp.Var (implode (lit "v1"))))))))))))))))))))
            (dafny_ast.exp.BinOp bin_op.Imp
              (dafny_ast.exp.UnOp un_op.Not
                (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
                  (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100)))))
              (dafny_ast.exp.Let
                [(implode (lit "v1"),
                    dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Var (implode (lit "v0")))
                      (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 10))))]
                (dafny_ast.exp.BinOp bin_op.And
                  (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v1")))
                    (dafny_ast.exp.Exp_If
                      (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Old (dafny_ast.exp.Var (implode (lit "v0"))))
                        (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
                      (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 91)))
                      (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Old (dafny_ast.exp.Var (implode (lit "v0"))))
                        (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 10))))))
                  (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v1")))
                    (dafny_ast.exp.Var (implode (lit "v1")))))))))) := by
  hol4 ⟨⟩ (simp_ [forall_def, strict_locals_ok_def, state_inv_def, eval_true_def, eval_exp_def, all_values_def]
  \\ rpt strip_tac
  \\ hol_have (ALOOKUP (dafny_semanticPrimitives.state.locals_old st) (implode (lit "v0")) = some (some val)) by_ (gvs [])
  \\ gvs []
  \\ (rename1 (value.IntV i))
  \\ qexistsl_tac [0, 0]
  \\ with_thm holds_Imp (qspecl_then [True] irule)
  >- (simp_ [evaluate_exp_def])
  \\ strip_tac
  \\ irule holds_And
  >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, do_cond_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, use_prev_def, unuse_prev_def, push_local_def])
  \\ irule holds_And
  >- (with_thm holds_Imp (qspecl_then [i ≤ 100] irule)
      >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, do_cond_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, use_prev_def, unuse_prev_def, push_local_def])
      \\ strip_tac
      \\ irule holds_And
      >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, do_cond_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, use_prev_def, unuse_prev_def, push_local_def])
      \\ irule holds_And
      >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, do_cond_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, use_prev_def, unuse_prev_def, push_local_def])
      \\ irule holds_And
      >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, do_cond_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, use_prev_def, unuse_prev_def, push_local_def])
      \\ irule holds_SetPrev
      \\ irule holds_ForallHeap
      \\ strip_tac
      \\ irule holds_Forall_int
      \\ qx_gen_tac j
      \\ simp_ [push_local_def]
      \\ with_thm holds_Imp (qspecl_then [j = if i + 11 ≤ 100 then 91 else i + 1] irule)
      >- (Cases_on (i + 11 ≤ 100)
          \\ simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, do_cond_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, use_prev_def, unuse_prev_def, push_local_def])
      \\ strip_tac
      \\ hol_have (j ≤ 101 ∧ i < j) by_
           (Cases_on (i + 11 ≤ 100)
            \\ gvs [])
      \\ irule holds_And
      >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, do_cond_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, use_prev_def, unuse_prev_def, push_local_def])
      \\ irule holds_And
      >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, do_cond_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, use_prev_def, unuse_prev_def, push_local_def])
      \\ irule holds_And
      >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, do_cond_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, use_prev_def, unuse_prev_def, push_local_def])
      \\ irule holds_SetPrev
      \\ irule holds_ForallHeap
      \\ strip_tac
      \\ irule holds_Forall_int
      \\ qx_gen_tac k
      \\ simp_ [push_local_def]
      \\ with_thm holds_Imp (qspecl_then [k = 91] irule)
      >- (Cases_on (j ≤ 100)
          \\ simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, do_cond_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, use_prev_def, unuse_prev_def, push_local_def])
      \\ strip_tac
      \\ simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, do_cond_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, use_prev_def, unuse_prev_def, push_local_def])
  \\ with_thm holds_Imp (qspecl_then [100 < i] irule)
  >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, do_cond_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, use_prev_def, unuse_prev_def, push_local_def])
  \\ strip_tac
  \\ simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, do_cond_def, push_locals_def, use_old_def, unuse_old_def, pop_locals_def, safe_drop_def, use_prev_def, unuse_prev_def, push_local_def])

/- HOL4: helper -/
theorem top_sort_any_sing {α : Type} [Nonempty α] (x : α) (l : List α) : topological_sort.top_sort_any [(x, l)] = [[x]] := by
  hol4 ⟨⟩ (simp_ [topological_sort.top_sort_any, topological_sort.top_sort, topological_sort.top_sort_aux, topological_sort.partition, NULL, MAPi, sptree.fromAList]
  \\ simp_ [sptree.insert, sptree.lookup])

/- HOL4: vc_ok
    (Program
       [Method «M» [(«v0»,IntT)] []
          [dfy_eq (Var «v1») (If (int_le (Var «v0») (int_lit 100)) (int_lit 91) (BinOp Sub (Var «v0») (int_lit 10)))] []
          [BinOp Sub (int_lit 111) (Var «v0»)] [(«v1»,IntT)] []
          (Then
             (If (int_le (Var «v0») (int_lit 100))
                (Dec («v2»,IntT)
                   (Then (MetCall [VarLhs «v2»] «M» [BinOp Add (Var «v0») (int_lit 11)])
                      (MetCall [VarLhs «v1»] «M» [Var «v2»])))
                (Assign [(VarLhs «v1»,ExpRhs (BinOp Sub (Var «v0») (int_lit 10)))])) Return)]) -/
theorem vc_ok_mccarthy_prog :
    vc_ok
      (program.Program
        [member_decl.Method (implode (lit "M")) [(implode (lit "v0"), type.IntT)] []
            [dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v1")))
                (dafny_ast.exp.Exp_If
                  (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
                    (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
                  (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 91)))
                  (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Var (implode (lit "v0")))
                    (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 10)))))]
            []
            [dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                (dafny_ast.exp.Var (implode (lit "v0")))]
            [(implode (lit "v1"), type.IntT)] []
            (statement.Then
              (statement.If
                (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
                  (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
                (statement.Dec (implode (lit "v2"), type.IntT)
                  (statement.Then
                    (statement.MetCall [lhs_exp.VarLhs (implode (lit "v2"))] (implode (lit "M"))
                      [dafny_ast.exp.BinOp bin_op.Add (dafny_ast.exp.Var (implode (lit "v0")))
                          (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 11)))])
                    (statement.MetCall [lhs_exp.VarLhs (implode (lit "v1"))] (implode (lit "M"))
                      [dafny_ast.exp.Var (implode (lit "v2"))])))
                (statement.Assign
                  [(lhs_exp.VarLhs (implode (lit "v1")),
                      rhs_exp.ExpRhs
                        (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Var (implode (lit "v0")))
                          (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 10)))))]))
              statement.Return)]) := by
  hol4 ⟨⟩ (simp_ [vc_ok_def, dafny_vcg.vcg, dafny_vcg.rank_methods, dafny_vcg.top_sorted_deps, dafny_vcg.dependencies, result_monad.result_mmap, result_monad.bind, dafny_vcg.met_calls, dafny_vcg.get_method, get_member_aux_def, top_sort_any_sing, dafny_vcg.to_mets, dafny_vcg.to_mets_aux, dafny_vcg.to_met]
  \\ simp_ [dafny_vcg.mets_vcg, dafny_vcg.met_vcg, dafny_vcg.stmt_vcg, result_monad.result_mmap, result_monad.bind, dafny_vcg.dest_ArrayAlloc, dafny_vcg.dest_VarLhs, dafny_vcg.dest_ExpRhs, dafny_vcg.find_met, dafny_vcg.dest_met, dafny_vcg.freevars_aux_list, dafny_vcg.freevars_list, dafny_vcg.list_disjoint, dafny_vcg.list_subset, dafny_vcg.get_VarLhss, dafny_vcg.assert, dafny_vcg.is_AssignArray, dafny_vcg.wrap_Old_list, dafny_wp_calc.dest_Vars, dafny_wp_calc.get_types, dafny_wp_calc.get_type, dafny_wp_calc.get_vars_exp, dafny_eval_rel.conj, dafny_eval_rel.CanEval, dafny_eval_rel.IsBool, misc.list_inter, dafny_vcg.gen_ds_vars, dafny_wp_calc.no_Prev, dafny_wp_calc.no_Old, dafny_wp_calc.replace_OldHeap, dafny_wp_calc.decreases_check, dafny_wp_calc.wrap_old, dafny_wp_calc.Foralls, dafny_wp_calc.decrease_lt, dafny_wp_calc.lex_lt, dafny_wp_calc.no_ticks]
  \\ mp_tac mccarthy_prog_correct
  \\ simp_ [])

/- HOL4: helper -/
theorem mccarthy_state_ok (s : dafny_semanticPrimitives.state) (n : Int) (outs : List (mlstring × type)) :
    ALOOKUP s.locals (implode (lit "v0")) = some (some (value.IntV n)) ∧ state_ok s [] outs →
      state_ok s [(implode (lit "v0"), type.IntT)] outs := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [state_ok_def, strict_locals_ok_def, all_values_def])

/- HOL4: helper -/
theorem v_is_prefix :
    isPREFIX (lit "v") (lit "v0") ∧ isPREFIX (lit "v") (lit "v1") ∧ isPREFIX (lit "v") (lit "v2") := by
  refine ⟨?_, ?_, ?_⟩ <;> exact ⟨rfl, trivial⟩

/- HOL4: helper -/
theorem mccarthy_stmt_ok (ls : List (mlstring × Option value)) :
    ¬MEM (implode (lit "v2")) (MAP Prod.fst ls) → dafny_compilerProof.stmt_ok ls mccarthy_body := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ [stmt_ok_def, mccarthy_body_def, dafny_freshenProof.is_fresh_stmt, dafny_freshenProof.no_shadow]
  \\ gvs [dafny_freshenProof.is_fresh_exp, dafny_freshenProof.is_fresh, isprefix_thm, v_is_prefix])

/- HOL4: helper -/
theorem mccarthy_ensures (s : dafny_semanticPrimitives.state) (n : Int) :
    ALOOKUP s.locals_old (implode (lit "v0")) = some (some (value.IntV n)) →
      dafny_wp_calc.conditions_hold s mccarthy_env
          (MAP (dafny_wp_calc.wrap_Old (LIST_TO_SET (MAP Prod.fst [(implode (lit "v0"), type.IntT)])))
            [dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v1")))
                (dafny_ast.exp.Exp_If
                  (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
                    (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
                  (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 91)))
                  (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Var (implode (lit "v0")))
                    (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 10)))))]) →
        ALOOKUP s.locals (implode (lit "v1")) =
          some (some (value.IntV (if n ≤ int_of_num 100 then int_of_num 91 else n - int_of_num 10))) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ Cases_on (n ≤ 100)
  \\ gvs [conditions_hold_def, eval_true_def, wrap_Old_def, eval_exp_def, evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_cond_def, use_old_def, unuse_old_def, AllCaseEqs]
  \\ gvs [])

/- HOL4: ALOOKUP s.locals «v0» = SOME (SOME (IntV n)) ∧ compile_stmt mccarthy_body = INR mccarthy_body_cml ∧
  state_rel m l s t env_cml ∧ base_at_most base t.refs l ∧ env_rel mccarthy_env env_cml ∧ state_ok s [] [(«v1»,IntT)] ∧
  ¬MEM «v2» (MAP FST s.locals) ⇒
  ∃s' ck t' m' ck'.
    eval_stmt s mccarthy_env mccarthy_body s' (Rstop Sret) ∧
    ALOOKUP s'.locals «v1» = SOME (SOME (IntV (if n ≤ 100 then 91 else n − 10))) ∧
    evaluate (t with clock := ck) env_cml [mccarthy_body_cml] = (t',Rerr (Rraise (Conv (SOME ret_stamp) []))) ∧
    state_rel m' l (s' with clock := ck') t' env_cml ∧ store_preserve (FRANGE m) base t.refs t'.refs ∧ m ⊑ m' ∧
    is_extension t.refs m m' ∧ cml_state_preserved t t' -/
theorem vc_ok_mccarthy_imp {ffi : Type} [Nonempty ffi] (s : dafny_semanticPrimitives.state) (n : Int) (mccarthy_body_cml : ast.exp) (m : fmap Nat Nat) (l : fmap mlstring Nat) (t : semanticPrimitives.state ffi) (env_cml : semanticPrimitives.sem_env v) (base : Nat) :
    ALOOKUP (dafny_semanticPrimitives.state.locals s) (implode (lit "v0")) = some (some (value.IntV n)) ∧
        compile_stmt mccarthy_body = Sum.inr mccarthy_body_cml ∧
          state_rel m l s t env_cml ∧
            base_at_most base (semanticPrimitives.state.refs t) l ∧
              env_rel mccarthy_env env_cml ∧
                state_ok s [] [(implode (lit "v1"), type.IntT)] ∧
                  ¬MEM (implode (lit "v2")) (MAP Prod.fst (dafny_semanticPrimitives.state.locals s)) →
      ∃ s' ck t' m' ck',
        eval_stmt s mccarthy_env mccarthy_body s' (stmt_result.Rstop stop.Sret) ∧
          ALOOKUP (dafny_semanticPrimitives.state.locals s') (implode (lit "v1")) =
              some (some (value.IntV (if n ≤ int_of_num 100 then int_of_num 91 else n - int_of_num 10))) ∧
            evaluate { t with clock := ck } env_cml [mccarthy_body_cml] = (t', Rerr (Rraise (Conv (some ret_stamp) []))) ∧
              state_rel m' l { s' with clock := ck' } t' env_cml ∧
                store_preserve (FRANGE m) base (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
                  SUBMAP m m' ∧ is_extension (semanticPrimitives.state.refs t) m m' ∧ cml_state_preserved t t' := by
  rintro ⟨hn, hc, hs, hb, he, hok, hv⟩
  have hg : get_member (implode (lit "M")) mccarthy_env.prog = some mccarthy := by
    hol4 ⟨⟩ (simp_ [mccarthy_env_def, mccarthy_def, get_member_def, get_member_aux_def])
  obtain ⟨s', ck, ck₁, t', m', h1, -, h3, -, h5, h6, h7, h8, h9, h10⟩ :=
    dafny_compilerProof.vc_ok_imp mccarthy_env _ _ _ _ _ _ _ _ _ _ s 0 mccarthy_body_cml m l t env_cml [] [] base
      ⟨vc_ok_mccarthy_prog, hg, by simp [dafny_wp_calc.conditions_hold, EVERY], hc, hs, by hol4 ⟨⟩ (simp_ []), ⟨rfl, trivial⟩,
        mccarthy_state_ok s n _ ⟨hn, hok⟩, by simp [mccarthy_env, dafny_compilerProof.no_overload, ALL_DISTINCT, MAP], mccarthy_stmt_ok _ hv, hb, he⟩
  have ho : s'.locals_old = s.locals := by rw [(dafny_eval_rel.eval_stmt_const _ _ _ _ _ h1).1, hok.1]
  exact ⟨s', ck, t', m', ck₁, h1, mccarthy_ensures s' n (by rw [ho, hn]) h3, h5, h7, h6, h8, h9, h10⟩

/- HOL4: get_member name mccarthy_env.prog = SOME member ⇒ name = «M» ∧ member = mccarthy -/
theorem get_member_mccarthy_imp (name : mlstring) (member : member_decl) :
    get_member name (dafny_semanticPrimitives.sem_env.prog mccarthy_env) = some member →
      name = implode (lit "M") ∧ member = mccarthy := by
  hol4 ⟨⟩ (simp_ [mccarthy_env_def, mccarthy_def, get_member_def, get_member_aux_def]
  \\ CASE_TAC
  \\ simp_ [])

/- HOL4: helper -/
def mccarthy_fun (body : ast.exp) : mlstring × mlstring × ast.exp :=
  (implode (lit "dfy_M"), implode (lit "v0"),
    ast.exp.Let (some (implode (lit "v0"))) (ast.exp.App ast.op.Opref [ast.exp.Ident («namespace».id.Short (implode (lit "v0")))])
      (ast.exp.Let (some (implode (lit "v1"))) (ast.exp.App ast.op.Opref [ast.exp.Lit (ast.lit.IntLit (int_of_num 0))])
        (ast.exp.Handle body [(ast.pat.Pcon (some («namespace».mk_id [] (implode (lit "Return")))) [],
          ast.exp.App ast.op.Opderef [ast.exp.Ident («namespace».id.Short (implode (lit "v1")))])])))

def mccarthy_call_env (clos_env : semanticPrimitives.sem_env v) (body : ast.exp) (x : v) (k : Nat) : semanticPrimitives.sem_env v :=
  { clos_env with v := («namespace».nsBind (implode (lit "v1")) (semanticPrimitives.v.Loc True (k + 1))
      («namespace».nsBind (implode (lit "v0")) (semanticPrimitives.v.Loc True k)
        («namespace».nsBind (implode (lit "v0")) x
          (semanticPrimitives.build_rec_env [mccarthy_fun body] clos_env clos_env.v)))) }

theorem compile_stmt_mccarthy_body : ∃ body, compile_stmt mccarthy_body = Sum.inr body := ⟨_, rfl⟩

/- HOL4: helper -/
theorem compile_member_mccarthy (body : ast.exp) (h : compile_stmt mccarthy_body = Sum.inr body) :
    compile_member mccarthy = Sum.inr (mccarthy_fun body) := by
  show result_monad.bind (compile_stmt mccarthy_body) (fun c => Sum.inr (mccarthy_fun c)) = _
  rw [h]; rfl

/- HOL4: helper -/
theorem from_member_decl_mccarthy (body : ast.exp) (h : compile_stmt mccarthy_body = Sum.inr body) :
    dafny_to_cakeml.from_member_decl mccarthy = Sum.inr (mccarthy_fun body) := compile_member_mccarthy body h

/- HOL4: helper -/
theorem evaluate_eval_oracle (s s' : semanticPrimitives.state Unit) (env : semanticPrimitives.sem_env v) (es : List ast.exp)
    (r : result (List v) v) (h : evaluate s env es = (s', r) ∧ s.eval_state = none) : s'.eval_oracle = s.eval_oracle :=
  have e := ((evaluateProps.eval_no_eval_oracle s.eval_oracle).1 s env es s' r h).2
  (congrArg (fun p => p.1.eval_oracle) (h.1.symm.trans e))

/- HOL4: helper -/
theorem mccarthy_EL_nth {α : Type} [Nonempty α] (l : List α) (i : Nat) (h : i < l.length) : EL i l = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

/- HOL4: helper (the LIST_EQ step) -/
theorem store_preserve_prefix (rs xs ys : List (store_v v)) (h : dafny_to_cakemlProof.store_preserve (FRANGE (FEMPTY : fmap Nat Nat)) (LENGTH rs) (rs ++ xs) ys) :
    rs ++ DROP (LENGTH rs) ys = ys := by
  have hl : rs.length + xs.length ≤ ys.length := by simpa [LENGTH] using h.1
  refine Eq.trans (congrArg (· ++ _) (List.ext_getElem (by simp; omega) fun i h1 h2 => ?_).symm) (List.take_append_drop rs.length ys)
  have := h.2 i rs[i] ⟨h2, by simp [IN, FRANGE, FEMPTY, FDOM], by
    simp [semanticPrimitives.store_lookup, LENGTH, show i < rs.length + xs.length by omega, mccarthy_EL_nth, h2]⟩
  simpa [semanticPrimitives.store_lookup, LENGTH, show i < ys.length by omega, mccarthy_EL_nth] using this

/- HOL4: helper (val_rel_simp for IntV) -/
theorem mccarthy_val_rel_int (m : fmap Nat Nat) (i : Int) (x : v) (h : dafny_to_cakemlProof.val_rel m (value.IntV i) x) :
    x = semanticPrimitives.v.Litv (ast.lit.IntLit i) := by
  cases h; rfl

/- HOL4: helper -/
theorem mccarthy_vars_fresh : dafny_freshenProof.is_fresh (implode (lit "v0")) ∧
    dafny_freshenProof.is_fresh (implode (lit "v1")) ∧ dafny_freshenProof.is_fresh (implode (lit "v2")) ∧
    implode (lit "v2") ≠ implode (lit "v0") ∧ implode (lit "v2") ≠ implode (lit "v1") :=
  ⟨(mlstring.isprefix_strcat _ _).mpr ⟨implode (lit "0"), rfl⟩, (mlstring.isprefix_strcat _ _).mpr ⟨implode (lit "1"), rfl⟩,
    (mlstring.isprefix_strcat _ _).mpr ⟨implode (lit "2"), rfl⟩,
    by simp [lit, CHR, show "v2".toList = ['v', '2'] from rfl, show "v0".toList = ['v', '0'] from rfl],
    by simp [lit, CHR, show "v2".toList = ['v', '2'] from rfl, show "v1".toList = ['v', '1'] from rfl]⟩

/- HOL4: helper -/
theorem mccarthy_env_rel (clos_env : semanticPrimitives.sem_env v) (body : ast.exp) (x : v) (k : Nat)
    (hc : clos_env_ok clos_env) (hb : compile_stmt mccarthy_body = Sum.inr body) :
    env_rel mccarthy_env (mccarthy_call_env clos_env body x k) := by
  hol4 ⟨⟩ (once_rewrite_tac [dafny_to_cakemlProof.env_rel]
  \\ simp_ [mccarthy_call_env]
  \\ rpt strip_tac
  >- (gvs [clos_env_ok_def, has_cons_def])
  >- (simp_ [neq_nslookup_nsbind, build_rec_env, mccarthy_fun]
      \\ gvs [clos_env_ok_def]
      \\ first_x_assum irule_at
      \\ simp_ [])
  \\ imp_res_tac get_member_mccarthy_imp
  \\ gvs []
  >- (simp_ [mccarthy, is_fresh_member, is_fresh_stmt, is_fresh_exp, is_fresh_lhs_exp, is_fresh_rhs_exp, mccarthy_vars_fresh])
  >- (simp_ [mccarthy, no_shadow_method, no_shadow])
  >- (simp_ [mccarthy, no_assert_member, no_assert_stmt])
  \\ hol_have (strcat (implode (lit "dfy_")) (implode (lit "M")) = implode (lit "dfy_M")) by_ (EVAL_TAC)
  \\ qexists_tac (Recclosure clos_env [mccarthy_fun body] (implode (lit "dfy_M")))
  \\ conj_tac
  >- (simp_ [neq_nslookup_nsbind, build_rec_env, mccarthy_fun])
  \\ gvs [clos_env_ok_def]
  \\ (mp_tac_spec callable_rel.rule1 [mccarthy_env.prog, (implode (lit "M")), clos_env', [mccarthy_fun body], clos_env, mccarthy] mp_tac)
  \\ hol_have (dest_program mccarthy_env.prog = [mccarthy]) by_ (rfl)
  \\ hol_have (result_monad.result_mmap dafny_to_cakeml.from_member_decl (dest_program mccarthy_env.prog) = Sum.inr [mccarthy_fun body]) by_
       (mp_tac_spec from_member_decl_mccarthy [body, hb] mp_tac
        \\ gvs [result_monad.result_mmap, result_monad.bind])
  \\ (impl_tac
      >- (simp_ []
          \\ EVAL_TAC))
  \\ simp_ [])

/- HOL4: helper -/
theorem store_lookup_last (xs : List (store_v v)) (x : store_v v) : semanticPrimitives.store_lookup (LENGTH xs) (xs ++ [x]) = some x := by
  unfold semanticPrimitives.store_lookup
  induction xs <;> simp_all [LENGTH, EL, HD, TL]

/- HOL4: helper -/
theorem mccarthy_state_rel (n : Int) (rs : List (store_v v)) (env : semanticPrimitives.sem_env v) (t : semanticPrimitives.state Unit)
    (h : t.refs = rs ++ [store_v.Refv (semanticPrimitives.v.Litv (ast.lit.IntLit n))] ++ [store_v.Refv (semanticPrimitives.v.Litv (ast.lit.IntLit (int_of_num 0)))] ∧
      «namespace».nsLookup env.v («namespace».id.Short (implode (lit "v0"))) = some (semanticPrimitives.v.Loc True (LENGTH rs)) ∧
      «namespace».nsLookup env.v («namespace».id.Short (implode (lit "v1"))) = some (semanticPrimitives.v.Loc True (LENGTH rs + 1))) :
    ∃ l s, ALOOKUP (dafny_semanticPrimitives.state.locals s) (implode (lit "v0")) = some (some (value.IntV n)) ∧
      state_ok s [] [(implode (lit "v1"), type.IntT)] ∧ ¬MEM (implode (lit "v2")) (MAP Prod.fst (dafny_semanticPrimitives.state.locals s)) ∧
      state_rel FEMPTY l s t env ∧ base_at_most (LENGTH rs) t.refs l := by
  hol4 ⟨⟩ (qexists_tac (FUPDATE (FUPDATE FEMPTY ((implode (lit "v0")), LENGTH rs)) ((implode (lit "v1")), LENGTH rs + 1))
  \\ qexists_tac ({ clock := t.clock, locals := [((implode (lit "v0")), some (value.IntV n)), ((implode (lit "v1")), none)], heap := [], locals_old := [((implode (lit "v0")), some (value.IntV n)), ((implode (lit "v1")), none)], heap_old := [], locals_prev := [], heap_prev := [] })
  \\ hol_have (∀ i, IN i (FRANGE (FUPDATE (FUPDATE FEMPTY ((implode (lit "v0")), LENGTH rs)) ((implode (lit "v1")), LENGTH rs + 1))) → i = LENGTH rs ∨ i = LENGTH rs + 1) by_
       (rewrite_tac [FRANGE_FLOOKUP, FLOOKUP_UPDATE]
        \\ rpt strip_tac
        \\ gvs [AllCaseEqs, FLOOKUP_DEF, FDOM, FEMPTY])
  \\ hol_have (semanticPrimitives.store_lookup (LENGTH rs) t.refs = some (store_v.Refv (semanticPrimitives.v.Litv (ast.lit.IntLit n))) ∧ semanticPrimitives.store_lookup (LENGTH rs + 1) t.refs = some (store_v.Refv (semanticPrimitives.v.Litv (ast.lit.IntLit (int_of_num 0))))) by_
       (conj_tac
        >- (gvs [store_lookup, EL_APPEND])
        \\ (mp_tac_spec store_lookup_last [(rs ++ [semanticPrimitives.store_v.Refv (semanticPrimitives.v.Litv (ast.lit.IntLit n))]), (semanticPrimitives.store_v.Refv (semanticPrimitives.v.Litv (ast.lit.IntLit (int_of_num 0))))] mp_tac)
        \\ gvs [])
  \\ conj_tac
  >- (EVAL_TAC)
  \\ conj_tac
  >- (simp_ [state_ok_def, state_inv_def, locals_inv_def, strict_locals_ok_def, value_inv_def, heap_inv_def, locals_ok_def, LLOOKUP_def]
      \\ simp_ [dafny_semanticPrimitives.heap_inv, oEL_def])
  \\ conj_tac
  >- (simp_ [mccarthy_vars_fresh])
  \\ conj_tac
  >- (simp_ [dafny_to_cakemlProof.state_rel, dafny_to_cakemlProof.array_rel, dafny_to_cakemlProof.locals_rel]
      \\ rpt conj_tac
      \\ rpt strip_tac
      \\ TRY (gvs [FRANGE_DEF, FDOM, FEMPTY, oEL_def]
              \\ done)
      >- (Cases_on (x = implode (lit "v1"))
          \\ Cases_on (y = implode (lit "v1"))
          \\ gvs [FDOM_FUPDATE, FAPPLY_FUPDATE_THM]
          \\ gvs [FDOM, FEMPTY])
      >- (res_tac
          \\ gvs [])
      \\ gvs [AllCaseEqs]
      \\ simp_ [FLOOKUP_UPDATE, val_rel.rule2])
  >- (simp_ [dafny_to_cakemlProof.base_at_most]
      \\ rpt strip_tac
      \\ res_tac
      \\ gvs []))

/- HOL4: compile_member mccarthy = INR mccarthy_cml ∧ clos_env_ok clos_env ⇒
  AppReturns (INT n) (Recclosure clos_env [mccarthy_cml] «dfy_M») (INT (if n ≤ 100 then 91 else n − 10)) -/
theorem mccarthy_appreturns (mccarthy_cml : mlstring × mlstring × ast.exp) (clos_env : semanticPrimitives.sem_env v) (n : Int) :
    compile_member mccarthy = Sum.inr mccarthy_cml ∧ clos_env_ok clos_env →
      AppReturns (INT n) (Recclosure clos_env [mccarthy_cml] (implode (lit "dfy_M")))
        (INT (if n ≤ int_of_num 100 then int_of_num 91 else n - int_of_num 10)) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ with_thm compile_stmt_mccarthy_body strip_assume_tac
  \\ imp_res_tac compile_member_mccarthy
  \\ gvs []
  \\ once_rewrite_tac [ml_translator.AppReturns]
  \\ rpt strip_tac
  \\ gvs [ml_translator.INT]
  \\ simp_ [semanticPrimitives.do_opapp, semanticPrimitives.find_recfun, mccarthy_fun]
  \\ qabbrev_tac t = ({ ml_translator.build_state (rs ++ [semanticPrimitives.store_v.Refv (semanticPrimitives.v.Litv (ast.lit.IntLit n))] ++ [semanticPrimitives.store_v.Refv (semanticPrimitives.v.Litv (ast.lit.IntLit (int_of_num 0)))]) po with clock := 42 })
  \\ (mp_tac_spec mccarthy_state_rel [n, rs, (mccarthy_call_env clos_env body (semanticPrimitives.v.Litv (ast.lit.IntLit n)) (LENGTH rs)), t] mp_tac)
  \\ (impl_tac
      >- (unabbrev t
          \\ simp_ [mccarthy_call_env, ml_translator.build_state, neq_nslookup_nsbind, nslookup_nsbind]))
  \\ strip_tac
  \\ (mp_tac_spec vc_ok_mccarthy_imp [s, n, body, FEMPTY, l, t, (mccarthy_call_env clos_env body (semanticPrimitives.v.Litv (ast.lit.IntLit n)) (LENGTH rs)), (LENGTH rs)] mp_tac)
  \\ (mp_tac_spec mccarthy_env_rel [clos_env, body, (semanticPrimitives.v.Litv (ast.lit.IntLit n)), (LENGTH rs)] mp_tac)
  \\ (impl_tac
      >- (simp_ []))
  \\ strip_tac
  \\ (impl_tac
      >- (simp_ []))
  \\ strip_tac
  \\ qpat_x_assum (state_rel FEMPTY l s _ _) kall_tac
  \\ hol_have (semanticPrimitives.store_lookup (LENGTH rs + 1) t'.refs = some (semanticPrimitives.store_v.Refv (semanticPrimitives.v.Litv (ast.lit.IntLit (if n ≤ int_of_num 100 then int_of_num 91 else n - int_of_num 10))))) by_
       (gvs [dafny_to_cakemlProof.state_rel, dafny_to_cakemlProof.locals_rel]
        \\ first_x_assum (qspecl_then [implode (lit "v1"), some (value.IntV (if n ≤ int_of_num 100 then int_of_num 91 else n - int_of_num 10))] mp_tac)
        \\ (impl_tac
            >- (simp_ [mccarthy_vars_fresh]))
        \\ strip_tac
        \\ first_x_assum (qspecl_then [value.IntV (if n ≤ int_of_num 100 then int_of_num 91 else n - int_of_num 10)] mp_tac)
        \\ simp_ []
        \\ strip_tac
        \\ imp_res_tac mccarthy_val_rel_int
        \\ gvs [mccarthy_call_env, nslookup_nsbind])
  \\ hol_have (t'.eval_oracle = t.eval_oracle) by_ (mp_tac_spec evaluate_eval_oracle [{ t with clock := ck }, t', (mccarthy_call_env clos_env body (semanticPrimitives.v.Litv (ast.lit.IntLit n)) (LENGTH rs)), [body], (Rerr (Rraise (Conv (some ret_stamp) [])))] mp_tac
   \\ (impl_tac >- (unabbrev t \\ gvs [ml_translator.build_state, ml_translator.empty_state]))
   \\ simp_ [])
  \\ hol_have (rs ++ DROP (LENGTH rs) t'.refs = t'.refs) by_
       (match_mp_tac store_preserve_prefix
        \\ unabbrev t
        \\ gvs [ml_translator.build_state]
        \\ asm_exists_tac)
  \\ qexists_tac (DROP (LENGTH rs) t'.refs)
  \\ qexists_tac (t'.ptr_eq_oracle)
  \\ simp_ [ml_prog.eval_rel, ml_translator.build_state, ml_translator.empty_state]
  \\ qexists_tac (ck)
  \\ qexists_tac (t'.clock)
  \\ unabbrev t
  \\ gvs [ml_translator.build_state, ml_translator.empty_state, mccarthy_call_env, mccarthy_fun]
  \\ simp_ [evaluate_def, dafny_do_app, semanticPrimitives.store_alloc, semanticPrimitives.nsOptBind, neq_nslookup_nsbind, nslookup_nsbind]
  \\ gvs [clos_env_ok_def, has_cons_def]
  \\ simp_ [semanticPrimitives.can_pmatch_all, semanticPrimitives.pmatch, mk_id, semanticPrimitives.same_type, semanticPrimitives.same_ctor, ret_stamp, ast.pat_bindings, evaluate_def, dafny_do_app, neq_nslookup_nsbind, nslookup_nsbind]
  \\ gvs [dafny_to_cakemlProof.cml_state_preserved])

/- HOL4: evaluate_exp st env b = (st,Rval (BoolV bv)) ∧ (bv ⇒ evaluate_exp st env a = (st,Rval (BoolV T))) ⇒ SND (evaluate_exp st env (imp b a)) = Rval (BoolV T) -/
theorem IMP_SND_evaluate_exp_imp (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (b : dafny_ast.exp) (bv : Prop) (a : dafny_ast.exp) :
    evaluate_exp st env b = (st, exp_result.Rval (value.BoolV bv)) ∧
        (bv → evaluate_exp st env a = (st, exp_result.Rval (value.BoolV True))) →
      Prod.snd (evaluate_exp st env (dafny_ast.exp.BinOp bin_op.Imp b a)) = exp_result.Rval (value.BoolV True) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [evaluate_exp_def, do_sc_def, do_bop_def]
  \\ Cases_on bv
  \\ gvs [])

/- HOL4: helper -/
theorem holds_And_bool (p q : Prop) (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (a b : dafny_ast.exp) :
    evaluate_exp st env a = (st, exp_result.Rval (value.BoolV p)) →
      evaluate_exp st env b = (st, exp_result.Rval (value.BoolV q)) →
        evaluate_exp st env (dafny_ast.exp.BinOp bin_op.And a b) = (st, exp_result.Rval (value.BoolV (p ∧ q))) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ Cases_on p
  \\ gvs [evaluate_exp_def, do_sc_def, do_bop_def])

/- HOL4: helper -/
theorem holds_Imp_bool (p q : Prop) (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (a b : dafny_ast.exp) :
    evaluate_exp st env a = (st, exp_result.Rval (value.BoolV p)) →
      (p → evaluate_exp st env b = (st, exp_result.Rval (value.BoolV q))) →
        evaluate_exp st env (dafny_ast.exp.BinOp bin_op.Imp a b) = (st, exp_result.Rval (value.BoolV (p → q))) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ Cases_on p
  \\ gvs [evaluate_exp_def, do_sc_def, do_bop_def])

/- HOL4: helper -/
theorem holds_Let (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (n : mlstring) (rhs body : dafny_ast.exp) (w : value) (r : exp_result value) :
    evaluate_exp st env rhs = (st, exp_result.Rval w) →
      evaluate_exp (dafny_semanticPrimitives.push_local st n w) env body = (dafny_semanticPrimitives.push_local st n w, r) →
        evaluate_exp st env (dafny_ast.exp.Let [(n, rhs)] body) = (st, r) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [evaluate_exp_def, push_locals_def, push_local_def, pop_locals_def, safe_drop_def])

/- HOL4: helper -/
theorem holds_Forall_bool (p : Int → Prop) (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (vn : mlstring) (e : dafny_ast.exp) :
    (∀ i, evaluate_exp (dafny_semanticPrimitives.push_local st vn (value.IntV i)) env e =
        (dafny_semanticPrimitives.push_local st vn (value.IntV i), exp_result.Rval (value.BoolV (p i)))) →
      evaluate_exp st env (dafny_ast.exp.Forall (vn, type.IntT) e) = (st, exp_result.Rval (value.BoolV (∀ i, p i))) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ [evaluate_exp_def, eval_forall_def, all_values_def]
  \\ gvs [IN_DEF, GSPEC, PULL_EXISTS])

/- HOL4: helper -/
theorem holds_ForallHeap_arr (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (vn : mlstring) (len loc : Nat) (ty : type) (e : dafny_ast.exp) :
    ALOOKUP (dafny_semanticPrimitives.state.locals st) vn = some (some (value.ArrV len loc ty)) →
      (∀ hs, dafny_semanticPrimitives.valid_mod st.heap [loc] hs →
          evaluate_exp { st with heap := hs } env e = ({ st with heap := hs }, exp_result.Rval (value.BoolV True))) →
        evaluate_exp st env (dafny_ast.exp.ForallHeap [dafny_ast.exp.Var vn] e) = (st, exp_result.Rval (value.BoolV True)) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [evaluate_exp_def, read_local_def, get_locs_def, get_loc_def, OPT_MMAP]
  \\ irule eval_forall_True
  \\ gvs [IN_DEF])

/- HOL4: helper -/
theorem heap_inv_int (h : List dafny_semanticPrimitives.heap_value) (loc : Nat) (arr : List value) (i : Int) :
    dafny_semanticPrimitives.heap_inv h → oEL loc h = some (dafny_semanticPrimitives.heap_value.HArr arr type.IntT) →
      0 ≤ i → i < int_of_num (LENGTH arr) → ∃ x, oEL (Num i) arr = some (value.IntV x) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have (int_of_num (Num i) = i) by_ (gvs [INT_OF_NUM])
  \\ hol_have (Num i < LENGTH arr) by_
       (gvs [int_of_num_def, LENGTH]
        \\ omega)
  \\ hol_have (oEL (Num i) arr = some (EL (Num i) arr)) by_ (gvs [oEL_THM])
  \\ gvs [heap_inv_def]
  \\ first_x_assum drule_all
  \\ Cases_on (EL (Num i) arr)
  \\ gvs [value_has_type_def])

/- HOL4: helper -/
theorem swap_frame (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (k : mlstring) (len loc : Nat) (ix : Int) (arr arr1 : List value) :
    ALOOKUP st.locals (implode (lit "v0")) = some (some (value.ArrV len loc type.IntT)) →
      ALOOKUP st.locals_prev k = some (some (value.IntV ix)) →
        oEL loc st.heap = some (dafny_semanticPrimitives.heap_value.HArr arr1 type.IntT) →
          oEL loc st.heap_prev = some (dafny_semanticPrimitives.heap_value.HArr arr type.IntT) →
            LENGTH arr1 = len → LENGTH arr = len → dafny_semanticPrimitives.heap_inv st.heap → dafny_semanticPrimitives.heap_inv st.heap_prev →
              evaluate_exp st env
                  (dafny_ast.exp.Let [(implode (lit " j'"), dafny_ast.exp.Prev (dafny_ast.exp.Var k))]
                    (dafny_ast.exp.Forall (implode (lit " j"), type.IntT)
                      (dafny_ast.exp.BinOp bin_op.Imp
                        (dafny_ast.exp.BinOp bin_op.And
                          (dafny_ast.exp.UnOp un_op.Not
                            (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit " j"))) (dafny_ast.exp.Var (implode (lit " j'")))))
                          (dafny_ast.exp.BinOp bin_op.And
                            (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 0))) (dafny_ast.exp.Var (implode (lit " j"))))
                            (dafny_ast.exp.BinOp bin_op.Lt (dafny_ast.exp.Var (implode (lit " j"))) (dafny_ast.exp.ArrLen (dafny_ast.exp.Var (implode (lit "v0")))))))
                        (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.ArrSel (dafny_ast.exp.Var (implode (lit "v0"))) (dafny_ast.exp.Var (implode (lit " j"))))
                          (dafny_ast.exp.PrevHeap (dafny_ast.exp.ArrSel (dafny_ast.exp.Var (implode (lit "v0"))) (dafny_ast.exp.Var (implode (lit " j"))))))))) =
                (st, exp_result.Rval (value.BoolV (∀ j, j ≠ ix ∧ 0 ≤ j ∧ j < int_of_num len → oEL (Num j) arr1 = oEL (Num j) arr))) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ with_thm holds_Let (qspecl_then [st, env, implode (lit " j'"), _, _, value.IntV ix] irule)
  >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, push_local_def, use_prev_def, unuse_prev_def, use_prev_heap_def, unuse_prev_heap_def, index_array_def, val_to_num_def, get_array_len_def, value_same_type_def])
  \\ irule holds_Forall_bool
  \\ qx_gen_tac j
  \\ irule holds_Imp_bool
  >- (irule holds_And_bool
      >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, push_local_def, use_prev_def, unuse_prev_def, use_prev_heap_def, unuse_prev_heap_def, index_array_def, val_to_num_def, get_array_len_def, value_same_type_def])
      \\ irule holds_And_bool
      \\ simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, push_local_def, use_prev_def, unuse_prev_def, use_prev_heap_def, unuse_prev_heap_def, index_array_def, val_to_num_def, get_array_len_def, value_same_type_def])
  \\ rpt strip_tac
  \\ hol_have (∃ x y, oEL (Num j) arr1 = some (value.IntV x) ∧ oEL (Num j) arr = some (value.IntV y)) by_
       (with_thm heap_inv_int (qspecl_then [st.heap, loc, arr1, j] mp_tac)
        \\ with_thm heap_inv_int (qspecl_then [st.heap_prev, loc, arr, j] mp_tac)
        \\ gvs [])
  \\ hol_have (¬ j < 0) by_ (omega)
  \\ simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, do_uop_def, push_local_def, use_prev_def, unuse_prev_def, use_prev_heap_def, unuse_prev_heap_def, index_array_def, val_to_num_def, get_array_len_def, value_same_type_def])

/- HOL4: forall [(«v0»,ArrT IntT); («v1»,IntT); («v2»,IntT)]
    (imp
       (BinOp And (BinOp And (int_le (int_lit 0) (Var «v1»)) (int_lt (Var «v1») (ArrLen (Var «v0»))))
          (BinOp And (int_le (int_lit 0) (Var «v2»)) (int_lt (Var «v2») (ArrLen (Var «v0»)))))
       (Let [(«v3»,ArrSel (Var «v0») (Var «v1»))]
          (BinOp And (int_le (int_lit 0) (Var «v1»))
             (BinOp And (int_lt (Var «v1») (ArrLen (Var «v0»)))
                (BinOp And (dfy_eq (ArrSel (Var «v0») (Var «v2»)) (ArrSel (Var «v0») (Var «v2»)))
                   (BinOp And (dfy_eq (Var «v0») (Var «v0»))
                      (SetPrev
                         (ForallHeap [Var «v0»]
                            (imp
                               (BinOp And
                                  (dfy_eq (ArrSel (Var «v0») (Prev (Var «v1»))) (Prev (ArrSel (Var «v0») (Var «v2»))))
                                  (Let [(« j'»,Prev (Var «v1»))]
                                     (Forall (« j»,IntT)
                                        (imp
                                           (BinOp And (not (dfy_eq (Var « j») (Var « j'»)))
                                              (BinOp And (int_le (int_lit 0) (Var « j»))
                                                 (int_lt (Var « j») (ArrLen (Var «v0»)))))
                                           (dfy_eq (ArrSel (Var «v0») (Var « j»))
                                              (PrevHeap (ArrSel (Var «v0») (Var « j»))))))))
                               (BinOp And (int_le (int_lit 0) (Var «v2»))
                                  (BinOp And (int_lt (Var «v2») (ArrLen (Var «v0»)))
                                     (BinOp And (dfy_eq (Var «v3») (Var «v3»))
                                        (BinOp And (dfy_eq (Var «v0») (Var «v0»))
                                           (SetPrev
                                              (ForallHeap [Var «v0»]
                                                 (imp
                                                    (BinOp And
                                                       (dfy_eq (ArrSel (Var «v0») (Prev (Var «v2»))) (Prev (Var «v3»)))
                                                       (Let [(« j'»,Prev (Var «v2»))]
                                                          (Forall (« j»,IntT)
                                                             (imp
                                                                (BinOp And (not (dfy_eq (Var « j») (Var « j'»)))
                                                                   (BinOp And (int_le (int_lit 0) (Var « j»))
                                                                      (int_lt (Var « j») (ArrLen (Var «v0»)))))
                                                                (dfy_eq (ArrSel (Var «v0») (Var « j»))
                                                                   (PrevHeap (ArrSel (Var «v0») (Var « j»))))))))
                                                    (BinOp And
                                                       (dfy_eq (ArrSel (Old (Var «v0»)) (Old (Var «v1»)))
                                                          (OldHeap (ArrSel (Old (Var «v0»)) (Old (Var «v2»)))))
                                                       (dfy_eq (ArrSel (Old (Var «v0»)) (Old (Var «v2»)))
                                                          (OldHeap (ArrSel (Old (Var «v0»)) (Old (Var «v1»)))))))))))))))))))))) -/
theorem swap_correct :
    dafny_wp_calc.forall
      [(implode (lit "v0"), type.ArrT type.IntT), (implode (lit "v1"), type.IntT), (implode (lit "v2"), type.IntT)]
      (dafny_ast.exp.BinOp bin_op.Imp
        (dafny_ast.exp.BinOp bin_op.And
          (dafny_ast.exp.BinOp bin_op.And
            (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
              (dafny_ast.exp.Var (implode (lit "v1"))))
            (dafny_ast.exp.BinOp bin_op.Lt (dafny_ast.exp.Var (implode (lit "v1")))
              (dafny_ast.exp.ArrLen (dafny_ast.exp.Var (implode (lit "v0"))))))
          (dafny_ast.exp.BinOp bin_op.And
            (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
              (dafny_ast.exp.Var (implode (lit "v2"))))
            (dafny_ast.exp.BinOp bin_op.Lt (dafny_ast.exp.Var (implode (lit "v2")))
              (dafny_ast.exp.ArrLen (dafny_ast.exp.Var (implode (lit "v0")))))))
        (dafny_ast.exp.Let
          [(implode (lit "v3"),
              dafny_ast.exp.ArrSel (dafny_ast.exp.Var (implode (lit "v0"))) (dafny_ast.exp.Var (implode (lit "v1"))))]
          (dafny_ast.exp.BinOp bin_op.And
            (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
              (dafny_ast.exp.Var (implode (lit "v1"))))
            (dafny_ast.exp.BinOp bin_op.And
              (dafny_ast.exp.BinOp bin_op.Lt (dafny_ast.exp.Var (implode (lit "v1")))
                (dafny_ast.exp.ArrLen (dafny_ast.exp.Var (implode (lit "v0")))))
              (dafny_ast.exp.BinOp bin_op.And
                (dafny_ast.exp.BinOp bin_op.Eq
                  (dafny_ast.exp.ArrSel (dafny_ast.exp.Var (implode (lit "v0"))) (dafny_ast.exp.Var (implode (lit "v2"))))
                  (dafny_ast.exp.ArrSel (dafny_ast.exp.Var (implode (lit "v0")))
                    (dafny_ast.exp.Var (implode (lit "v2")))))
                (dafny_ast.exp.BinOp bin_op.And
                  (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v0")))
                    (dafny_ast.exp.Var (implode (lit "v0"))))
                  (dafny_ast.exp.SetPrev
                    (dafny_ast.exp.ForallHeap [dafny_ast.exp.Var (implode (lit "v0"))]
                      (dafny_ast.exp.BinOp bin_op.Imp
                        (dafny_ast.exp.BinOp bin_op.And
                          (dafny_ast.exp.BinOp bin_op.Eq
                            (dafny_ast.exp.ArrSel (dafny_ast.exp.Var (implode (lit "v0")))
                              (dafny_ast.exp.Prev (dafny_ast.exp.Var (implode (lit "v1")))))
                            (dafny_ast.exp.Prev
                              (dafny_ast.exp.ArrSel (dafny_ast.exp.Var (implode (lit "v0")))
                                (dafny_ast.exp.Var (implode (lit "v2"))))))
                          (dafny_ast.exp.Let
                            [(implode (lit " j'"), dafny_ast.exp.Prev (dafny_ast.exp.Var (implode (lit "v1"))))]
                            (dafny_ast.exp.Forall (implode (lit " j"), type.IntT)
                              (dafny_ast.exp.BinOp bin_op.Imp
                                (dafny_ast.exp.BinOp bin_op.And
                                  (dafny_ast.exp.UnOp un_op.Not
                                    (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit " j")))
                                      (dafny_ast.exp.Var (implode (lit " j'")))))
                                  (dafny_ast.exp.BinOp bin_op.And
                                    (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
                                      (dafny_ast.exp.Var (implode (lit " j"))))
                                    (dafny_ast.exp.BinOp bin_op.Lt (dafny_ast.exp.Var (implode (lit " j")))
                                      (dafny_ast.exp.ArrLen (dafny_ast.exp.Var (implode (lit "v0")))))))
                                (dafny_ast.exp.BinOp bin_op.Eq
                                  (dafny_ast.exp.ArrSel (dafny_ast.exp.Var (implode (lit "v0")))
                                    (dafny_ast.exp.Var (implode (lit " j"))))
                                  (dafny_ast.exp.PrevHeap
                                    (dafny_ast.exp.ArrSel (dafny_ast.exp.Var (implode (lit "v0")))
                                      (dafny_ast.exp.Var (implode (lit " j"))))))))))
                        (dafny_ast.exp.BinOp bin_op.And
                          (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
                            (dafny_ast.exp.Var (implode (lit "v2"))))
                          (dafny_ast.exp.BinOp bin_op.And
                            (dafny_ast.exp.BinOp bin_op.Lt (dafny_ast.exp.Var (implode (lit "v2")))
                              (dafny_ast.exp.ArrLen (dafny_ast.exp.Var (implode (lit "v0")))))
                            (dafny_ast.exp.BinOp bin_op.And
                              (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v3")))
                                (dafny_ast.exp.Var (implode (lit "v3"))))
                              (dafny_ast.exp.BinOp bin_op.And
                                (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v0")))
                                  (dafny_ast.exp.Var (implode (lit "v0"))))
                                (dafny_ast.exp.SetPrev
                                  (dafny_ast.exp.ForallHeap [dafny_ast.exp.Var (implode (lit "v0"))]
                                    (dafny_ast.exp.BinOp bin_op.Imp
                                      (dafny_ast.exp.BinOp bin_op.And
                                        (dafny_ast.exp.BinOp bin_op.Eq
                                          (dafny_ast.exp.ArrSel (dafny_ast.exp.Var (implode (lit "v0")))
                                            (dafny_ast.exp.Prev (dafny_ast.exp.Var (implode (lit "v2")))))
                                          (dafny_ast.exp.Prev (dafny_ast.exp.Var (implode (lit "v3")))))
                                        (dafny_ast.exp.Let
                                          [(implode (lit " j'"),
                                              dafny_ast.exp.Prev (dafny_ast.exp.Var (implode (lit "v2"))))]
                                          (dafny_ast.exp.Forall (implode (lit " j"), type.IntT)
                                            (dafny_ast.exp.BinOp bin_op.Imp
                                              (dafny_ast.exp.BinOp bin_op.And
                                                (dafny_ast.exp.UnOp un_op.Not
                                                  (dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit " j")))
                                                    (dafny_ast.exp.Var (implode (lit " j'")))))
                                                (dafny_ast.exp.BinOp bin_op.And
                                                  (dafny_ast.exp.BinOp bin_op.Le
                                                    (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
                                                    (dafny_ast.exp.Var (implode (lit " j"))))
                                                  (dafny_ast.exp.BinOp bin_op.Lt (dafny_ast.exp.Var (implode (lit " j")))
                                                    (dafny_ast.exp.ArrLen (dafny_ast.exp.Var (implode (lit "v0")))))))
                                              (dafny_ast.exp.BinOp bin_op.Eq
                                                (dafny_ast.exp.ArrSel (dafny_ast.exp.Var (implode (lit "v0")))
                                                  (dafny_ast.exp.Var (implode (lit " j"))))
                                                (dafny_ast.exp.PrevHeap
                                                  (dafny_ast.exp.ArrSel (dafny_ast.exp.Var (implode (lit "v0")))
                                                    (dafny_ast.exp.Var (implode (lit " j"))))))))))
                                      (dafny_ast.exp.BinOp bin_op.And
                                        (dafny_ast.exp.BinOp bin_op.Eq
                                          (dafny_ast.exp.ArrSel
                                            (dafny_ast.exp.Old (dafny_ast.exp.Var (implode (lit "v0"))))
                                            (dafny_ast.exp.Old (dafny_ast.exp.Var (implode (lit "v1")))))
                                          (dafny_ast.exp.OldHeap
                                            (dafny_ast.exp.ArrSel
                                              (dafny_ast.exp.Old (dafny_ast.exp.Var (implode (lit "v0"))))
                                              (dafny_ast.exp.Old (dafny_ast.exp.Var (implode (lit "v2")))))))
                                        (dafny_ast.exp.BinOp bin_op.Eq
                                          (dafny_ast.exp.ArrSel
                                            (dafny_ast.exp.Old (dafny_ast.exp.Var (implode (lit "v0"))))
                                            (dafny_ast.exp.Old (dafny_ast.exp.Var (implode (lit "v2")))))
                                          (dafny_ast.exp.OldHeap
                                            (dafny_ast.exp.ArrSel
                                              (dafny_ast.exp.Old (dafny_ast.exp.Var (implode (lit "v0"))))
                                              (dafny_ast.exp.Old
                                                (dafny_ast.exp.Var (implode (lit "v1")))))))))))))))))))))))) := by
  hol4 ⟨⟩ (simp_ [forall_def, strict_locals_ok_def, state_inv_def, eval_true_def, eval_exp_def]
  \\ rpt strip_tac
  \\ gvs [all_values_def, IN_DEF, GSPEC, PULL_EXISTS, DISJ_IMP_THM, FORALL_AND_THM]
  \\ (rename1 (ALOOKUP _ (implode (lit "v0")) = some (some (value.ArrV len loc type.IntT))))
  \\ (rename1 (ALOOKUP _ (implode (lit "v1")) = some (some (value.IntV idx_i))))
  \\ (rename1 (ALOOKUP _ (implode (lit "v2")) = some (some (value.IntV idx_j))))
  \\ hol_have (∃ arr, oEL loc st.heap_old = some (dafny_semanticPrimitives.heap_value.HArr arr type.IntT) ∧ LENGTH arr = len) by_
       (imp_res_tac ALOOKUP_MEM
        \\ gvs [locals_inv_def, EVERY_MEM]
        \\ first_x_assum drule
        \\ gvs [value_inv_def])
  \\ qexistsl_tac [0, 0]
  \\ with_thm holds_Imp (qspecl_then [(0 ≤ idx_i ∧ idx_i < int_of_num len) ∧ 0 ≤ idx_j ∧ idx_j < int_of_num len] irule)
  >- (irule holds_And_bool
      \\ irule holds_And_bool
      \\ simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, get_array_len_def])
  \\ rpt strip_tac
  \\ hol_have (∃ val_i val_j, oEL (Num idx_i) arr = some (value.IntV val_i) ∧ oEL (Num idx_j) arr = some (value.IntV val_j)) by_
       (with_thm heap_inv_int (qspecl_then [st.heap_old, loc, arr, idx_i] mp_tac)
        \\ with_thm heap_inv_int (qspecl_then [st.heap_old, loc, arr, idx_j] mp_tac)
        \\ gvs [])
  \\ with_thm holds_Let (qspecl_then [_, env, implode (lit "v3"), _, _, value.IntV val_i] irule)
  >- (simp_ [evaluate_exp_def, read_local_def, index_array_def, val_to_num_def])
  \\ rpt (irule holds_And
          >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, get_array_len_def, index_array_def, val_to_num_def, push_local_def, value_same_type_def, use_prev_def, unuse_prev_def]))
  \\ irule holds_SetPrev
  \\ irule holds_ForallHeap_arr
  \\ qexistsl_tac [len, loc]
  \\ conj_tac
  >- (qexists_tac (type.IntT)
      \\ simp_ [push_local_def])
  \\ qx_gen_tac hs
  \\ strip_tac
  \\ hol_have (∃ arr1, oEL loc hs = some (dafny_semanticPrimitives.heap_value.HArr arr1 type.IntT) ∧ LENGTH arr1 = len ∧ dafny_semanticPrimitives.heap_inv hs) by_ (gvs [dafny_semanticPrimitives.valid_mod_def, push_local_def])
  \\ hol_have (∃ x, oEL (Num idx_i) arr1 = some (value.IntV x)) by_
       (with_thm heap_inv_int (qspecl_then [hs, loc, arr1, idx_i] mp_tac)
        \\ gvs [])
  \\ (rename1 (oEL (Num idx_i) arr1 = some (value.IntV x)))
  \\ with_thm holds_Imp (qspecl_then [x = val_j ∧ ∀ j, j ≠ idx_i ∧ 0 ≤ j ∧ j < int_of_num len → oEL (Num j) arr1 = oEL (Num j) arr] irule)
  >- (irule holds_And_bool
      >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, get_array_len_def, index_array_def, val_to_num_def, push_local_def, value_same_type_def, use_prev_def, unuse_prev_def])
      \\ irule swap_frame
      \\ qexists_tac loc
      \\ gvs [push_local_def])
  \\ rpt strip_tac
  \\ rpt (irule holds_And
          >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, get_array_len_def, index_array_def, val_to_num_def, push_local_def, value_same_type_def, use_prev_def, unuse_prev_def]))
  \\ irule holds_SetPrev
  \\ irule holds_ForallHeap_arr
  \\ qexistsl_tac [len, loc]
  \\ conj_tac
  >- (qexists_tac (type.IntT)
      \\ simp_ [push_local_def])
  \\ qx_gen_tac hs2
  \\ strip_tac
  \\ hol_have (∃ arr2, oEL loc hs2 = some (dafny_semanticPrimitives.heap_value.HArr arr2 type.IntT) ∧ LENGTH arr2 = len ∧ dafny_semanticPrimitives.heap_inv hs2) by_ (gvs [dafny_semanticPrimitives.valid_mod_def, push_local_def])
  \\ hol_have (∃ y, oEL (Num idx_j) arr2 = some (value.IntV y)) by_
       (with_thm heap_inv_int (qspecl_then [hs2, loc, arr2, idx_j] mp_tac)
        \\ gvs [])
  \\ (rename1 (oEL (Num idx_j) arr2 = some (value.IntV y)))
  \\ with_thm holds_Imp (qspecl_then [y = val_i ∧ ∀ j, j ≠ idx_j ∧ 0 ≤ j ∧ j < int_of_num len → oEL (Num j) arr2 = oEL (Num j) arr1] irule)
  >- (irule holds_And_bool
      >- (simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, get_array_len_def, index_array_def, val_to_num_def, push_local_def, value_same_type_def, use_prev_def, unuse_prev_def])
      \\ irule swap_frame
      \\ qexists_tac loc
      \\ gvs [push_local_def])
  \\ rpt strip_tac
  \\ hol_have (oEL (Num idx_i) arr2 = some (value.IntV val_j)) by_
       (Cases_on (idx_i = idx_j)
        >- gvs []
        \\ qpat_x_assum (∀ j, j ≠ idx_j ∧ _ → _) (qspecl_then [idx_i] mp_tac)
        \\ gvs [])
  \\ hol_have (¬ idx_i < 0 ∧ ¬ idx_j < 0) by_ (omega)
  \\ simp_ [evaluate_exp_def, read_local_def, do_sc_def, do_bop_def, get_array_len_def, index_array_def, val_to_num_def, push_local_def, value_same_type_def, use_prev_def, unuse_prev_def, use_old_def, unuse_old_def, use_old_heap_def, unuse_old_heap_def])

end dafny_vcg_example
