import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.Semantics.DafnyEvalRelDefs
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.Semantics.DafnyProps
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluate
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluateProps
import CakeML.Basis.Pure.Mlstring
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors dafny_ast dafny_semanticPrimitives dafnyProps dafny_evaluate dafny_evaluateProps mlstring alist dafny_misc misc toto mllist alignment arithmetic blast bitstring bag byte combin container list pred_set finite_map rich_list llist option pair sorting relation comparison bit sptree words set_sep indexedLists string machine_ieee integer_word address path res_quan lprefix_lub mergesort
hol4_simps mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def dafnyProps.with_same_locals dafnyProps.with_same_clock dafnyProps.declare_local_clock dafnyProps.restore_caller_clock dafny_semanticPrimitives.value_same_type_def dafny_semanticPrimitives.value_has_type_def dafny_semanticPrimitives.lit_to_val_def dafny_ast.member_name_def dafny_ast.get_param_names_def
set_option hol4.v2 true

namespace dafny_eval_rel
set_option autoImplicit false
open HOL
open dafny_ast (bin_op exp lhs_exp member_decl program rhs_exp statement type un_op)
open dafny_evaluate (evaluate_exps)
open dafny_semanticPrimitives (exp_result get_member heap_value read_local restore_caller sem_env set_up_call state stmt_result stop value value_same_type)
open mlstring (mlstring)

/- HOL4: eval_true st env True -/
theorem eval_true_true (st : state) (env : sem_env) : eval_true st env (exp.Lit (dafny_ast.lit.BoolL True)) := by
  hol4 ⟨⟩ (gvs [eval_true_def, eval_exp_def, evaluate_exp_def]
  \\ qexistsl_tac [0, 0]
  \\ simp_ [])
attribute [hol_ss] eval_true_true

/- HOL4: conj [] = True -/
theorem conj_empty : conj [] = exp.Lit (dafny_ast.lit.BoolL True) := by
  hol4 ⟨⟩ (rewrite_tac [conj_def])
attribute [hol_ss] conj_empty

/- HOL4: value_same_type v v -/
theorem value_same_type_same_value (v : value) : value_same_type v v := by
  hol4 ⟨⟩ (Cases_on v
  \\ gvs [value_same_type_def])
attribute [hol_ss] value_same_type_same_value

/- HOL4: eval_true st env (imp p q) ∧ eval_true st env p ⇒ eval_true st env q -/
theorem eval_true_mp (st : state) (env : sem_env) (p : exp) (q : exp) :
    eval_true st env (exp.BinOp bin_op.Imp p q) ∧ eval_true st env p → eval_true st env q := by
  hol4 ⟨⟩ (gvs [eval_true_def, eval_exp_def]
  \\ rpt strip_tac
  \\ pop_assum mp_tac
  \\ drule evaluate_exp_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck1'] assume_tac)
  \\ strip_tac
  \\ drule evaluate_exp_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck1] assume_tac)
  \\ gvs [evaluate_exp_def, do_sc_def, do_bop_def, AllCaseEqs])

/- HOL4: eval_true st env (conj (x::xs)) ⇔ eval_true st env x ∧ eval_true st env (conj xs) -/
theorem eval_true_cons (st : state) (env : sem_env) (x : exp) (xs : List exp) :
    eval_true st env (conj (x :: xs)) = (eval_true st env x ∧ eval_true st env (conj xs)) := by
  hol4 ⟨⟩ (namedCases_on (xs) ["", "x₁ xs₁"]
  \\ simp_ [conj_def]
  \\ gvs [eval_true_def, eval_exp_def]
  \\ eq_tac
  >- (rpt strip_tac
      \\ gvs [evaluate_exp_def, do_sc_def, do_bop_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [])
  \\ rpt strip_tac
  \\ pop_assum mp_tac
  \\ drule evaluate_exp_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck1'] assume_tac)
  \\ strip_tac
  \\ drule evaluate_exp_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck2] assume_tac)
  \\ qexists_tac (ck1 + ck1')
  \\ gvs [evaluate_exp_def, do_sc_def, do_bop_def, ADD_COMM])

/- HOL4: ∀xs st env. eval_true st env (conj xs) ⇔ EVERY (eval_true st env) xs -/
theorem eval_true_conj_every (xs : List exp) (st : state) (env : sem_env) :
    eval_true st env (conj xs) = EVERY (eval_true st env) xs := by
  hol4 ⟨xs st env⟩ (Induct_on xs
  \\ simp_ [eval_true_cons, conj_empty, eval_true_true])

/- HOL4: ∀es vs st env.
    LIST_REL (eval_exp st env) es vs ⇒
    ∃ck ck₁. evaluate_exps (st with clock := ck) env es = (st with clock := ck₁,Rval vs) -/
theorem eval_exp_evaluate_exps (es : List exp) (vs : List value) (st : state) (env : sem_env) :
    LIST_REL (eval_exp st env) es vs →
      ∃ ck ck₁, evaluate_exps { st with clock := ck } env es = ({ st with clock := ck₁ }, exp_result.Rval vs) := by
  hol4 ⟨es vs st env⟩ (Induct
  >- (simp_ [evaluate_exp_def]
      \\ gen_tac
      \\ qexistsl_tac [0, 0]
      \\ simp_ [])
  \\ (qx_gen_tac e
      \\ qx_gen_tac vs
      \\ qx_gen_tac st
      \\ qx_gen_tac env)
  \\ strip_tac
  \\ namedCases_on (vs) ["", "v vs₁"]
  \\ gvs []
  \\ simp_ [evaluate_exp_def]
  \\ fs [eval_exp_def]
  \\ first_x_assum drule
  \\ strip_tac
  \\ pop_assum mp_tac
  \\ drule evaluate_exp_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck] assume_tac)
  \\ strip_tac
  \\ mp_tac evaluate_exp_add_to_clock
  \\ strip_tac
  \\ first_x_assum drule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck2] assume_tac)
  \\ qexistsl_tac [ck1 + ck, ck₁ + ck2]
  \\ gvs [ADD_COMM])

/- HOL4: eval_true st env (CanEval e) ⇒ ∃v. eval_exp st env e v -/
theorem eval_true_CanEval (st : state) (env : sem_env) (e : exp) :
    eval_true st env (CanEval e) → ∃ v, eval_exp st env e v := by
  hol4 ⟨⟩ (gvs [eval_true_def, CanEval_def, evaluate_exp_def, eval_exp_def]
  \\ gvs [AllCaseEqs, PULL_EXISTS, do_sc_def, do_bop_def]
  \\ rpt strip_tac
  \\ gvs [evaluate_exp_def, AllCaseEqs, PULL_EXISTS, do_sc_def, do_bop_def]
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs []
  \\ first_x_assum irule_at)

/- HOL4: EVERY (eval_true st env) (MAP CanEval args) ⇒ ∃in_vs. LIST_REL (eval_exp st env) args in_vs -/
theorem EVERY_eval_true_CanEval (st : state) (env : sem_env) (args : List exp) :
    EVERY (eval_true st env) (MAP CanEval args) → ∃ in_vs, LIST_REL (eval_exp st env) args in_vs := by
  hol4 ⟨⟩ (Induct_on args
  \\ gvs []
  \\ rw_ []
  \\ res_tac
  \\ drule eval_true_CanEval
  \\ strip_tac
  \\ qexists_tac (v :: in_vs)
  \\ simp_ [])

/- HOL4: eval_exp st env (not (not x)) (BoolV b) ⇒ eval_exp st env x (BoolV b) -/
theorem eval_exp_not_not (st : state) (env : sem_env) (x : exp) (b : Prop) :
    eval_exp st env (exp.UnOp un_op.Not (exp.UnOp un_op.Not x)) (value.BoolV b) → eval_exp st env x (value.BoolV b) := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [eval_exp_def, evaluate_exp_def, do_uop_def, AllCaseEqs]
  \\ hol_have (b'' = b) by_ (metis_tac [])
  \\ gvs []
  \\ first_x_assum irule_at)

/- HOL4: eval_exp st env a (BoolV b) ⇒ eval_exp st env (not a) (BoolV (¬b)) -/
theorem eval_exp_bool_not (st : state) (env : sem_env) (a : exp) (b : Prop) :
    eval_exp st env a (value.BoolV b) → eval_exp st env (exp.UnOp un_op.Not a) (value.BoolV ¬b) := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [eval_exp_def]
  \\ qexistsl_tac [ck1, ck2]
  \\ simp_ [evaluate_exp_def, do_uop_def])

/- HOL4: eval_true st env (IsBool a) ⇒ ∃b. eval_exp st env a (BoolV b) -/
theorem eval_true_isbool (st : state) (env : sem_env) (a : exp) :
    eval_true st env (IsBool a) → ∃ b, eval_exp st env a (value.BoolV b) := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [eval_true_def, eval_exp_def, IsBool_def, CanEval_def, evaluate_exp_def, do_sc_def, do_bop_def, value_same_type_def, AllCaseEqs]
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs []
  \\ Cases_on v
  \\ gvs []
  \\ first_x_assum irule_at)

/- HOL4: eval_true st env (IsBool a) ⇒ eval_true st env a ∨ eval_true st env (not a) -/
theorem eval_true_isbool_cases (st : state) (env : sem_env) (a : exp) :
    eval_true st env (IsBool a) → eval_true st env a ∨ eval_true st env (exp.UnOp un_op.Not a) := by
  hol4 ⟨⟩ (strip_tac
  \\ drule eval_true_isbool
  \\ disch_then (choose b assume_tac)
  \\ Cases_on b
  \\ gvs [eval_true_def]
  \\ drule eval_exp_bool_not
  \\ simp_ [])

/- HOL4: eval_true st env (imp a b) ⇒ eval_true st env a ⇒ eval_true st env b -/
theorem eval_true_imp (st : state) (env : sem_env) (a : exp) (b : exp) :
    eval_true st env (exp.BinOp bin_op.Imp a b) → eval_true st env a → eval_true st env b := by
  hol4 ⟨⟩ (strip_tac
  \\ strip_tac
  \\ gvs [eval_true_def, eval_exp_def]
  \\ pop_assum mp_tac
  \\ drule evaluate_exp_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck1'] assume_tac)
  \\ strip_tac
  \\ drule evaluate_exp_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck1] assume_tac)
  \\ gvs [evaluate_exp_def, do_sc_def, do_bop_def, AllCaseEqs])

/- HOL4: eval_stmt st env Skip st Rcont -/
theorem eval_stmt_Skip (st : state) (env : sem_env) : eval_stmt st env statement.Skip st stmt_result.Rcont := by
  hol4 ⟨⟩ (gvs [eval_stmt_def, evaluate_stmt_def, state_component_equality])

/- HOL4: eval_true st env e ⇒ eval_stmt st env (Assert e) st Rcont -/
theorem eval_stmt_Assert (st : state) (env : sem_env) (e : exp) :
    eval_true st env e → eval_stmt st env (statement.Assert e) st stmt_result.Rcont := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [eval_stmt_def, evaluate_stmt_def, eval_true_def, eval_exp_def, AllCaseEqs]
  \\ first_x_assum irule_at
  \\ simp_ [state_component_equality])

/- HOL4: eval_stmt st env Return st (Rstop Sret) -/
theorem eval_stmt_Return (st : state) (env : sem_env) :
    eval_stmt st env statement.Return st (stmt_result.Rstop stop.Sret) := by
  hol4 ⟨⟩ (gvs [eval_stmt_def, evaluate_stmt_def, state_component_equality])

/- HOL4: eval_stmt st env stmt₁ st₁ Rcont ∧ eval_stmt st₁ env stmt₂ st₂ Rcont ⇒ eval_stmt st env (Then stmt₁ stmt₂) st₂ Rcont -/
theorem eval_stmt_Then_cont (st : state) (env : sem_env) (stmt₁ : statement) (st₁ : state) (stmt₂ : statement) (st₂ : state) :
    eval_stmt st env stmt₁ st₁ stmt_result.Rcont ∧ eval_stmt st₁ env stmt₂ st₂ stmt_result.Rcont →
      eval_stmt st env (statement.Then stmt₁ stmt₂) st₂ stmt_result.Rcont := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [eval_stmt_def]
  \\ pop_assum mp_tac
  \\ drule evaluate_stmt_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck1'] assume_tac)
  \\ strip_tac
  \\ drule evaluate_stmt_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck2] assume_tac)
  \\ qexists_tac (ck1 + ck1')
  \\ gvs [evaluate_stmt_def, ADD_COMM]
  \\ simp_ [state_component_equality])

/- HOL4: eval_stmt st env stmt₁ st₁ (Rstop Sret) ⇒ eval_stmt st env (Then stmt₁ stmt₂) st₁ (Rstop Sret) -/
theorem eval_stmt_Then_ret (st : state) (env : sem_env) (stmt₁ : statement) (st₁ : state) (stmt₂ : statement) :
    eval_stmt st env stmt₁ st₁ (stmt_result.Rstop stop.Sret) →
      eval_stmt st env (statement.Then stmt₁ stmt₂) st₁ (stmt_result.Rstop stop.Sret) := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [eval_stmt_def, evaluate_stmt_def, AllCaseEqs]
  \\ first_x_assum irule_at
  \\ simp_ [state_component_equality])

/- HOL4: eval_stmt st env stmt₁ st₁ Rcont ∧ eval_stmt st₁ env stmt₂ st₂ (Rstop Sret) ⇒
  eval_stmt st env (Then stmt₁ stmt₂) st₂ (Rstop Sret) -/
theorem eval_stmt_Then_cont_ret (st : state) (env : sem_env) (stmt₁ : statement) (st₁ : state) (stmt₂ : statement) (st₂ : state) :
    eval_stmt st env stmt₁ st₁ stmt_result.Rcont ∧ eval_stmt st₁ env stmt₂ st₂ (stmt_result.Rstop stop.Sret) →
      eval_stmt st env (statement.Then stmt₁ stmt₂) st₂ (stmt_result.Rstop stop.Sret) := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [eval_stmt_def]
  \\ pop_assum mp_tac
  \\ drule evaluate_stmt_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck1'] assume_tac)
  \\ strip_tac
  \\ drule evaluate_stmt_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck2] assume_tac)
  \\ qexists_tac (ck1 + ck1')
  \\ gvs [evaluate_stmt_def, ADD_COMM]
  \\ simp_ [state_component_equality])

/- HOL4: eval_true st env grd ∧ eval_stmt st env thn st₁ ret ⇒ eval_stmt st env (If grd thn els) st₁ ret -/
theorem eval_stmt_If_thn (st : state) (env : sem_env) (grd : exp) (thn : statement) (st₁ : state) (ret : stmt_result) (els : statement) :
    eval_true st env grd ∧ eval_stmt st env thn st₁ ret → eval_stmt st env (statement.If grd thn els) st₁ ret := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [eval_stmt_def, eval_true_def, eval_exp_def]
  \\ simp_ [evaluate_stmt_def]
  \\ pop_assum mp_tac
  \\ drule evaluate_exp_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [x] assume_tac)
  \\ strip_tac
  \\ drule evaluate_stmt_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck2] assume_tac)
  \\ qexists_tac (ck1 + x)
  \\ gvs [ADD_COMM]
  \\ simp_ [dafny_evaluate.do_cond_def, state_component_equality])

/- HOL4: eval_true st env (not grd) ∧ eval_stmt st env els st₁ ret ⇒ eval_stmt st env (If grd thn els) st₁ ret -/
theorem eval_stmt_If_els (st : state) (env : sem_env) (grd : exp) (els : statement) (st₁ : state) (ret : stmt_result) (thn : statement) :
    eval_true st env (exp.UnOp un_op.Not grd) ∧ eval_stmt st env els st₁ ret →
      eval_stmt st env (statement.If grd thn els) st₁ ret := by
  hol4 ⟨⟩ (gvs [eval_stmt_def, eval_true_def]
  \\ strip_tac
  \\ (drule eval_exp_bool_not
      \\ disch_then assume_tac)
  \\ (drule eval_exp_not_not
      \\ disch_then assume_tac)
  \\ gvs []
  \\ gvs [eval_exp_def]
  \\ simp_ [evaluate_stmt_def]
  \\ drule evaluate_exp_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [x] assume_tac)
  \\ drule evaluate_stmt_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck2''] assume_tac)
  \\ qexists_tac (ck1'' + x)
  \\ gvs [ADD_COMM]
  \\ simp_ [dafny_evaluate.do_cond_def, state_component_equality])

/- HOL4: eval_rhs_exps st env (MAP SND ass) st₁ vs ∧ assi_values st₁ env (MAP FST ass) vs st' ⇒
  eval_stmt st env (Assign ass) st' Rcont -/
theorem eval_stmt_Assign (st : state) (env : sem_env) (ass : List (lhs_exp × rhs_exp)) (st₁ : state) (vs : List value) (st' : state) :
    eval_rhs_exps st env (MAP Prod.snd ass) st₁ vs ∧ assi_values st₁ env (MAP Prod.fst ass) vs st' →
      eval_stmt st env (statement.Assign ass) st' stmt_result.Rcont := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ fs [eval_rhs_exps_def, assi_values_def]
  \\ simp_ [eval_stmt_def, evaluate_stmt_def]
  \\ drule evaluate_rhs_exps_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck1'] assume_tac)
  \\ drule assign_values_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck2] assume_tac)
  \\ qexists_tac (ck1 + ck1')
  \\ gvs [ADD_COMM]
  \\ simp_ [state_component_equality])

/- HOL4: get_member mname env.prog = SOME (Method name ins reqs ens rds decrs outs mods body) ∧
  LIST_REL (eval_exp st env) args in_vs ∧ set_up_call st (MAP FST ins) in_vs (MAP FST outs) = SOME st₁ ∧
  eval_stmt st₁ env body st₂ (Rstop Sret) ∧ OPT_MMAP (read_local st₂.locals) (MAP FST outs) = SOME out_vs ∧
  LENGTH rets = LENGTH out_vs ∧ assi_values (restore_caller st₂ st) env rets out_vs st' ⇒
  eval_stmt st env (MetCall rets mname args) st' Rcont -/
theorem eval_stmt_MetCall (mname : mlstring) (env : sem_env) (name : mlstring) (ins : List (mlstring × type)) (reqs : List exp) (ens : List exp) (rds : List exp) (decrs : List exp) (outs : List (mlstring × type)) (mods : List exp) (body : statement) (st : state) (args : List exp) (in_vs : List value) (st₁ : state) (st₂ : state) (out_vs : List value) (rets : List lhs_exp) (st' : state) :
    get_member mname (sem_env.prog env) = some (member_decl.Method name ins reqs ens rds decrs outs mods body) ∧
        LIST_REL (eval_exp st env) args in_vs ∧
          set_up_call st (MAP Prod.fst ins) in_vs (MAP Prod.fst outs) = some st₁ ∧
            eval_stmt st₁ env body st₂ (stmt_result.Rstop stop.Sret) ∧
              OPT_MMAP (read_local (state.locals st₂)) (MAP Prod.fst outs) = some out_vs ∧
                LENGTH rets = LENGTH out_vs ∧ assi_values (restore_caller st₂ st) env rets out_vs st' →
      eval_stmt st env (statement.MetCall rets mname args) st' stmt_result.Rcont := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ [eval_stmt_def, evaluate_stmt_def]
  \\ (drule eval_exp_evaluate_exps
      \\ disch_then mp_tac)
  \\ strip_tac
  \\ simp_ []
  \\ fs [eval_stmt_def, assi_values_def]
  \\ qexists_tac (st₂.clock + ck + ck1 + ck1' + 1)
  \\ mp_tac evaluate_exp_add_to_clock
  \\ strip_tac
  \\ first_x_assum drule
  \\ simp_ []
  \\ disch_then (qspecl_then [st₂.clock + ck1 + ck1' + 1] assume_tac)
  \\ drule set_up_call_some_with_clock
  \\ disch_then assume_tac
  \\ simp_ [dafny_evaluate.dec_clock_def]
  \\ drule evaluate_stmt_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₁ + ck1' + st₂.clock] assume_tac)
  \\ gvs []
  \\ rewrite_tac [restore_caller_cur_with_clock, restore_caller_prev_with_clock]
  \\ drule assign_values_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₁ + ck2 + st₂.clock] assume_tac)
  \\ gvs []
  \\ simp_ [state_component_equality])

/- HOL4: eval_stmt st env stmt st' r ⇒
  st'.locals_old = st.locals_old ∧ st'.heap_old = st.heap_old ∧ st'.locals_prev = st.locals_prev ∧
  st'.heap_prev = st.heap_prev -/
theorem eval_stmt_const (st : state) (env : sem_env) (stmt : statement) (st' : state) (r : stmt_result) :
    eval_stmt st env stmt st' r →
      state.locals_old st' = state.locals_old st ∧
        state.heap_old st' = state.heap_old st ∧
          state.locals_prev st' = state.locals_prev st ∧ state.heap_prev st' = state.heap_prev st := by
  hol4 ⟨⟩ (simp_ [eval_stmt_def]
  \\ strip_tac
  \\ imp_res_tac evaluate_stmt_const
  \\ gvs [])

/- HOL4: st₁.locals_old = st.locals_old ∧ st₁.heap_old = st.heap_old ∧ st₁.locals_prev = st.locals_prev ∧ st₁.heap_prev = st.heap_prev ∧ eval_exp st₁ env (Old e) v ⇒
  eval_exp st env (Old e) v -/
theorem eval_exp_old_eq (st₁ : state) (st : state) (env : sem_env) (e : exp) (v : value) :
    state.locals_old st₁ = state.locals_old st ∧
        state.heap_old st₁ = state.heap_old st ∧
          state.locals_prev st₁ = state.locals_prev st ∧
            state.heap_prev st₁ = state.heap_prev st ∧ eval_exp st₁ env (exp.Old e) v →
      eval_exp st env (exp.Old e) v := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [eval_exp_def]
  \\ drule evaluate_exp_old_Rval_eq
  \\ gvs []
  \\ disch_then (qspecl_then [st] mp_tac)
  \\ simp_ []
  \\ strip_tac
  \\ qexists_tac ck
  \\ gvs []
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs [state_component_equality])

/- HOL4: st₁.locals_old = st.locals_old ∧ st₁.heap_old = st.heap_old ∧ st₁.locals_prev = st.locals_prev ∧
  st₁.heap_prev = st.heap_prev ⇒
  (eval_exp st₁ env (Old e) v ⇔ eval_exp st env (Old e) v) -/
theorem eval_exp_old_eq_2 (st₁ : state) (st : state) (env : sem_env) (e : exp) (v : value) :
    state.locals_old st₁ = state.locals_old st ∧
        state.heap_old st₁ = state.heap_old st ∧
          state.locals_prev st₁ = state.locals_prev st ∧ state.heap_prev st₁ = state.heap_prev st →
      eval_exp st₁ env (exp.Old e) v = eval_exp st env (exp.Old e) v := by
  hol4 ⟨⟩ (strip_tac
  \\ eq_tac
  \\ strip_tac
  \\ irule eval_exp_old_eq
  \\ gvs [])

/- HOL4: st.locals_old = st.locals ∧ st.heap_old = st.heap ⇒ (eval_exp st env (Old e) v ⇔ eval_exp st env e v) -/
theorem eval_exp_old_eq_not_old (st : state) (env : sem_env) (e : exp) (v : value) :
    state.locals_old st = state.locals st ∧ state.heap_old st = state.heap st →
      eval_exp st env (exp.Old e) v = eval_exp st env e v := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ eq_tac
  \\ gvs [eval_exp_def]
  \\ rpt strip_tac
  \\ gvs [evaluate_exp_def, dafny_evaluate.use_old_def, dafny_evaluate.unuse_old_def, AllCaseEqs]
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs []
  \\ qexistsl_tac [ck1, ck]
  \\ gvs [state_component_equality]
  \\ qexists_tac ({ st with clock := ck })
  \\ gvs [state_component_equality])

/- HOL4: ∀ns vs. LIST_REL (eval_exp st env) (MAP Var ns) vs ⇒ OPT_MMAP (read_local st.locals) ns = SOME vs -/
theorem LIST_REL_eval_exp_MAP_Var (st : state) (env : sem_env) (ns : List mlstring) (vs : List value) :
    LIST_REL (eval_exp st env) (MAP exp.Var ns) vs → OPT_MMAP (read_local (state.locals st)) ns = some vs := by
  hol4 ⟨ns vs⟩ (Induct
  \\ Cases_on vs
  \\ gvs []
  \\ gvs [eval_exp_def, evaluate_exp_def, AllCaseEqs, PULL_EXISTS]
  \\ rpt strip_tac
  \\ res_tac
  \\ gvs [OPT_MMAP_def])

end dafny_eval_rel
