import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.Proofs.DafnyRemoveAssertProofDefs
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluate
import CakeML.Compiler.Dafny.DafnyRemoveAssert
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Basis.Pure.Mlstring
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors dafny_semanticPrimitives dafny_evaluate dafny_remove_assert alist mlstring dafny_ast dafnyProps misc toto mllist alignment arithmetic blast bitstring bag byte combin container list pred_set finite_map rich_list llist option pair sorting relation comparison bit sptree words set_sep indexedLists string machine_ieee integer_word address path res_quan lprefix_lub mergesort
hol4_simps mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def dafnyProps.with_same_locals dafnyProps.with_same_clock dafnyProps.declare_local_clock dafnyProps.restore_caller_clock dafny_ast.member_name_def dafny_ast.get_param_names_def mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def dafny_semanticPrimitives.value_same_type_def dafny_semanticPrimitives.value_has_type_def dafny_semanticPrimitives.lit_to_val_def
set_option hol4.v2 true

namespace dafny_remove_assertProof
set_option autoImplicit false
open HOL
open dafny_ast (exp lhs_exp member_decl member_name program rhs_exp statement type)
open dafny_evaluate (assign_value assign_values evaluate_exp evaluate_exps evaluate_program evaluate_rhs_exp evaluate_rhs_exps evaluate_stmt)
open dafny_remove_assert (remove_assert remove_assert_member remove_assert_stmt)
open dafny_semanticPrimitives (error_result exp_result get_member get_member_aux sem_env state stmt_result stop value)
open mlstring (mlstring)

/- HOL4: get_member_aux name members = NONE ⇒ get_member_aux name (MAP remove_assert_member members) = NONE -/
theorem env_rel_get_member_none_aux (name : mlstring) (members : List member_decl) :
    get_member_aux name members = none → get_member_aux name (MAP remove_assert_member members) = none := by
  hol4 ⟨⟩ (Induct_on members
  >- (simp_ [])
  \\ Cases
  \\ rpt strip_tac
  \\ gvs [get_member_aux_def, remove_assert_member_def])

/- HOL4: env_rel env env' ∧ get_member name env.prog = NONE ⇒ get_member name env'.prog = NONE -/
theorem env_rel_get_member_none (env : sem_env) (env' : sem_env) (name : mlstring) :
    env_rel env env' ∧ get_member name (sem_env.prog env) = none → get_member name (sem_env.prog env') = none := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [env_rel_def]
  \\ namedCases_on (env.prog) ["members"]
  \\ gvs [get_member_def, remove_assert_def]
  \\ drule env_rel_get_member_none_aux
  \\ simp_ [])

/- HOL4: get_member_aux name members = SOME (Method name' ins req ens rds decrs outs mod body) ⇒
  get_member_aux name (MAP remove_assert_member members) = SOME (Method name' ins req ens rds decrs outs mod (remove_assert_stmt body)) -/
theorem env_rel_get_member_method_aux (name : mlstring) (members : List member_decl) (name' : mlstring) (ins : List (mlstring × type)) (req : List exp) (ens : List exp) (rds : List exp) (decrs : List exp) (outs : List (mlstring × type)) (mod : List exp) (body : statement) :
    get_member_aux name members = some (member_decl.Method name' ins req ens rds decrs outs mod body) →
      get_member_aux name (MAP remove_assert_member members) =
        some (member_decl.Method name' ins req ens rds decrs outs mod (remove_assert_stmt body)) := by
  hol4 ⟨⟩ (Induct_on members
  >- (simp_ [get_member_aux_def])
  \\ Cases
  \\ rpt strip_tac
  \\ gvs [get_member_aux_def, remove_assert_member_def]
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: env_rel env env' ∧ get_member name env.prog = SOME (Method name' ins req ens rds decrs outs mod body) ⇒
  get_member name env'.prog = SOME (Method name' ins req ens rds decrs outs mod (remove_assert_stmt body)) -/
theorem env_rel_get_member_method (env : sem_env) (env' : sem_env) (name : mlstring) (name' : mlstring) (ins : List (mlstring × type)) (req : List exp) (ens : List exp) (rds : List exp) (decrs : List exp) (outs : List (mlstring × type)) (mod : List exp) (body : statement) :
    env_rel env env' ∧
        get_member name (sem_env.prog env) = some (member_decl.Method name' ins req ens rds decrs outs mod body) →
      get_member name (sem_env.prog env') =
        some (member_decl.Method name' ins req ens rds decrs outs mod (remove_assert_stmt body)) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [env_rel_def]
  \\ namedCases_on (env.prog) ["members"]
  \\ gvs [get_member_def, remove_assert_def]
  \\ drule env_rel_get_member_method_aux
  \\ simp_ [])

/- HOL4: get_member_aux name members = SOME (Function name' ins res_t req rds decrs body) ⇒
  get_member_aux name (MAP remove_assert_member members) = SOME (Function name' ins res_t req rds decrs body) -/
theorem env_rel_get_member_function_aux (name : mlstring) (members : List member_decl) (name' : mlstring) (ins : List (mlstring × type)) (res_t : type) (req : List exp) (rds : List exp) (decrs : List exp) (body : exp) :
    get_member_aux name members = some (member_decl.Function name' ins res_t req rds decrs body) →
      get_member_aux name (MAP remove_assert_member members) =
        some (member_decl.Function name' ins res_t req rds decrs body) := by
  hol4 ⟨⟩ (Induct_on members
  >- (simp_ [])
  \\ Cases
  \\ rpt strip_tac
  \\ gvs [get_member_aux_def, remove_assert_member_def]
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: env_rel env env' ∧ get_member name env.prog = r ∧ r = SOME (Function name' ins res_t req rds decrs body) ⇒ get_member name env'.prog = r -/
theorem env_rel_get_member_function (env : sem_env) (env' : sem_env) (name : mlstring) (r : Option member_decl) (name' : mlstring) (ins : List (mlstring × type)) (res_t : type) (req : List exp) (rds : List exp) (decrs : List exp) (body : exp) :
    env_rel env env' ∧
        get_member name (sem_env.prog env) = r ∧ r = some (member_decl.Function name' ins res_t req rds decrs body) →
      get_member name (sem_env.prog env') = r := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [env_rel_def]
  \\ namedCases_on (env.prog) ["members"]
  \\ gvs [get_member_def, remove_assert_def]
  \\ drule env_rel_get_member_function_aux
  \\ simp_ [])

/- HOL4: (∀s env' e env. env_rel env env' ⇒ evaluate_exp s env' e = evaluate_exp s env e) ∧
  ∀s env' es env. env_rel env env' ⇒ evaluate_exps s env' es = evaluate_exps s env es -/
theorem env_rel_evaluate_exp :
    (∀ (s : state) (env' : sem_env) (e : exp) (env : sem_env),
        env_rel env env' → evaluate_exp s env' e = evaluate_exp s env e) ∧
      ∀ (s : state) (env' : sem_env) (es : List exp) (env : sem_env),
        env_rel env env' → evaluate_exps s env' es = evaluate_exps s env es := by
  hol4 ⟨⟩ (ho_match_mp_tac evaluate_exp_ind
  \\ rpt strip_tac
  >~ [(Lit)]
  >- (gvs [evaluate_exp_def])
  >~ [(Var)]
  >- (gvs [evaluate_exp_def])
  >~ [(Exp_If)]
  >- (gvs [evaluate_exp_def]
      \\ first_x_assum (also drule (plain disch_then assume_tac))
      \\ simp_ []
      \\ (CASE_TAC
          \\ CASE_TAC
          \\ CASE_TAC)
      \\ simp_ [])
  >~ [(UnOp)]
  >- (gvs [evaluate_exp_def]
      \\ first_x_assum (also drule (plain disch_then assume_tac))
      \\ simp_ [])
  >~ [(BinOp)]
  >- (gvs [evaluate_exp_def]
      \\ first_x_assum (also drule (plain disch_then assume_tac))
      \\ simp_ []
      \\ (CASE_TAC
          \\ CASE_TAC
          \\ CASE_TAC)
      \\ gvs []
      \\ first_x_assum (also drule (plain disch_then assume_tac))
      \\ simp_ [])
  >~ [(ArrLen)]
  >- (gvs [evaluate_exp_def]
      \\ first_x_assum (also drule (plain disch_then assume_tac))
      \\ simp_ [])
  >~ [(ArrSel)]
  >- (gvs [evaluate_exp_def]
      \\ first_x_assum (also drule (plain disch_then assume_tac))
      \\ simp_ []
      \\ (CASE_TAC
          \\ CASE_TAC)
      \\ gvs []
      \\ first_x_assum (also drule (plain disch_then assume_tac))
      \\ simp_ [])
  >~ [(FunCall)]
  >- (gvs [evaluate_exp_def]
      \\ namedCases_on (get_member name env'.prog) ["", "member"]
      \\ simp_ []
      >- (drule env_rel_get_member_none
          \\ disch_then drule
          \\ simp_ [])
      \\ Cases_on member
      \\ simp_ []
      >- (drule env_rel_get_member_method
          \\ disch_then drule
          \\ simp_ [])
      \\ drule env_rel_get_member_function
      \\ simp_ []
      \\ disch_then drule
      \\ strip_tac
      \\ gvs []
      \\ first_x_assum (also drule (plain disch_then assume_tac))
      \\ simp_ []
      \\ (CASE_TAC
          \\ CASE_TAC
          \\ CASE_TAC)
      \\ simp_ []
      \\ CASE_TAC
      \\ gvs []
      \\ first_x_assum (also drule (plain disch_then assume_tac))
      \\ simp_ [])
  >~ [(Forall)]
  >- (first_x_assum (also drule (plain disch_then assume_tac))
      \\ gvs [evaluate_exp_def, eval_forall_def])
  >~ [(exp.Old)]
  >- (first_x_assum (also drule (plain disch_then assume_tac))
      \\ gvs [evaluate_exp_def])
  >~ [(OldHeap)]
  >- (first_x_assum (also drule (plain disch_then assume_tac))
      \\ gvs [evaluate_exp_def])
  >~ [(exp.Prev)]
  >- (first_x_assum (also drule (plain disch_then assume_tac))
      \\ gvs [evaluate_exp_def])
  >~ [(PrevHeap)]
  >- (first_x_assum (also drule (plain disch_then assume_tac))
      \\ gvs [evaluate_exp_def])
  >~ [(SetPrev)]
  >- (first_x_assum (also drule (plain disch_then assume_tac))
      \\ gvs [evaluate_exp_def])
  >~ [(Let)]
  >- (gvs [evaluate_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ CASE_TAC
      \\ gvs []
      \\ first_x_assum (also drule (plain disch_then assume_tac))
      \\ simp_ []
      \\ (CASE_TAC
          \\ CASE_TAC)
      \\ gvs []
      \\ first_x_assum (also drule (plain disch_then assume_tac))
      \\ simp_ [])
  >~ [(ForallHeap)]
  >- (first_x_assum (also drule (plain disch_then assume_tac))
      \\ gvs [evaluate_exp_def]
      \\ (CASE_TAC
          \\ CASE_TAC
          \\ CASE_TAC)
      \\ gvs []
      \\ first_x_assum (also drule (plain disch_then assume_tac))
      \\ simp_ [])
  >~ [(evaluate_exps _ _ [] = _)]
  >- (gvs [evaluate_exp_def])
  >~ [(_ :: _)]
  >- (first_x_assum (also drule (plain disch_then assume_tac))
      \\ gvs [evaluate_exp_def]
      \\ (CASE_TAC
          \\ CASE_TAC)
      \\ gvs []
      \\ first_x_assum (also drule (plain disch_then assume_tac))
      \\ simp_ []))

/- HOL4: env_rel env env' ⇒ evaluate_rhs_exp s env' e = evaluate_rhs_exp s env e -/
theorem env_rel_evaluate_rhs_exp (env : sem_env) (env' : sem_env) (s : state) (e : rhs_exp) :
    env_rel env env' → evaluate_rhs_exp s env' e = evaluate_rhs_exp s env e := by
  hol4 ⟨⟩ (strip_tac
  \\ Cases_on e
  >~ [(ExpRhs)]
  >- (simp_ [evaluate_rhs_exp_def]
      \\ (drule env_rel_evaluate_exp
          \\ disch_then assume_tac)
      \\ simp_ [])
  >~ [(ArrAlloc)]
  >- (simp_ [evaluate_rhs_exp_def]
      \\ CASE_TAC
      \\ (drule env_rel_evaluate_exp
          \\ disch_then assume_tac)
      \\ gvs []))

/- HOL4: ∀s env' es env. env_rel env env' ⇒ evaluate_rhs_exps s env' es = evaluate_rhs_exps s env es -/
theorem env_rel_evaluate_rhs_exps (s : state) (env' : sem_env) (es : List rhs_exp) (env : sem_env) :
    env_rel env env' → evaluate_rhs_exps s env' es = evaluate_rhs_exps s env es := by
  hol4 ⟨s env' es env⟩ (Induct_on es
  >- (simp_ [evaluate_rhs_exps_def])
  \\ rpt strip_tac
  \\ simp_ [evaluate_rhs_exps_def]
  \\ (drule env_rel_evaluate_rhs_exp
      \\ disch_then assume_tac)
  \\ simp_ []
  \\ (CASE_TAC
      \\ CASE_TAC)
  \\ first_x_assum (also drule (plain disch_then assume_tac))
  \\ simp_ [])

/- HOL4: env_rel env env' ⇒ assign_value s env' lhs rhs = assign_value s env lhs rhs -/
theorem env_rel_assign_value (env : sem_env) (env' : sem_env) (s : state) (lhs : lhs_exp) (rhs : value) :
    env_rel env env' → assign_value s env' lhs rhs = assign_value s env lhs rhs := by
  hol4 ⟨⟩ (strip_tac
  \\ Cases_on lhs
  >- (simp_ [assign_value_def])
  \\ simp_ [assign_value_def]
  \\ drule env_rel_evaluate_exp
  \\ disch_then assume_tac
  \\ simp_ [])

/- HOL4: ∀s env' lhss rhss env. env_rel env env' ⇒ assign_values s env' lhss rhss = assign_values s env lhss rhss -/
theorem env_rel_assign_values (s : state) (env' : sem_env) (lhss : List lhs_exp) (rhss : List value) (env : sem_env) :
    env_rel env env' → assign_values s env' lhss rhss = assign_values s env lhss rhss := by
  hol4 ⟨s env' lhss rhss env⟩ (recInduct assign_values_ind
  \\ rpt strip_tac
  \\ gvs [assign_values_def]
  \\ (drule env_rel_assign_value
      \\ disch_then assume_tac)
  \\ gvs []
  \\ (CASE_TAC
      \\ CASE_TAC)
  \\ simp_ [])

/- HOL4: ∀s env stmt s' r.
    evaluate_stmt s env stmt = (s',r) ∧ r ≠ Rstop (Serr Rfail) ∧ r ≠ Rstop (Serr Rtimeout) ⇒
    evaluate_stmt s env (remove_assert_stmt stmt) = (s',r) -/
theorem correct_remove_assert_stmt (s : state) (env : sem_env) (stmt : statement) (s' : state) (r : stmt_result) :
    evaluate_stmt s env stmt = (s', r) ∧
        ¬r = stmt_result.Rstop (stop.Serr error_result.Rfail) ∧ ¬r = stmt_result.Rstop (stop.Serr error_result.Rtimeout) →
      evaluate_stmt s env (remove_assert_stmt stmt) = (s', r) := by
  hol4 ⟨s env stmt s' r⟩ (recInduct evaluate_stmt_ind
  \\ simp_ [remove_assert_stmt_def]
  \\ rpt strip_tac
  >~ [(Assert)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs]
      \\ (rename1 (Rerr err))
      \\ Cases_on err
      \\ gvs [])
  >~ [(Then)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs])
  >~ [(If)]
  >- (gvs [evaluate_stmt_def, oneline do_cond_def, AllCaseEqs])
  >~ [(Dec)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ CASE_TAC
      \\ rpt strip_tac
      \\ gvs [])
  >~ [(While)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      >- (simp_ [])
      \\ simp_ []
      \\ (CASE_TAC
          \\ CASE_TAC)
      \\ CASE_TAC
      >- (simp_ [])
      \\ reverse CASE_TAC
      >- (simp_ [])
      \\ CASE_TAC
      \\ reverse CASE_TAC
      >- (rpt strip_tac
          \\ gvs [])
      \\ strip_tac
      \\ gvs [STOP_def, remove_assert_stmt_def]))

/- HOL4: ∀s env stmt s' r env'.
    evaluate_stmt s env stmt = (s',r) ∧ env_rel env env' ∧ r ≠ Rstop (Serr Rfail) ∧ r ≠ Rstop (Serr Rtimeout) ⇒ evaluate_stmt s env' stmt = (s',r) -/
theorem env_rel_evaluate_stmt (s : state) (env : sem_env) (stmt : statement) (s' : state) (r : stmt_result) (env' : sem_env) :
    evaluate_stmt s env stmt = (s', r) ∧
        env_rel env env' ∧
          ¬r = stmt_result.Rstop (stop.Serr error_result.Rfail) ∧
            ¬r = stmt_result.Rstop (stop.Serr error_result.Rtimeout) →
      evaluate_stmt s env' stmt = (s', r) := by
  hol4 ⟨s env stmt s' r env'⟩ (ho_match_mp_tac evaluate_stmt_ind
  \\ rpt strip_tac
  \\ imp_res_tac env_rel_evaluate_exp
  >~ [(Skip)]
  >- (gvs [evaluate_stmt_def])
  >~ [(Assert)]
  >- (gvs [evaluate_stmt_def])
  >~ [(Then)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs])
  >~ [(If)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs])
  >~ [(Dec)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ CASE_TAC
      \\ rpt strip_tac
      \\ gvs [])
  >~ [(Assign)]
  >- (gvs [evaluate_stmt_def]
      \\ drule env_rel_evaluate_rhs_exps
      \\ disch_then assume_tac
      \\ simp_ []
      \\ (CASE_TAC
          \\ CASE_TAC)
      \\ gvs []
      \\ drule env_rel_assign_values
      \\ disch_then assume_tac
      \\ simp_ [])
  >~ [(While)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs])
  >~ [(Print)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs])
  >~ [(MetCall)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ namedCases_on (get_member name env.prog) ["", "member"]
      \\ simp_ []
      >- (rpt strip_tac
          \\ gvs [])
      \\ reverse (Cases_on member)
      \\ simp_ []
      >- (rpt strip_tac
          \\ gvs [])
      \\ imp_res_tac env_rel_get_member_method
      \\ simp_ []
      \\ namedCases_on (evaluate_exps st₀ env args) ["st₁ res"]
      \\ simp_ []
      \\ namedCases_on (res) ["in_vs", "err"]
      \\ simp_ []
      >- (namedCases_on (dafny_semanticPrimitives.set_up_call st₁ (MAP Prod.fst l) in_vs (MAP Prod.fst l''''')) ["", "st₂"]
          \\ simp_ []
          \\ Cases_on (st₂.clock = 0)
          \\ gvs []
          \\ namedCases_on (evaluate_stmt (dafny_evaluate.dec_clock st₂) env s) ["st₃ r₃"]
          \\ simp_ []
          \\ namedCases_on (r₃) ["", "stp"]
          \\ simp_ []
          >- (rpt strip_tac
              \\ gvs [])
          \\ rpt strip_tac
          \\ hol_have (evaluate_stmt (dafny_evaluate.dec_clock st₂) env' s = (st₃, stmt_result.Rstop stp)) by_
               (first_x_assum irule
                \\ Cases_on stp
                \\ gvs [])
          \\ drule correct_remove_assert_stmt
          \\ imp_res_tac env_rel_assign_values
          \\ Cases_on stp
          \\ gvs [])
      \\ rpt strip_tac
      \\ gvs [])
  >~ [(Return)]
  >- (gvs [evaluate_stmt_def]))

/- HOL4: MAP member_name (MAP remove_assert_member members) = MAP member_name members -/
theorem member_name_remove_assert_member_eq (members : List member_decl) :
    MAP member_name (MAP remove_assert_member members) = MAP member_name members := by
  hol4 ⟨⟩ (Induct_on members
  >- (simp_ [])
  \\ Cases
  \\ gvs [remove_assert_member_def])

/- HOL4: evaluate_program ck prog = (s,Rcont) ⇒ evaluate_program ck (remove_assert prog) = (s,Rcont) -/
theorem correct_remove_assert (ck : Nat) (prog : program) (s : state) :
    evaluate_program ck prog = (s, stmt_result.Rcont) → evaluate_program ck (remove_assert prog) = (s, stmt_result.Rcont) := by
  hol4 ⟨⟩ (hol_have (env_rel (dafny_semanticPrimitives.mk_env prog) (dafny_semanticPrimitives.mk_env (remove_assert prog))) by_ (simp_ [env_rel_def, dafny_semanticPrimitives.mk_env_def])
  \\ namedCases_on (prog) ["members"]
  \\ simp_ [remove_assert_def, evaluate_program_def]
  \\ simp_ [member_name_remove_assert_member_eq]
  \\ CASE_TAC
  \\ simp_ []
  \\ gvs [dafny_semanticPrimitives.mk_env_def]
  \\ strip_tac
  \\ drule env_rel_evaluate_stmt
  \\ disch_then drule
  \\ simp_ [remove_assert_def])

end dafny_remove_assertProof
