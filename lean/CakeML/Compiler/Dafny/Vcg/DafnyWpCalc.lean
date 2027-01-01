import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.Vcg.DafnyWpCalcDefs
import CakeML.Compiler.Dafny.ResultMonad
import CakeML.Compiler.Dafny.DafnyMisc
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.Semantics.DafnyProps
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluate
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluateProps
import CakeML.Compiler.Dafny.Semantics.DafnyEvalRel
import CakeML.Basis.Pure.Mlstring
import CakeML.Hol4.Facts
import CakeML.Hol4.Lists

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors integer result_monad topological_sort dafny_misc dafny_ast dafny_semanticPrimitives dafnyProps dafny_evaluate dafny_evaluateProps dafny_eval_rel mlstring alist misc toto mllist alignment arithmetic blast bitstring bag byte combin container list pred_set finite_map rich_list llist option pair sorting relation comparison bit sptree words set_sep indexedLists string machine_ieee integer_word address path res_quan lprefix_lub mergesort
hol4_simps mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def dafny_eval_rel.eval_true_true dafny_eval_rel.conj_empty dafny_eval_rel.value_same_type_same_value dafnyProps.with_same_locals dafnyProps.with_same_clock dafnyProps.declare_local_clock dafnyProps.restore_caller_clock dafny_semanticPrimitives.value_same_type_def dafny_semanticPrimitives.value_has_type_def dafny_semanticPrimitives.lit_to_val_def dafny_ast.member_name_def dafny_ast.get_param_names_def
set_option hol4.v2 true
set_option hol4.v3 true
attribute [-simp] List.mem_map List.map_inj_left List.map_map

namespace dafny_wp_calc
set_option autoImplicit false
open HOL
open dafny_ast (bin_op exp lhs_exp rhs_exp statement type un_op)
open dafny_eval_rel (CanEval IsBool assi_values conj eval_exp eval_rhs_exps eval_stmt eval_true)
open dafny_evaluate (assign_value assign_values evaluate_exp evaluate_exps evaluate_rhs_exp evaluate_rhs_exps evaluate_stmt)
open dafny_semanticPrimitives (all_values alloc_array declare_local do_cond error_result eval_forall exp_result get_loc heap_inv heap_value index_array pop_locals push_local push_locals read_local restore_caller sem_env set_up_call state stmt_result stop update_array update_local update_local_aux valid_mod value value_has_type value_inv value_same_type)
open list (SHORTLEX)
open mlstring (mlstring)

/- HOL4: state_inv (st with clock := ck) ⇔ state_inv st -/
theorem state_inv_with_clock (ck : Nat) (st : state) : state_inv { st with clock := ck } = state_inv st := by
  hol4 ⟨⟩ (simp_ [state_inv_def])

/- HOL4: ∀ls e ty. get_type ls e = INR ty ⇒ can_get_type e -/
theorem get_type_inr_can_get_type (ls : List (mlstring × type)) (e : exp) (ty : type) :
    get_type ls e = Sum.inr ty → can_get_type e := by
  hol4 ⟨ls e ty⟩ (recInduct get_type_ind
  \\ rpt strip_tac
  \\ gvs [get_type_def, can_get_type_def, oneline bind_def, PULL_EXISTS, AllCaseEqs])

/- HOL4: ∀es ls tys. get_types ls es = INR tys ⇒ EVERY (λe. can_get_type e) es -/
theorem get_types_inr_every_can_get_type (es : List exp) (ls : List (mlstring × type)) (tys : List type) :
    get_types ls es = Sum.inr tys → EVERY (fun e => can_get_type e) es := by
  hol4 ⟨es ls tys⟩ (Induct
  >- (simp_ [get_types_def])
  \\ gvs [get_types_def, result_mmap_def, oneline bind_def, PULL_EXISTS, AllCaseEqs]
  \\ rpt gen_tac
  \\ strip_tac
  \\ drule get_type_inr_can_get_type
  \\ simp_ []
  \\ first_x_assum drule
  \\ simp_ [])

/- HOL4: push_locals s xs with locals := l = s with locals := l -/
theorem push_locals_with_locals (l : List (mlstring × Option value)) (s : state) (xs : List (mlstring × value)) :
    { push_locals s xs with locals := l } = { s with locals := l } := by
  hol4 ⟨⟩ (gvs [push_locals_def])

/- HOL4: LENGTH xs = LENGTH ys ⇒ MAP (λ(var,val). (var,SOME val)) (ZIP (xs,ys)) = ZIP (xs,MAP SOME ys) -/
theorem map_lambda_pair_zip {β α : Type} [Nonempty β] [Nonempty α] (xs : List α) (ys : List β) :
    LENGTH xs = LENGTH ys → MAP (fun (var, val) => (var, some val)) (ZIP (xs, ys)) = ZIP (xs, MAP some ys) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ imp_res_tac ZIP_MAP
  \\ gvs []
  \\ irule MAP_CONG
  \\ simp_ []
  \\ qx_gen_tac xy
  \\ Cases_on xy
  \\ simp_ [])

/- HOL4: LENGTH xs = LENGTH ys ⇒ push_locals s (ZIP (xs,ys)) = s with locals := REVERSE (ZIP (xs,MAP SOME ys)) ++ s.locals -/
theorem push_locals_zip (xs : List mlstring) (ys : List value) (s : state) :
    LENGTH xs = LENGTH ys →
      push_locals s (ZIP (xs, ys)) = { s with locals := APPEND (REVERSE (ZIP (xs, MAP some ys))) (state.locals s) } := by
  hol4 ⟨⟩ (gvs [push_locals_def, map_lambda_pair_zip])

/- HOL4: (∀st env e st' r l2 p2.
     (∀n. n ∈ FST (freevars_aux e) ⇒ ALOOKUP st.locals n = ALOOKUP l2 n) ∧
     (∀n. n ∈ SND (freevars_aux e) ⇒ ALOOKUP st.locals_prev n = ALOOKUP p2 n) ⇒
     evaluate_exp st env e = (st',r) ⇒
     evaluate_exp (st with <|locals := l2; locals_prev := p2|>) env e = (st' with <|locals := l2; locals_prev := p2|>,r)) ∧
  ∀st env es st' r l2 p2.
    EVERY
      (λe.
         (∀n. n ∈ FST (freevars_aux e) ⇒ ALOOKUP st.locals n = ALOOKUP l2 n) ∧
         ∀n. n ∈ SND (freevars_aux e) ⇒ ALOOKUP st.locals_prev n = ALOOKUP p2 n) es ⇒
    evaluate_exps st env es = (st',r) ⇒
    evaluate_exps (st with <|locals := l2; locals_prev := p2|>) env es =
    (st' with <|locals := l2; locals_prev := p2|>,r) -/
theorem evaluate_exp_freevars_aux :
    (∀ (st : state) (env : sem_env) (e : exp) (st' : state) (r : exp_result value)
        (l2 p2 : List (mlstring × Option value)),
        ((∀ (n : mlstring), IN n (Prod.fst (freevars_aux e)) → ALOOKUP (state.locals st) n = ALOOKUP l2 n) ∧
            ∀ (n : mlstring), IN n (Prod.snd (freevars_aux e)) → ALOOKUP (state.locals_prev st) n = ALOOKUP p2 n) →
          evaluate_exp st env e = (st', r) →
            evaluate_exp { st with locals := l2, locals_prev := p2 } env e =
              ({ st' with locals := l2, locals_prev := p2 }, r)) ∧
      ∀ (st : state) (env : sem_env) (es : List exp) (st' : state) (r : exp_result (List value))
        (l2 p2 : List (mlstring × Option value)),
        EVERY
            (fun e =>
              (∀ (n : mlstring), IN n (Prod.fst (freevars_aux e)) → ALOOKUP (state.locals st) n = ALOOKUP l2 n) ∧
                ∀ (n : mlstring), IN n (Prod.snd (freevars_aux e)) → ALOOKUP (state.locals_prev st) n = ALOOKUP p2 n)
            es →
          evaluate_exps st env es = (st', r) →
            evaluate_exps { st with locals := l2, locals_prev := p2 } env es =
              ({ st' with locals := l2, locals_prev := p2 }, r) := by
  hol4 ⟨⟩ (recInduct evaluate_exp_ind
  \\ rpt conj_tac
  \\ rpt gen_tac
  \\ rpt strip_tac
  >~ [(exp.Lit l)]
  >- (gvs [evaluate_exp_def])
  >~ [(exp.Var name)]
  >- (gvs [evaluate_exp_def, read_local_def, freevars_aux, AllCaseEqs])
  >~ [(exp.Exp_If tst thn els)]
  >- (namedCases_on (freevars_aux tst) ["vg sg"]
      \\ namedCases_on (freevars_aux thn) ["v₀ s₀"]
      \\ namedCases_on (freevars_aux els) ["v₁ s₁"]
      \\ gvs [freevars_aux, evaluate_exp_def, IN_UNION]
      \\ namedCases_on (evaluate_exp st₀ env tst) ["st₁ r₁"]
      \\ gvs []
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ first_x_assum (qspecl_then [l2, p2] mp_tac)
      \\ impl_tac
      >- (metis_tac [])
      \\ strip_tac
      \\ gvs []
      \\ namedCases_on (r₁) ["v", "err"]
      \\ gvs []
      \\ namedCases_on (do_cond v thn els) ["", "branch"]
      \\ gvs []
      \\ first_x_assum (qspecl_then [l2, p2] mp_tac)
      \\ impl_tac
      >- (gvs [oneline do_cond_def, AllCaseEqs]
          \\ conj_tac
          \\ rpt strip_tac
          \\ first_x_assum match_mp_tac
          \\ gvs [])
      \\ strip_tac
      \\ gvs [])
  >~ [(exp.UnOp uop e)]
  >- (gvs [freevars_aux, evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₀ env e) ["st₁ r₁"]
      \\ gvs []
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ first_x_assum (qspecl_then [l2, p2] mp_tac)
      \\ impl_tac
      >- (metis_tac [])
      \\ strip_tac
      \\ gvs []
      \\ namedCases_on (r₁) ["v", "err"]
      \\ gvs []
      \\ CASE_TAC
      \\ gvs [])
  >~ [(exp.BinOp bop e₀ e₁)]
  >- (namedCases_on (freevars_aux e₀) ["v₀ s₀"]
   \\ namedCases_on (freevars_aux e₁) ["v₁ s₁"]
   \\ gvs [freevars_aux, evaluate_exp_def]
   \\ namedCases_on (evaluate_exp st₀ env e₀) ["st₁ r₁"]
   \\ gvs []
   \\ imp_res_tac evaluate_exp_with_clock
   \\ gvs []
   \\ first_x_assum (qspecl_then [l2, p2] mp_tac)
   \\ impl_tac
   >- (rw_ [])
   \\ strip_tac
   \\ gvs []
   \\ namedCases_on (r₁) ["v", "err"]
   \\ gvs []
   \\ namedCases_on (dafny_semanticPrimitives.do_sc bop v) ["", "w", ""]
   \\ gvs []
   \\ namedCases_on (evaluate_exp ({ st₀ with clock := ck }) env e₁) ["st₂ r₂"]
   \\ gvs []
   \\ imp_res_tac evaluate_exp_with_clock
   \\ gvs []
   \\ first_x_assum (qspecl_then [l2, p2] mp_tac)
   \\ simp_ []
   \\ strip_tac
   \\ gvs []
   \\ namedCases_on (r₂) ["w", "err"]
   \\ gvs []
   \\ CASE_TAC
   \\ gvs [])
  >~ [(exp.ArrLen e)]
  >- (gvs [freevars_aux, evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₀ env e) ["st₁ r₁"]
      \\ gvs []
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ first_x_assum (qspecl_then [l2, p2] mp_tac)
      \\ impl_tac
      >- (rw_ []
          \\ first_x_assum irule
          \\ simp_ [IN_UNION])
      \\ strip_tac
      \\ gvs []
      \\ namedCases_on (r₁) ["v", "err"]
      \\ gvs []
      \\ CASE_TAC
      \\ gvs [])
  >~ [(exp.Old e)]
  >- (gvs [freevars_aux, evaluate_exp_def, use_old_def, unuse_old_def]
      \\ namedCases_on (evaluate_exp (use_old st) env e) ["st₁ r₁"]
      \\ gvs []
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [use_old_def]
      \\ first_x_assum (qspecl_then [st.locals_old, p2] mp_tac)
      \\ impl_tac
      >- (rw_ []
          \\ first_x_assum irule
          \\ simp_ [IN_UNION])
      \\ strip_tac
      \\ gvs []
      \\ namedCases_on (r₁) ["v", "err"]
      \\ gvs []
      \\ CASE_TAC
      \\ gvs [])
  >~ [(exp.OldHeap e)]
  >- (gvs [freevars_aux, evaluate_exp_def, use_old_heap_def, unuse_old_heap_def]
      \\ namedCases_on (evaluate_exp (use_old_heap st) env e) ["st₁ r₁"]
      \\ gvs []
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [use_old_heap_def]
      \\ first_x_assum (qspecl_then [l2, p2] mp_tac)
      \\ impl_tac
      >- (rw_ []
          \\ first_x_assum irule
          \\ simp_ [IN_UNION])
      \\ strip_tac
      \\ gvs []
      \\ namedCases_on (r₁) ["v", "err"]
      \\ gvs []
      \\ CASE_TAC
      \\ gvs [])
  >~ [(exp.Prev e)]
  >- (namedCases_on (freevars_aux e) ["v s"]
      \\ gvs [freevars_aux, evaluate_exp_def, use_prev_def, unuse_prev_def]
      \\ namedCases_on (evaluate_exp (use_prev st) env e) ["st₁ r₁"]
      \\ gvs []
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [use_prev_def]
      \\ first_x_assum (qspecl_then [p2, p2] mp_tac)
      \\ impl_tac
      >- (rw_ []
          \\ first_x_assum irule
          \\ simp_ [IN_UNION])
      \\ strip_tac
      \\ gvs []
      \\ namedCases_on (r₁) ["v", "err"]
      \\ gvs []
      \\ CASE_TAC
      \\ gvs [])
  >~ [(exp.PrevHeap e)]
  >- (gvs [freevars_aux, evaluate_exp_def, use_prev_heap_def, unuse_prev_heap_def]
      \\ namedCases_on (evaluate_exp (use_prev_heap st) env e) ["st₁ r₁"]
      \\ gvs []
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [use_prev_heap_def]
      \\ first_x_assum (qspecl_then [l2, p2] mp_tac)
      \\ impl_tac
      >- (rw_ []
          \\ first_x_assum irule
          \\ simp_ [IN_UNION])
      \\ strip_tac
      \\ gvs []
      \\ namedCases_on (r₁) ["v", "err"]
      \\ gvs []
      \\ CASE_TAC
      \\ gvs [])
  >~ [(exp.SetPrev e)]
  >- (namedCases_on (freevars_aux e) ["v s"]
      \\ gvs [freevars_aux, evaluate_exp_def, set_prev_def, unset_prev_def]
      \\ namedCases_on (evaluate_exp (set_prev st) env e) ["st₁ r₁"]
      \\ gvs []
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [set_prev_def]
      \\ first_x_assum (qspecl_then [l2, l2] mp_tac)
      \\ impl_tac
      >- (rw_ []
          \\ first_x_assum irule
          \\ simp_ [IN_UNION])
      \\ strip_tac
      \\ gvs []
      \\ namedCases_on (r₁) ["v", "err"]
      \\ gvs []
      \\ CASE_TAC
      \\ gvs [])
  >~ [(exp.ArrSel arr idx)]
  >- (namedCases_on (freevars_aux arr) ["v₀ s₀"]
   \\ namedCases_on (freevars_aux idx) ["v₁ s₁"]
   \\ gvs [freevars_aux, evaluate_exp_def]
   \\ namedCases_on (evaluate_exp st₀ env arr) ["st₁ r₁"]
   \\ gvs []
   \\ imp_res_tac evaluate_exp_with_clock
   \\ gvs []
   \\ first_x_assum (qspecl_then [l2, p2] mp_tac)
   \\ impl_tac
   >- (rw_ [] \\ first_x_assum irule \\ simp_ [IN_UNION])
   \\ strip_tac
   \\ gvs []
   \\ namedCases_on (r₁) ["v", "err"]
   \\ gvs []
   \\ namedCases_on (evaluate_exp ({ st₀ with clock := ck }) env idx) ["st₂ r₂"]
   \\ gvs []
   \\ imp_res_tac evaluate_exp_with_clock
   \\ gvs []
   \\ first_x_assum (qspecl_then [l2, p2] mp_tac)
   \\ simp_ []
   \\ strip_tac
   \\ gvs []
   \\ namedCases_on (r₂) ["w", "err"]
   \\ gvs [index_array_def]
   \\ CASE_TAC
   \\ gvs [])
  >~ [(exp.FunCall name args)]
  >- (gvs [freevars_aux, evaluate_exp_def]
      \\ namedCases_on (dafny_semanticPrimitives.get_member name env.prog) ["", "m"]
      \\ gvs []
      \\ Cases_on m
      \\ gvs []
      \\ namedCases_on (evaluate_exps st₀ env args) ["st₁ r₁"]
      \\ gvs []
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ first_x_assum (qspecl_then [l2, p2] mp_tac)
      \\ simp_ [EVERY_MEM]
      \\ impl_tac
      >- (rw_ []
          \\ conj_tac
          \\ rpt strip_tac
          >- (first_x_assum irule
              \\ qexists_tac (Prod.fst (freevars_aux e'))
              \\ simp_ [MEM_MAP]
              \\ qexistsl_tac [Prod.snd (freevars_aux e'), e']
              \\ simp_ [])
          >- (first_x_assum irule
              \\ qexists_tac (Prod.snd (freevars_aux e'))
              \\ simp_ [MEM_MAP]
              \\ qexistsl_tac [Prod.fst (freevars_aux e'), e']
              \\ simp_ []))
      \\ strip_tac
      \\ gvs []
      \\ namedCases_on (r₁) ["in_vs", "err"]
      \\ gvs [set_up_call_def]
      \\ CASE_TAC
      \\ gvs [restore_caller_def]
      \\ CASE_TAC
      \\ gvs []
      \\ CASE_TAC
      \\ gvs [])
  >~ [(exp.Forall (vn, vt) e)]
  >- (namedCases_on (freevars_aux e) ["v s"]
   \\ gvs [freevars_aux, evaluate_exp_def]
   \\ hol_have (∀ u, Prod.snd (evaluate_exp (push_local ({ st' with locals := l2, locals_prev := p2 }) vn u) env e) = Prod.snd (evaluate_exp (push_local st' vn u) env e)) by_
    (gen_tac
     \\ namedCases_on (evaluate_exp (push_local st' vn u) env e) ["s₁ r₁"]
     \\ last_x_assum (qspecl_then [u, s₁, r₁, (vn, some u) :: l2, p2] mp_tac)
     \\ gvs [push_local_def]
     \\ impl_tac
     >- (rw_ [] \\ gvs [])
     \\ strip_tac
     \\ gvs [])
   \\ gvs [eval_forall_def])
  >~ [(exp.Let vars body)]
  >- (namedCases_on (freevars_aux body) ["vb sb"]
   \\ gvs [evaluate_exp_def, freevars_aux, UNZIP_MAP]
   \\ Cases_on (ALL_DISTINCT (List.map Prod.fst vars))
   \\ gvs []
   \\ namedCases_on (evaluate_exps st env (List.map Prod.snd vars)) ["st₁ r₁"]
   \\ gvs []
   \\ imp_res_tac evaluate_exp_with_clock
   \\ gvs []
   \\ first_x_assum (qspecl_then [l2, p2] mp_tac)
   \\ impl_tac
   >- (simp_ [EVERY_MEM]
    \\ rw_ []
    \\ conj_tac
    \\ rpt strip_tac
    >- (first_x_assum irule
     \\ disj1_tac
     \\ qexists_tac (Prod.fst (freevars_aux e))
     \\ simp_ [MEM_MAP]
     \\ qexistsl_tac [Prod.snd (freevars_aux e), e]
     \\ gvs [MEM_MAP])
    >- (first_x_assum irule
     \\ disj1_tac
     \\ qexists_tac (Prod.snd (freevars_aux e))
     \\ simp_ [MEM_MAP]
     \\ qexistsl_tac [Prod.fst (freevars_aux e), e]
     \\ gvs [MEM_MAP]))
   \\ strip_tac
   \\ gvs []
   \\ namedCases_on (r₁) ["vs", "err"]
   \\ gvs []
   \\ imp_res_tac evaluate_exps_len_eq
   \\ gvs [push_locals_zip]
   \\ namedCases_on (evaluate_exp ({ st with clock := ck, locals := APPEND (REVERSE (ZIP (List.map Prod.fst vars, MAP some vs))) st.locals }) env body) ["st₂ r₂"]
   \\ gvs []
   \\ imp_res_tac evaluate_exp_with_clock
   \\ gvs []
   \\ first_x_assum (qspecl_then [APPEND (REVERSE (ZIP (List.map Prod.fst vars, MAP some vs))) l2, p2] mp_tac)
   \\ impl_tac
   >- (rw_ [ALOOKUP_APPEND]
    \\ namedCases_on (ALOOKUP (REVERSE (ZIP (List.map Prod.fst vars, MAP some vs))) n) ["", "x"]
    \\ gvs []
    \\ first_x_assum irule
    \\ disj2_tac
    \\ gvs [ALOOKUP_NONE, MAP_ZIP, MAP_REVERSE])
   \\ strip_tac
   \\ Cases_on st₂
   \\ gvs [pop_locals_def, safe_drop_def, state_component_equality, List.drop_append, LENGTH_ZIP])
  >~ [[]]
  >- (gvs [evaluate_exp_def])
  >~ [(e :: es)]
  >- (gvs [evaluate_exp_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [])
  >~ [(exp.ForallHeap mods e)]
  >- (namedCases_on (freevars_aux e) ["v s"]
   \\ gvs [freevars_aux, evaluate_exp_def]
   \\ namedCases_on (evaluate_exps st env mods) ["st₁ r₁"]
   \\ gvs []
   \\ imp_res_tac evaluate_exp_with_clock
   \\ gvs []
   \\ first_x_assum (qspecl_then [l2, p2] mp_tac)
   \\ impl_tac
   >- (simp_ [EVERY_MEM]
    \\ rw_ []
    \\ conj_tac
    \\ rpt strip_tac
    >- (first_x_assum irule
     \\ disj1_tac
     \\ qexists_tac (Prod.fst (freevars_aux e'))
     \\ simp_ [MEM_MAP]
     \\ qexistsl_tac [Prod.snd (freevars_aux e'), e']
     \\ gvs [])
    >- (first_x_assum irule
     \\ disj1_tac
     \\ qexists_tac (Prod.snd (freevars_aux e'))
     \\ simp_ [MEM_MAP]
     \\ qexistsl_tac [Prod.fst (freevars_aux e'), e']
     \\ gvs []))
   \\ strip_tac
   \\ gvs []
   \\ namedCases_on (r₁) ["vs", "err"]
   \\ gvs []
   \\ namedCases_on (dafny_semanticPrimitives.get_locs vs) ["", "locs"]
   \\ gvs []
   \\ hol_have (∀ hs, Prod.snd (evaluate_exp ({ st with clock := ck, locals := l2, heap := hs, locals_prev := p2 }) env e) = Prod.snd (evaluate_exp ({ st with clock := ck, heap := hs }) env e)) by_
    (gen_tac
     \\ namedCases_on (evaluate_exp ({ st with clock := ck, heap := hs }) env e) ["s₁ r₂"]
     \\ last_x_assum (qspecl_then [hs, s₁, r₂, l2, p2] mp_tac)
     \\ gvs []
     \\ impl_tac
     >- (rw_ [] \\ gvs [])
     \\ strip_tac
     \\ gvs [])
   \\ gvs [eval_forall_def]))

/- HOL4: ∀st env e st' r l2 p2.
    (∀n. n ∈ freevars e ⇒ ALOOKUP st.locals n = ALOOKUP l2 n) ∧ evaluate_exp st env e = (st',r) ⇒
    evaluate_exp (st with locals := l2) env e = (st' with locals := l2,r) -/
theorem evaluate_exp_freevars {α : Type} [Nonempty α] (st : state) (env : sem_env) (e : exp) (st' : state) (r : exp_result value) (l2 : List (mlstring × Option value)) (p2 : α) :
    (∀ (n : mlstring), IN n (freevars e) → ALOOKUP (state.locals st) n = ALOOKUP l2 n) ∧
        evaluate_exp st env e = (st', r) →
      evaluate_exp { st with locals := l2 } env e = ({ st' with locals := l2 }, r) := by
  hol4 ⟨⟩ (rw_ []
  \\ imp_res_tac evaluate_exp_with_clock
  \\ mp_tac evaluate_exp_freevars_aux
  \\ strip_tac
  \\ first_x_assum (qspecl_then [st, env, e, st', r, l2, st.locals_prev] mp_tac)
  \\ Cases_on st
  \\ gvs [freevars_def])

/- HOL4: ∀st env es st' r l2 p2.
    EVERY (λe. ∀n. n ∈ freevars e ⇒ ALOOKUP st.locals n = ALOOKUP l2 n) es ∧ evaluate_exps st env es = (st',r) ⇒
    evaluate_exps (st with locals := l2) env es = (st' with locals := l2,r) -/
theorem evaluate_exps_freevars {α : Type} [Nonempty α] (st : state) (env : sem_env) (es : List exp) (st' : state) (r : exp_result (List value)) (l2 : List (mlstring × Option value)) (p2 : α) :
    EVERY (fun e => ∀ (n : mlstring), IN n (freevars e) → ALOOKUP (state.locals st) n = ALOOKUP l2 n) es ∧
        evaluate_exps st env es = (st', r) →
      evaluate_exps { st with locals := l2 } env es = ({ st' with locals := l2 }, r) := by
  hol4 ⟨⟩ (rw_ []
  \\ imp_res_tac evaluate_exp_with_clock
  \\ mp_tac evaluate_exp_freevars_aux
  \\ strip_tac
  \\ first_x_assum (qspecl_then [st, env, es, st', r, l2, st.locals_prev] mp_tac)
  \\ Cases_on st
  \\ gvs [freevars_def])

/- HOL4: (∀n. n ∈ freevars e ⇒ ALOOKUP l1 n = ALOOKUP l2 n) ⇒ eval_exp (st with locals := l1) env e v ⇒ eval_exp (st with locals := l2) env e v -/
theorem eval_exp_freevars_lemma (e : exp) (l1 : List (mlstring × Option value)) (l2 : List (mlstring × Option value)) (st : state) (env : sem_env) (v : value) :
    (∀ (n : mlstring), IN n (freevars e) → ALOOKUP l1 n = ALOOKUP l2 n) →
      eval_exp { st with locals := l1 } env e v → eval_exp { st with locals := l2 } env e v := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [eval_exp_def]
  \\ mp_tac_spec evaluate_exp_freevars [{ st with locals := l1, clock := ck1 }, env, e, { st with locals := l1, clock := ck2 }, Rval v, l2] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ qexists_tac ck1
  \\ qexists_tac ck2
  \\ simp_ [])

/- HOL4: (∀n. n ∈ freevars e ⇒ ALOOKUP l1 n = ALOOKUP l2 n) ⇒
  (eval_exp (st with locals := l1) env e v ⇔ eval_exp (st with locals := l2) env e v) -/
theorem eval_exp_freevars (e : exp) (l1 : List (mlstring × Option value)) (l2 : List (mlstring × Option value)) (st : state) (env : sem_env) (v : value) :
    (∀ (n : mlstring), IN n (freevars e) → ALOOKUP l1 n = ALOOKUP l2 n) →
      eval_exp { st with locals := l1 } env e v = eval_exp { st with locals := l2 } env e v := by
  hol4 ⟨⟩ (strip_tac
  \\ eq_tac
  \\ metis_tac [eval_exp_freevars_lemma])

/- HOL4: helper -/
theorem WF_SHORTLEX {α : Type} (R : α → α → Prop) : WF R → WF (list.SHORTLEX R) := by
  intro h
  have : ∀ n (l : List α), l.length = n → Acc (list.SHORTLEX R) l := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l hl; cases l with
      | nil => exact .intro _ fun y r => by cases y <;> simp [list.SHORTLEX] at r
      | cons a t =>
        have ht := ih t.length (by simp at hl; omega) t rfl
        simp only [List.length_cons] at hl
        induction Hol4Facts.Hol4Lists_acc h a generalizing t with
        | intro a _ iha => induction ht with
          | intro t _ iht =>
            refine .intro _ fun y r => ?_
            cases y with
            | nil => exact ih 0 (by omega) _ rfl
            | cons b u =>
              simp only [list.SHORTLEX] at r
              split at r
              · exact ih (u.length + 1) (by simp only [LENGTH, List.length_cons] at *; omega) _ rfl
              · split at r <;> try exact r.elim
                rename_i e
                split at r
                · rename_i q; exact iha b q u (by simp only [LENGTH] at *; omega) (ih u.length (by simp only [LENGTH] at *; omega) u rfl)
                · split at r <;> try exact r.elim
                  rename_i e'; subst e'; exact iht u r (by simp only [LENGTH] at *; omega)
  exact Hol4Facts.Hol4Lists_wf fun l => this _ l rfl

/- HOL4: WF ($< LEX SHORTLEX opt_lt) -/
theorem WF_lemma :
    WF (LEX LT.lt (SHORTLEX opt_lt) : Nat × List (Option Nat) → Nat × List (Option Nat) → Prop) := by
  hol4 ⟨⟩ (irule WF_LEX
  \\ rpt conj_tac
  >- simp_ [prim_rec.WF_LESS]
  \\ irule WF_SHORTLEX
  \\ rewrite_tac [relation.WF_EQ_INDUCTION_THM]
  \\ rw_ []
  \\ Cases_on x
  >- (pop_assum irule
      \\ Cases
      \\ gvs [opt_lt_def])
  \\ (rename1 (some n))
  \\ completeInduct_on (n)
  \\ rw_ []
  \\ last_x_assum irule
  \\ Cases
  \\ gvs [opt_lt_def])

/- HOL4: ∀P. (∀x. (∀y. ($< LEX SHORTLEX opt_lt) y x ⇒ P y) ⇒ P x) ⇒ ∀x. P x -/
theorem WF_ind (P : Nat × List (Option Nat) → Prop) :
    (∀ (x : Nat × List (Option Nat)), (∀ (y : Nat × List (Option Nat)), LEX LT.lt (SHORTLEX opt_lt) y x → P y) → P x) →
      ∀ (x : Nat × List (Option Nat)), P x := by
  hol4 ⟨⟩ (mp_tac WF_lemma
  \\ rewrite_tac [WF_EQ_INDUCTION_THM]
  \\ disch_then (qspecl_then [P] mp_tac)
  \\ simp_ [])

/- HOL4: conditions_hold st env [False] ⇔ F -/
theorem False_thm (st : state) (env : sem_env) :
    conditions_hold st env [exp.Lit (dafny_ast.lit.BoolL False)] = False := by
  hol4 ⟨⟩ (simp_ [conditions_hold_def, eval_true_def, evaluate_exp_def, eval_exp_def])
attribute [hol_ss] False_thm

/- HOL4: conditions_hold st env (e::es) ⇔ eval_true st env e ∧ conditions_hold st env es -/
theorem conditions_hold_cons (st : state) (env : sem_env) (e : exp) (es : List exp) :
    conditions_hold st env (e :: es) = (eval_true st env e ∧ conditions_hold st env es) := by
  hol4 ⟨⟩ (gvs [conditions_hold_def])

/- HOL4: ∀es st st₁ env.
    st₁.locals_old = st.locals_old ∧ st₁.heap_old = st.heap_old ∧ st₁.locals_prev = st.locals_prev ∧ st₁.heap_prev = st.heap_prev ⇒
    eval_decreases st₁ env (MAP Old es) = eval_decreases st env (MAP Old es) -/
theorem eval_decreases_old_eq (es : List exp) (st : state) (st₁ : state) (env : sem_env) :
    state.locals_old st₁ = state.locals_old st ∧
        state.heap_old st₁ = state.heap_old st ∧
          state.locals_prev st₁ = state.locals_prev st ∧ state.heap_prev st₁ = state.heap_prev st →
      eval_decreases st₁ env (MAP exp.Old es) = eval_decreases st env (MAP exp.Old es) := by
  hol4 ⟨es st st₁ env⟩ (Induct
  >- (simp_ [eval_decreases_def])
  \\ rpt gen_tac
  \\ strip_tac
  \\ last_x_assum drule_all
  \\ disch_then (qspecl_then [env] assume_tac)
  \\ fs [eval_decreases_def]
  \\ simp_ [evaluate_exp_num_def]
  \\ simp_ [evaluate_exp_total_def]
  \\ imp_res_tac eval_exp_old_eq_2
  \\ gvs [])

/- HOL4: push_local (s with <|locals_prev := l; heap_prev := h|>) vn v = push_local s vn v with <|locals_prev := l; heap_prev := h|> -/
theorem push_local_with_prev (l : List (mlstring × Option value)) (h : List heap_value) (s : state) (vn : mlstring) (v : value) :
    push_local { s with locals_prev := l, heap_prev := h } vn v =
      { push_local s vn v with locals_prev := l, heap_prev := h } := by
  hol4 ⟨⟩ (gvs [push_local_def])

/- HOL4: push_locals (s with <|locals_prev := l; heap_prev := h|>) binds = push_locals s binds with <|locals_prev := l; heap_prev := h|> -/
theorem push_locals_with_prev (l : List (mlstring × Option value)) (h : List heap_value) (s : state) (binds : List (mlstring × value)) :
    push_locals { s with locals_prev := l, heap_prev := h } binds =
      { push_locals s binds with locals_prev := l, heap_prev := h } := by
  hol4 ⟨⟩ (gvs [push_locals_def])

/- HOL4: helper -/
theorem EVERY_MEM_MONO {α : Type} (P Q : α → Prop) (l : List α) : (∀ x, MEM x l ∧ P x → Q x) ∧ EVERY P l → EVERY Q l := by
  hol4 ⟨⟩ (rw_ [EVERY_MEM]
  \\ first_x_assum irule
  \\ gvs [])

/- HOL4: ∀b e. ¬b ∧ no_Prev b e ⇒ no_Prev T e -/
theorem no_Prev_b_mono (b : Prop) (e : exp) : ¬b ∧ no_Prev b e → no_Prev True e := by
  hol4 ⟨⟩ (recInduct no_Prev_ind
  \\ rw_ [no_Prev_def]
  \\ gvs []
  \\ irule EVERY_MEM_MONO
  \\ first_x_assum irule_at
  \\ rw_ [])

/- HOL4: no_Prev F e ⇒ no_Prev T e -/
theorem no_Prev_b_mono_2 (e : exp) : no_Prev False e → no_Prev True e := by
  hol4 ⟨⟩ (metis_tac [no_Prev_b_mono])

/- HOL4: (∀s env e s' r h l.
     evaluate_exp s env e = (s',r) ∧ no_Prev b e ⇒
     evaluate_exp (s with <|heap_prev := h; locals_prev := l|>) env e = (s' with <|heap_prev := h; locals_prev := l|>,r)) ∧
  ∀s env es s' r h l.
    evaluate_exps s env es = (s',r) ∧ EVERY (λe. no_Prev b e) es ⇒
    evaluate_exps (s with <|heap_prev := h; locals_prev := l|>) env es =
    (s' with <|heap_prev := h; locals_prev := l|>,r) -/
theorem evaluate_exp_no_Prev (b : Prop) :
    (∀ (s : state) (env : sem_env) (e : exp) (s' : state) (r : exp_result value) (h : List heap_value)
        (l : List (mlstring × Option value)),
        evaluate_exp s env e = (s', r) ∧ no_Prev b e →
          evaluate_exp { s with locals_prev := l, heap_prev := h } env e =
            ({ s' with locals_prev := l, heap_prev := h }, r)) ∧
      ∀ (s : state) (env : sem_env) (es : List exp) (s' : state) (r : exp_result (List value)) (h : List heap_value)
        (l : List (mlstring × Option value)),
        evaluate_exps s env es = (s', r) ∧ EVERY (fun e => no_Prev b e) es →
          evaluate_exps { s with locals_prev := l, heap_prev := h } env es =
            ({ s' with locals_prev := l, heap_prev := h }, r) := by
  hol4 ⟨⟩ (recInduct evaluate_exp_ind
  \\ rpt conj_tac
  \\ rpt gen_tac
  >~ [(exp.Forall (vn, vt) e)]
  >- (disch_then strip_assume_tac
   \\ qx_gen_tac s'
   \\ qx_gen_tac r
   \\ qx_gen_tac h
   \\ qx_gen_tac l
   \\ rpt (disch_then strip_assume_tac)
   \\ hol_have (∀ u, Prod.snd (evaluate_exp ({ push_local st vn u with locals_prev := l, heap_prev := h }) env e) = Prod.snd (evaluate_exp (push_local st vn u) env e)) by_
    (gen_tac
     \\ namedCases_on (evaluate_exp (push_local st vn u) env e) ["s₁ r₁"]
     \\ last_x_assum drule
     \\ gvs [no_Prev_def])
   \\ gvs [evaluate_exp_def, eval_forall_def, push_local_with_prev, no_Prev_def])
  >~ [(exp.ForallHeap mods e)]
  >- (disch_then strip_assume_tac
   \\ qx_gen_tac s'
   \\ qx_gen_tac r
   \\ qx_gen_tac h
   \\ qx_gen_tac l
   \\ rpt (disch_then strip_assume_tac)
   \\ gvs [evaluate_exp_def, no_Prev_def]
   \\ namedCases_on (evaluate_exps st env mods) ["s₁ r₁"]
   \\ gvs []
   \\ namedCases_on (r₁) ["vs", "err"]
   \\ gvs []
   \\ namedCases_on (dafny_semanticPrimitives.get_locs vs) ["", "locs"]
   \\ gvs []
   \\ hol_have (∀ hs, Prod.snd (evaluate_exp ({ s₁ with heap := hs, locals_prev := l, heap_prev := h }) env e) = Prod.snd (evaluate_exp ({ s₁ with heap := hs }) env e)) by_
    (gen_tac
     \\ namedCases_on (evaluate_exp ({ s₁ with heap := hs }) env e) ["s₂ r₂"]
     \\ last_x_assum drule
     \\ gvs [])
   \\ gvs [eval_forall_def])
  >~ [(exp.Let vars body)]
  >- (disch_then strip_assume_tac
      \\ qx_gen_tac s'
      \\ qx_gen_tac r
      \\ qx_gen_tac h
      \\ qx_gen_tac l
      \\ rpt (disch_then strip_assume_tac)
      \\ gvs [evaluate_exp_def, UNZIP_MAP, no_Prev_def]
      \\ Cases_on (ALL_DISTINCT (List.map Prod.fst vars))
      \\ gvs []
      \\ namedCases_on (evaluate_exps st env (List.map Prod.snd vars)) ["s₁ r₁"]
      \\ gvs []
      \\ namedCases_on (r₁) ["vs", "err"]
      \\ gvs []
      \\ namedCases_on (evaluate_exp (push_locals s₁ (ZIP (List.map Prod.fst vars, vs))) env body) ["s₂ r₂"]
      \\ gvs [push_locals_with_prev, pop_locals_def, AllCaseEqs])
  >~ [(exp.Exp_If tst thn els)]
  >- (disch_then strip_assume_tac
      \\ qx_gen_tac s'
      \\ qx_gen_tac r
      \\ qx_gen_tac h
      \\ qx_gen_tac l
      \\ disch_then strip_assume_tac
      \\ gvs [no_Prev_def, evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₀ env tst) ["st₁ r₁"]
      \\ first_x_assum (qspecl_then [st₁, r₁, h, l] assume_tac)
      \\ namedCases_on (r₁) ["v", "err"]
      \\ gvs []
      \\ namedCases_on (do_cond v thn els) ["", "branch"]
      \\ gvs []
      \\ first_x_assum (qspecl_then [h, l] mp_tac)
      \\ impl_tac
      >- (gvs [oneline do_cond_def, AllCaseEqs])
      \\ simp_ [])
  >~ [(exp.BinOp bop e₀ e₁)]
  >- (disch_then strip_assume_tac
      \\ qx_gen_tac s'
      \\ qx_gen_tac r
      \\ qx_gen_tac h
      \\ qx_gen_tac l
      \\ disch_then strip_assume_tac
      \\ gvs [no_Prev_def, evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₀ env e₀) ["st₁ r₁"]
      \\ first_x_assum (qspecl_then [st₁, r₁, h, l] assume_tac)
      \\ namedCases_on (r₁) ["v", "err"]
      \\ gvs []
      \\ namedCases_on (dafny_semanticPrimitives.do_sc bop v) ["", "w", ""]
      \\ gvs []
      \\ namedCases_on (evaluate_exp st₁ env e₁) ["st₂ r₂"]
      \\ first_x_assum (qspecl_then [st₂, r₂, h, l] assume_tac)
      \\ namedCases_on (r₂) ["w", "err"]
      \\ gvs []
      \\ CASE_TAC
      \\ gvs [])
  >~ [(exp.ArrSel arr idx)]
  >- (disch_then strip_assume_tac
      \\ qx_gen_tac s'
      \\ qx_gen_tac r
      \\ qx_gen_tac h
      \\ qx_gen_tac l
      \\ disch_then strip_assume_tac
      \\ gvs [no_Prev_def]
      \\ namedCases_on (evaluate_exp st₀ env arr) ["st₁ r₁"]
      \\ first_x_assum (qspecl_then [st₁, r₁, h, l] assume_tac)
      \\ namedCases_on (r₁) ["a", "err"]
      \\ gvs [evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₁ env idx) ["st₂ r₂"]
      \\ first_x_assum (qspecl_then [st₂, r₂, h, l] assume_tac)
      \\ namedCases_on (r₂) ["i", "err"]
      \\ gvs [index_array_def, AllCaseEqs])
  >~ [(exp.FunCall name args)]
  >- (rpt (disch_then strip_assume_tac)
      \\ rpt gen_tac
      \\ rpt (disch_then strip_assume_tac)
      \\ gvs [evaluate_exp_def, no_Prev_def, set_up_call_def, restore_caller_def, AllCaseEqs]
      \\ gvs [state_component_equality])
  \\ rpt (disch_then strip_assume_tac)
  \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  \\ gvs [evaluate_exp_def, no_Prev_def, do_cond_def, index_array_def, read_local_def, use_old_def, unuse_old_def, use_old_heap_def, unuse_old_heap_def, use_prev_def, unuse_prev_def, use_prev_heap_def, unuse_prev_heap_def, set_prev_def, unset_prev_def, AllCaseEqs])

/- HOL4: eval_exp st env e v ∧ no_Prev b e ⇒ ∀lp hp. eval_exp (st with <|locals_prev := lp; heap_prev := hp|>) env e v -/
theorem eval_exp_no_Prev (st : state) (env : sem_env) (e : exp) (v : value) (b : Prop) :
    eval_exp st env e v ∧ no_Prev b e →
      ∀ (lp : List (mlstring × Option value)) (hp : List heap_value),
        eval_exp { st with locals_prev := lp, heap_prev := hp } env e v := by
  hol4 ⟨⟩ (simp_ [eval_exp_def]
  \\ rpt strip_tac
  \\ drule_all evaluate_exp_no_Prev
  \\ gvs []
  \\ disch_then irule_at)

/- HOL4: ∀lp hp. eval_exp (st with <|locals_prev := lp; heap_prev := hp|>) env e v ∧ no_Prev b e ⇒ eval_exp st env e v -/
theorem eval_exp_no_Prev_alt (st : state) (env : sem_env) (e : exp) (v : value) (b : Prop) (lp : List (mlstring × Option value)) (hp : List heap_value) :
    eval_exp { st with locals_prev := lp, heap_prev := hp } env e v ∧ no_Prev b e → eval_exp st env e v := by
  hol4 ⟨lp hp⟩ (rw_ []
  \\ drule_all eval_exp_no_Prev
  \\ simp_ []
  \\ disch_then (qspecl_then [st.locals_prev, st.heap_prev] mp_tac)
  \\ match_mp_tac EQ_IMPLIES
  \\ rpt AP_THM_TAC
  \\ AP_TERM_TAC
  \\ fs [state_component_equality])

/- HOL4: no_Prev b e ⇒ (eval_exp st env e v ⇔ eval_exp (st with <|locals_prev := lp; heap_prev := hp|>) env e v) -/
theorem eval_exp_no_Prev_eq (b : Prop) (e : exp) (st : state) (env : sem_env) (v : value) (lp : List (mlstring × Option value)) (hp : List heap_value) :
    no_Prev b e → eval_exp st env e v = eval_exp { st with locals_prev := lp, heap_prev := hp } env e v := by
  hol4 ⟨⟩ (rw_ []
  \\ eq_tac
  >- metis_tac [eval_exp_no_Prev]
  \\ rw_ []
  \\ drule_all eval_exp_no_Prev_alt
  \\ fs [])

/- HOL4: st₁.locals_old = st.locals_old ∧ st₁.heap_old = st.heap_old ∧ no_Prev b e ∧ eval_exp st₁ env (Old e) v ⇒ eval_exp st env (Old e) v -/
theorem eval_exp_old_eq_no_Prev_imp (st₁ : state) (st : state) (b : Prop) (e : exp) (env : sem_env) (v : value) :
    state.locals_old st₁ = state.locals_old st ∧
        state.heap_old st₁ = state.heap_old st ∧ no_Prev b e ∧ eval_exp st₁ env (exp.Old e) v →
      eval_exp st env (exp.Old e) v := by
  hol4 ⟨⟩ (strip_tac
  \\ drule eval_exp_no_Prev
  \\ simp_ [no_Prev_def]
  \\ disch_then drule
  \\ disch_then (qspecl_then [st.locals_prev, st.heap_prev] assume_tac)
  \\ gvs [eval_exp_def]
  \\ drule evaluate_exp_old_Rval_eq
  \\ gvs []
  \\ disch_then (qspecl_then [st] mp_tac)
  \\ simp_ []
  \\ disch_then (choose ck (choose st' assume_tac))
  \\ qexists_tac (ck)
  \\ gvs []
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs [state_component_equality])

/- HOL4: st₁.locals_old = st.locals_old ∧ st₁.heap_old = st.heap_old ∧ no_Prev b e ⇒
  (eval_exp st₁ env (Old e) v ⇔ eval_exp st env (Old e) v) -/
theorem eval_exp_old_eq_no_Prev (st₁ : state) (st : state) (b : Prop) (e : exp) (env : sem_env) (v : value) :
    state.locals_old st₁ = state.locals_old st ∧ state.heap_old st₁ = state.heap_old st ∧ no_Prev b e →
      eval_exp st₁ env (exp.Old e) v = eval_exp st env (exp.Old e) v := by
  hol4 ⟨⟩ (metis_tac [eval_exp_old_eq_no_Prev_imp])

/- HOL4: ∀es st st₁ env.
    st₁.locals_old = st.locals_old ∧ st₁.heap_old = st.heap_old ∧ EVERY (no_Prev b) es ⇒
    eval_decreases st₁ env (MAP Old es) = eval_decreases st env (MAP Old es) -/
theorem eval_decreases_old_eq_no_Prev (b : Prop) (es : List exp) (st : state) (st₁ : state) (env : sem_env) :
    state.locals_old st₁ = state.locals_old st ∧ state.heap_old st₁ = state.heap_old st ∧ EVERY (no_Prev b) es →
      eval_decreases st₁ env (MAP exp.Old es) = eval_decreases st env (MAP exp.Old es) := by
  hol4 ⟨es st st₁ env⟩ (Induct
  >- (simp_ [eval_decreases_def])
  \\ rpt gen_tac
  \\ strip_tac
  \\ fs []
  \\ first_x_assum drule_all
  \\ disch_then (qspecl_then [env] assume_tac)
  \\ fs [eval_decreases_def]
  \\ simp_ [evaluate_exp_num_def]
  \\ simp_ [evaluate_exp_total_def]
  \\ drule_all eval_exp_old_eq_no_Prev
  \\ gvs [])

/- HOL4: eval_stmt st env stmt st₁ Rcont ⇒ eval_measure st₁ env (wrap_old decs) = eval_measure st env (wrap_old decs) -/
theorem Rcont_eval_measure (st : state) (env : sem_env) (stmt : statement) (st₁ : state) (decs : Nat × List exp) :
    eval_stmt st env stmt st₁ stmt_result.Rcont →
      eval_measure st₁ env (wrap_old decs) = eval_measure st env (wrap_old decs) := by
  hol4 ⟨⟩ (strip_tac
  \\ imp_res_tac eval_stmt_const
  \\ namedCases_on (decs) ["rank es"]
  \\ simp_ [wrap_old_def, eval_measure_def]
  \\ dep_rewrite [eval_decreases_old_eq]
  \\ simp_ [])

/- HOL4: conditions_hold st env [IsBool a; imp a b; imp (not a) c] ⇒
  conditions_hold st env [a] ∧ conditions_hold st env [b] ∨ conditions_hold st env [not a] ∧ conditions_hold st env [c] -/
theorem conditions_hold_imp_case_split (st : state) (env : sem_env) (a : exp) (b : exp) (c : exp) :
    conditions_hold st env [IsBool a, exp.BinOp bin_op.Imp a b, exp.BinOp bin_op.Imp (exp.UnOp un_op.Not a) c] →
      conditions_hold st env [a] ∧ conditions_hold st env [b] ∨
        conditions_hold st env [exp.UnOp un_op.Not a] ∧ conditions_hold st env [c] := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [conditions_hold_def]
  \\ imp_res_tac eval_true_imp
  \\ imp_res_tac eval_true_isbool_cases
  \\ gvs [])

/- HOL4: conditions_hold st env [conj xs] ⇔ conditions_hold st env xs -/
theorem conditions_hold_sing_conj (st : state) (env : sem_env) (xs : List exp) :
    conditions_hold st env [conj xs] = conditions_hold st env xs := by
  hol4 ⟨⟩ (Induct_on xs
  \\ gvs [conditions_hold_def]
  \\ qx_gen_tac x
  \\ rewrite_tac [eval_true_cons]
  \\ simp_ [])
attribute [hol_ss] conditions_hold_sing_conj

/- HOL4: ¬eval_true st env False -/
theorem eval_true_False (st : state) (env : sem_env) :
    ¬eval_true st env (exp.Lit (dafny_ast.lit.BoolL False)) := by
  hol4 ⟨⟩ (simp_ [eval_true_def, eval_exp_def, evaluate_exp_def])
attribute [hol_ss] eval_true_False

/- HOL4: eval_true st env (int_le (int_lit 0) x) ⇒ ∃n. eval_exp st env x (IntV (&n)) -/
theorem eval_true_le_0 (st : state) (env : sem_env) (x : exp) :
    eval_true st env (exp.BinOp bin_op.Le (exp.Lit (dafny_ast.lit.IntL (int_of_num 0))) x) →
      ∃ n, eval_exp st env x (value.IntV (int_of_num n)) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [eval_true_def, eval_exp_def, evaluate_exp_def, do_sc_def, do_bop_def, AllCaseEqs]
  \\ (rename1 (0 ≤ i))
  \\ qexists_tac (Num i)
  \\ hol_have (int_of_num (Num i) = i) by_ (simp_ [INT_OF_NUM])
  \\ simp_ []
  \\ first_x_assum irule_at)

/- HOL4: helper (some_intro, for a unique witness) -/
theorem option_some_unique {α : Type} (P : α → Prop) (x : α) : (∀ y, P y → y = x) ∧ P x → option_some P = some x := by
  intro ⟨h, hx⟩
  have k : ∃ y, P y := ⟨x, hx⟩
  rw [option_some, dif_pos k]
  exact congrArg some (h _ (@Classical.epsilon_spec_aux α ⟨x⟩ P k))

/- HOL4: helper (integer$NUM_OF_INT) -/
theorem NUM_OF_INT (n : Nat) : Num (int_of_num n) = n :=
  Int.ofNat.inj (Eq.mpr (Hol4Facts.INT_OF_NUM n) (Int.natCast_nonneg n))

/- HOL4: eval_exp st env x (IntV (&n)) ⇒ evaluate_exp_num st env x = SOME n -/
theorem IMP_evaluate_exp_num (st : state) (env : sem_env) (x : exp) (n : Nat) :
    eval_exp st env x (value.IntV (int_of_num n)) → evaluate_exp_num st env x = some n := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ [evaluate_exp_num_def, evaluate_exp_total_def]
  \\ hol_have (option_some (fun v => eval_exp st env x v) = some (value.IntV (int_of_num n))) by_
       (irule option_some_unique
        >- (gen_tac
            \\ gvs [eval_exp_def, PULL_EXISTS]
            \\ (qx_gen_tac ck
                \\ qx_gen_tac ck₁)
            \\ rpt strip_tac
            \\ with_thm evaluate_exp_add_to_clock rev_dxrule
            \\ simp_ []
            \\ disch_then (qspecl_then [ck] assume_tac)
            \\ with_thm evaluate_exp_add_to_clock rev_dxrule
            \\ simp_ []
            \\ disch_then (qspecl_then [ck1] assume_tac)
            \\ gvs [])
        \\ simp_ [])
  \\ simp_ [NUM_OF_INT])

/- HOL4: do_cond v thn els = SOME branch ⇒ v = BoolV T ∧ branch = thn ∨ v = BoolV F ∧ branch = els -/
theorem do_cond_some_cases {α : Type} [Nonempty α] (v : value) (thn : α) (els : α) (branch : α) :
    do_cond v thn els = some branch → v = value.BoolV True ∧ branch = thn ∨ v = value.BoolV False ∧ branch = els := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [oneline do_cond_def, AllCaseEqs])

/- HOL4: eval_true st env (If b x y) ⇒ eval_true st env (imp b x) ∧ eval_true st env (imp (not b) y) -/
theorem eval_true_If_IMP (st : state) (env : sem_env) (b : exp) (x : exp) (y : exp) :
    eval_true st env (exp.Exp_If b x y) →
      eval_true st env (exp.BinOp bin_op.Imp b x) ∧ eval_true st env (exp.BinOp bin_op.Imp (exp.UnOp un_op.Not b) y) := by
  hol4 ⟨⟩ (simp_ [eval_true_def, eval_exp_def, PULL_EXISTS]
  \\ (qx_gen_tac ck
      \\ qx_gen_tac ck₁)
  \\ strip_tac
  \\ simp_ [exists_and_left, exists_and_right]
  \\ conj_tac
  \\ qexists_tac ck
  \\ gvs [evaluate_exp_def]
  \\ namedCases_on (evaluate_exp { st with clock := ck } env b) ["st₁ r₁"]
  \\ fs []
  \\ namedCases_on (r₁) ["v", "err"]
  \\ fs []
  \\ namedCases_on (do_cond v x y) ["", "branch"]
  \\ fs []
  \\ drule evaluate_exp_with_clock
  \\ strip_tac
  \\ gvs []
  \\ imp_res_tac do_cond_some_cases
  \\ gvs [AllCaseEqs]
  \\ gvs [do_sc_def, do_bop_def, do_uop_def]
  \\ simp_ [state_component_equality])

/- HOL4: eval_exp st env xi (IntV i) ∧ eval_exp st env xj (IntV j) ∧ eval_true st env (int_lt xi xj) ⇒ i < j -/
theorem eval_true_lt_IMP (st : state) (env : sem_env) (xi : exp) (i : Int) (xj : exp) (j : Int) :
    eval_exp st env xi (value.IntV i) ∧ eval_exp st env xj (value.IntV j) ∧ eval_true st env (exp.BinOp bin_op.Lt xi xj) →
      i < j := by
  hol4 ⟨⟩ (simp_ [eval_exp_def, eval_true_def, PULL_EXISTS]
  \\ (qx_gen_tac ck₄
      \\ qx_gen_tac ck₅
      \\ qx_gen_tac ck₂
      \\ qx_gen_tac ck₃
      \\ qx_gen_tac ck
      \\ qx_gen_tac ck₁)
  \\ strip_tac
  \\ with_thm evaluate_exp_add_to_clock dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₂ + ck] assume_tac)
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₄ + ck₂] assume_tac)
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₄ + ck₁] assume_tac)
  \\ gvs [evaluate_exp_def, do_sc_def, do_bop_def])

/- HOL4: eval_exp st env h1 (IntV i) ∧ eval_exp st env h2 (IntV j) ⇒ eval_exp st env (dfy_eq h1 h2) (BoolV (i = j)) -/
theorem eval_true_eq_int (st : state) (env : sem_env) (h1 : exp) (i : Int) (h2 : exp) (j : Int) :
    eval_exp st env h1 (value.IntV i) ∧ eval_exp st env h2 (value.IntV j) →
      eval_exp st env (exp.BinOp bin_op.Eq h1 h2) (value.BoolV (i = j)) := by
  hol4 ⟨⟩ (simp_ [eval_exp_def, PULL_EXISTS]
  \\ (qx_gen_tac ck₂
      \\ qx_gen_tac ck₃
      \\ qx_gen_tac ck
      \\ qx_gen_tac ck₁)
  \\ strip_tac
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₂] assume_tac)
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₁] assume_tac)
  \\ qexists_tac (ck + ck₂)
  \\ fs [ADD_ASSOC, ADD_COMM]
  \\ simp_ [evaluate_exp_def, do_sc_def, do_bop_def]
  \\ simp_ [state_component_equality])

/- HOL4: push_local (s with <|locals_old := l; heap_old := h|>) vn v = push_local s vn v with <|locals_old := l; heap_old := h|> -/
theorem push_local_with_old (l : List (mlstring × Option value)) (h : List heap_value) (s : state) (vn : mlstring) (v : value) :
    push_local { s with locals_old := l, heap_old := h } vn v = { push_local s vn v with locals_old := l, heap_old := h } := by
  hol4 ⟨⟩ (gvs [push_local_def])

/- HOL4: push_locals (s with <|locals_old := l; heap_old := h|>) binds = push_locals s binds with <|locals_old := l; heap_old := h|> -/
theorem push_locals_with_old (l : List (mlstring × Option value)) (h : List heap_value) (s : state) (binds : List (mlstring × value)) :
    push_locals { s with locals_old := l, heap_old := h } binds =
      { push_locals s binds with locals_old := l, heap_old := h } := by
  hol4 ⟨⟩ (gvs [push_locals_def])

/- HOL4: (∀s env e s' r h l.
     evaluate_exp s env e = (s',r) ∧ no_Old F e ⇒
     evaluate_exp (s with <|heap_old := h; locals_old := l|>) env e = (s' with <|heap_old := h; locals_old := l|>,r)) ∧
  ∀s env es s' r h l.
    evaluate_exps s env es = (s',r) ∧ EVERY (λe. no_Old F e) es ⇒
    evaluate_exps (s with <|heap_old := h; locals_old := l|>) env es = (s' with <|heap_old := h; locals_old := l|>,r) -/
theorem evaluate_exp_no_old :
    (∀ (s : state) (env : sem_env) (e : exp) (s' : state) (r : exp_result value) (h : List heap_value)
        (l : List (mlstring × Option value)),
        evaluate_exp s env e = (s', r) ∧ no_Old False e →
          evaluate_exp { s with locals_old := l, heap_old := h } env e =
            ({ s' with locals_old := l, heap_old := h }, r)) ∧
      ∀ (s : state) (env : sem_env) (es : List exp) (s' : state) (r : exp_result (List value)) (h : List heap_value)
        (l : List (mlstring × Option value)),
        evaluate_exps s env es = (s', r) ∧ EVERY (fun e => no_Old False e) es →
          evaluate_exps { s with locals_old := l, heap_old := h } env es = ({ s' with locals_old := l, heap_old := h }, r) := by
  hol4 ⟨⟩ (recInduct evaluate_exp_ind
  \\ rpt conj_tac
  \\ rpt gen_tac
  >~ [(exp.Forall (vn, vt) e)]
  >- (disch_then strip_assume_tac
   \\ qx_gen_tac s'
   \\ qx_gen_tac r
   \\ qx_gen_tac h
   \\ qx_gen_tac l
   \\ rpt (disch_then strip_assume_tac)
   \\ hol_have (∀ u, Prod.snd (evaluate_exp ({ push_local st vn u with locals_old := l, heap_old := h }) env e) = Prod.snd (evaluate_exp (push_local st vn u) env e)) by_
    (gen_tac
     \\ namedCases_on (evaluate_exp (push_local st vn u) env e) ["s₁ r₁"]
     \\ last_x_assum drule
     \\ gvs [no_Old_def])
   \\ gvs [evaluate_exp_def, eval_forall_def, push_local_with_old, no_Old_def])
  >~ [(exp.ForallHeap mods e)]
  >- (disch_then strip_assume_tac
   \\ qx_gen_tac s'
   \\ qx_gen_tac r
   \\ qx_gen_tac h
   \\ qx_gen_tac l
   \\ rpt (disch_then strip_assume_tac)
   \\ gvs [evaluate_exp_def, no_Old_def]
   \\ namedCases_on (evaluate_exps st env mods) ["s₁ r₁"]
   \\ gvs []
   \\ namedCases_on (r₁) ["vs", "err"]
   \\ gvs []
   \\ namedCases_on (dafny_semanticPrimitives.get_locs vs) ["", "locs"]
   \\ gvs []
   \\ hol_have (∀ hs, Prod.snd (evaluate_exp ({ s₁ with heap := hs, locals_old := l, heap_old := h }) env e) = Prod.snd (evaluate_exp ({ s₁ with heap := hs }) env e)) by_
    (gen_tac
     \\ namedCases_on (evaluate_exp ({ s₁ with heap := hs }) env e) ["s₂ r₂"]
     \\ last_x_assum drule
     \\ gvs [])
   \\ gvs [eval_forall_def])
  >~ [(exp.Let vars body)]
  >- (disch_then strip_assume_tac
      \\ qx_gen_tac s'
      \\ qx_gen_tac r
      \\ qx_gen_tac h
      \\ qx_gen_tac l
      \\ rpt (disch_then strip_assume_tac)
      \\ gvs [evaluate_exp_def, UNZIP_MAP, no_Old_def]
      \\ Cases_on (ALL_DISTINCT (List.map Prod.fst vars))
      \\ gvs []
      \\ namedCases_on (evaluate_exps st env (List.map Prod.snd vars)) ["s₁ r₁"]
      \\ gvs []
      \\ namedCases_on (r₁) ["vs", "err"]
      \\ gvs []
      \\ namedCases_on (evaluate_exp (push_locals s₁ (ZIP (List.map Prod.fst vars, vs))) env body) ["s₂ r₂"]
      \\ gvs [push_locals_with_old, pop_locals_def, AllCaseEqs])
  >~ [(exp.Exp_If tst thn els)]
  >- (disch_then strip_assume_tac
      \\ qx_gen_tac s'
      \\ qx_gen_tac r
      \\ qx_gen_tac h
      \\ qx_gen_tac l
      \\ disch_then strip_assume_tac
      \\ gvs [no_Old_def, evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₀ env tst) ["st₁ r₁"]
      \\ first_x_assum (qspecl_then [st₁, r₁, h, l] assume_tac)
      \\ namedCases_on (r₁) ["v", "err"]
      \\ gvs []
      \\ namedCases_on (do_cond v thn els) ["", "branch"]
      \\ gvs []
      \\ first_x_assum (qspecl_then [h, l] mp_tac)
      \\ impl_tac
      >- (gvs [oneline do_cond_def, AllCaseEqs])
      \\ simp_ [])
  >~ [(exp.BinOp bop e₀ e₁)]
  >- (disch_then strip_assume_tac
      \\ qx_gen_tac s'
      \\ qx_gen_tac r
      \\ qx_gen_tac h
      \\ qx_gen_tac l
      \\ disch_then strip_assume_tac
      \\ gvs [no_Old_def, evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₀ env e₀) ["st₁ r₁"]
      \\ first_x_assum (qspecl_then [st₁, r₁, h, l] assume_tac)
      \\ namedCases_on (r₁) ["v", "err"]
      \\ gvs []
      \\ namedCases_on (dafny_semanticPrimitives.do_sc bop v) ["", "w", ""]
      \\ gvs []
      \\ namedCases_on (evaluate_exp st₁ env e₁) ["st₂ r₂"]
      \\ first_x_assum (qspecl_then [st₂, r₂, h, l] assume_tac)
      \\ namedCases_on (r₂) ["w", "err"]
      \\ gvs []
      \\ CASE_TAC
      \\ gvs [])
  >~ [(exp.ArrSel arr idx)]
  >- (disch_then strip_assume_tac
      \\ qx_gen_tac s'
      \\ qx_gen_tac r
      \\ qx_gen_tac h
      \\ qx_gen_tac l
      \\ disch_then strip_assume_tac
      \\ gvs [no_Old_def]
      \\ namedCases_on (evaluate_exp st₀ env arr) ["st₁ r₁"]
      \\ first_x_assum (qspecl_then [st₁, r₁, h, l] assume_tac)
      \\ namedCases_on (r₁) ["a", "err"]
      \\ gvs [evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st₁ env idx) ["st₂ r₂"]
      \\ first_x_assum (qspecl_then [st₂, r₂, h, l] assume_tac)
      \\ namedCases_on (r₂) ["i", "err"]
      \\ gvs [index_array_def, AllCaseEqs])
  >~ [(exp.FunCall name args)]
  >- (rpt (disch_then strip_assume_tac)
      \\ rpt gen_tac
      \\ rpt (disch_then strip_assume_tac)
      \\ gvs [evaluate_exp_def, no_Old_def, set_up_call_def, restore_caller_def, AllCaseEqs]
      \\ gvs [state_component_equality])
  \\ rpt (disch_then strip_assume_tac)
  \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  \\ gvs [evaluate_exp_def, no_Old_def, do_cond_def, index_array_def, read_local_def, use_prev_def, unuse_prev_def, use_prev_heap_def, unuse_prev_heap_def, set_prev_def, unset_prev_def, AllCaseEqs])

/- HOL4: no_Old F e ∧ eval_exp st env e v ⇒ eval_exp (st with <|heap_old := h; locals_old := l|>) env e v -/
theorem eval_exp_no_old_lemma (e : exp) (st : state) (env : sem_env) (v : value) (h : List heap_value) (l : List (mlstring × Option value)) :
    no_Old False e ∧ eval_exp st env e v → eval_exp { st with locals_old := l, heap_old := h } env e v := by
  hol4 ⟨⟩ (simp_ [eval_exp_def]
  \\ rpt strip_tac
  \\ drule_all evaluate_exp_no_old
  \\ gvs []
  \\ disch_then irule_at)

/- HOL4: no_Old F e ⇒ (eval_exp st env e v ⇔ eval_exp (st with <|heap_old := h; locals_old := l|>) env e v) -/
theorem eval_exp_no_old (e : exp) (st : state) (env : sem_env) (v : value) (h : List heap_value) (l : List (mlstring × Option value)) :
    no_Old False e → eval_exp st env e v = eval_exp { st with locals_old := l, heap_old := h } env e v := by
  hol4 ⟨⟩ (strip_tac
  \\ eq_tac
  >- (simp_ [eval_exp_no_old_lemma])
  \\ strip_tac
  \\ drule_all eval_exp_no_old_lemma
  \\ disch_then (qspecl_then [st.heap_old, st.locals_old] mp_tac)
  \\ simp_ []
  \\ match_mp_tac EQ_IMPLIES
  \\ rpt ((first | (AP_THM_TAC) | (AP_TERM_TAC)))
  \\ simp_ [state_component_equality])

/- HOL4: ∀h l. no_Old F e ∧ eval_exp (st with <|heap_old := h; locals_old := l|>) env e v ⇒ eval_exp st env e v -/
theorem eval_exp_no_old_IMP (e : exp) (st : state) (env : sem_env) (v : value) (h : List heap_value) (l : List (mlstring × Option value)) :
    no_Old False e ∧ eval_exp { st with locals_old := l, heap_old := h } env e v → eval_exp st env e v := by
  hol4 ⟨h l⟩ (metis_tac [eval_exp_no_old])

/- HOL4: (λ(x,y). (x,y)) = I -/
theorem pair_I {β α : Type} [Nonempty β] [Nonempty α] : (fun (x, y) => (x, y) : α × β → α × β) = I := by
  hol4 ⟨⟩ (rewrite_tac [FUN_EQ_THM]
  \\ Cases
  \\ simp_ [])

/- HOL4: eval_exp st env e v ∧ evaluate_exp (st with clock := ck) env e = (st',Rval v') ⇒ v' = v -/
theorem eval_exp_val_eq (st : state) (env : sem_env) (e : exp) (v : value) (ck : Nat) (st' : state) (v' : value) :
    eval_exp st env e v ∧ evaluate_exp { st with clock := ck } env e = (st', exp_result.Rval v') → v' = v := by
  hol4 ⟨⟩ (simp_ [eval_exp_def, PULL_EXISTS]
  \\ (qx_gen_tac ck₁
      \\ qx_gen_tac ck₂)
  \\ strip_tac
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck] assume_tac)
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₁] assume_tac)
  \\ gvs [])

/- HOL4: LIST_REL (eval_exp st env) es vs ∧ evaluate_exps (st with clock := ck) env es = (st',Rval vs') ⇒ vs' = vs -/
theorem list_rel_eval_exp_vals_eq (st : state) (env : sem_env) (es : List exp) (vs : List value) (ck : Nat) (st' : state) (vs' : List value) :
    LIST_REL (eval_exp st env) es vs ∧ evaluate_exps { st with clock := ck } env es = (st', exp_result.Rval vs') →
      vs' = vs := by
  hol4 ⟨⟩ (strip_tac
  \\ drule eval_exp_evaluate_exps
  \\ disch_then (choose ck₁ (choose ck₂ assume_tac))
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₁] assume_tac)
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck] assume_tac)
  \\ gvs [])

/- HOL4: LIST_REL (eval_exp st env) args vs ∧ LENGTH ns = LENGTH args ⇒
  eval_exp st env (Let (ZIP (ns,args)) e) v' ⇒
  eval_exp (st with locals := REVERSE (ZIP (ns,MAP SOME vs)) ++ st.locals) env e v' -/
theorem eval_exp_Let_lr (st : state) (env : sem_env) (args : List exp) (vs : List value) (ns : List mlstring) (e : exp) (v' : value) :
    LIST_REL (eval_exp st env) args vs ∧ LENGTH ns = LENGTH args →
      eval_exp st env (exp.Let (ZIP (ns, args)) e) v' →
        eval_exp { st with locals := APPEND (REVERSE (ZIP (ns, MAP some vs))) (state.locals st) } env e v' := by
  hol4 ⟨⟩ (namedCases_on (args) ["", "arg args"]
  >- (gvs [eval_exp_def, evaluate_exp_def, push_locals_def, pop_locals_def, safe_drop_def, pair_I]
   \\ rpt strip_tac
   \\ qexists_tac ck1
   \\ qexists_tac ck2
   \\ namedCases_on (evaluate_exp { st with clock := ck1 } env e) ["s r"]
   \\ gvs []
   \\ Cases_on s
   \\ gvs [])
  \\ strip_tac
  \\ namedCases_on (vs) ["", "v vs'"]
  \\ gvs []
  \\ namedCases_on (ns) ["", "n ns'"]
  \\ gvs []
  \\ simp_ [eval_exp_def, evaluate_exp_def, PULL_EXISTS]
  \\ (qx_gen_tac ck
      \\ qx_gen_tac ck₁)
  \\ gvs [UNZIP_MAP, MAP_ZIP]
  \\ CASE_TAC
  \\ gvs []
  \\ rpt strip_tac
  \\ namedCases_on (evaluate_exp ({ st with clock := ck }) env arg) ["st₁ r₁"]
  \\ gvs []
  \\ drule evaluate_exp_with_clock
  \\ strip_tac
  \\ gvs []
  \\ namedCases_on (r₁) ["v₁", "err"]
  \\ gvs []
  \\ namedCases_on (evaluate_exps ({ st with clock := ck' }) env args) ["st₂ r₂"]
  \\ gvs []
  \\ drule evaluate_exp_with_clock
  \\ strip_tac
  \\ gvs []
  \\ namedCases_on (r₂) ["vs₁", "err"]
  \\ gvs []
  \\ imp_res_tac eval_exp_val_eq
  \\ gvs []
  \\ imp_res_tac list_rel_eval_exp_vals_eq
  \\ gvs []
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs []
  \\ namedCases_on (evaluate_exp (push_locals ({ st with clock := ck''' }) ((n,v₁)::ZIP (ns',vs₁))) env e) ["st₃ r₃"]
  \\ gvs []
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs [push_locals_def]
  \\ imp_res_tac LIST_REL_LENGTH
  \\ gvs [map_lambda_pair_zip, pop_locals_def, safe_drop_def, AllCaseEqs]
  \\ hol_have (LENGTH ns' = LENGTH vs₁) by_ (simp_ [])
  \\ imp_res_tac ZIP_MAP
  \\ simp_ []
  \\ first_x_assum irule_at)

/- HOL4: helper (cj 2 evaluate_exp_add_to_clock) -/
theorem evaluate_exps_add_to_clock :
    ∀ (s : state) (env : sem_env) (es : List exp) (s' : state) (r : exp_result (List value)) (extra : Nat),
      evaluate_exps s env es = (s', r) ∧ ¬r = exp_result.Rerr error_result.Rtimeout →
        evaluate_exps { s with clock := state.clock s + extra } env es = ({ s' with clock := state.clock s' + extra }, r) :=
  dafny_evaluateProps.evaluate_exp_add_to_clock.2

/- HOL4: LIST_REL (eval_exp st env) args vs ∧ LENGTH ns = LENGTH args ∧ ALL_DISTINCT ns ⇒
  eval_exp (st with locals := REVERSE (ZIP (ns,MAP SOME vs)) ++ st.locals) env e v' ⇒
  eval_exp st env (Let (ZIP (ns,args)) e) v' -/
theorem eval_exp_Let_rl (st : state) (env : sem_env) (args : List exp) (vs : List value) (ns : List mlstring) (e : exp) (v' : value) :
    LIST_REL (eval_exp st env) args vs ∧ LENGTH ns = LENGTH args ∧ ALL_DISTINCT ns →
      eval_exp { st with locals := APPEND (REVERSE (ZIP (ns, MAP some vs))) (state.locals st) } env e v' →
        eval_exp st env (exp.Let (ZIP (ns, args)) e) v' := by
  hol4 ⟨⟩ (namedCases_on (args) ["", "arg args'"]
  >- (gvs [eval_exp_def, evaluate_exp_def, push_locals_def, pop_locals_def, safe_drop_def, pair_I])
  \\ strip_tac
  \\ namedCases_on (vs) ["", "v vs'"]
  \\ gvs []
  \\ namedCases_on (ns) ["", "n ns'"]
  \\ gvs []
  \\ last_x_assum mp_tac
  \\ with_thm eval_exp_evaluate_exps dxrule
  \\ gvs [eval_exp_def, evaluate_exp_def, PULL_EXISTS, PULL_FORALL]
  \\ (qx_gen_tac ck₄
      \\ qx_gen_tac ck₅
      \\ qx_gen_tac ck₂
      \\ qx_gen_tac ck₃
      \\ qx_gen_tac ck
      \\ qx_gen_tac ck₁)
  \\ rpt strip_tac
  \\ gvs [UNZIP_MAP, MAP_ZIP]
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck + ck₄] assume_tac)
  \\ with_thm evaluate_exps_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₃ + ck₄] assume_tac)
  \\ qexists_tac (ck + ck₂ + ck₄)
  \\ gvs []
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₁ + ck₃] assume_tac)
  \\ hol_have (ck + ck₂ + ck₄ = ck₂ + (ck + ck₄) ∧ ck₃ + (ck + ck₄) = ck + (ck₃ + ck₄) ∧ ck₁ + (ck₃ + ck₄) = ck₄ + (ck₁ + ck₃)) by_ (decide_tac)
  \\ fs []
  \\ hol_have (LENGTH ns' = LENGTH vs') by_
       (imp_res_tac evaluate_exps_len_eq
        \\ gvs [])
  \\ gvs [push_locals_zip, pop_locals_def, safe_drop_def, state_component_equality]
  \\ mp_tac_spec push_locals_zip [n :: ns', v :: vs', { st with clock := ck₄ + (ck₁ + ck₃) }] mp_tac
  \\ gvs [ZIP]
  \\ strip_tac
  \\ gvs [LENGTH_ZIP, List.drop_append])

/- HOL4: LIST_REL (eval_exp st env) args vs ∧ LENGTH ns = LENGTH args ∧ ALL_DISTINCT ns ⇒
  (eval_exp st env (Let (ZIP (ns,args)) e) v ⇔
   eval_exp (st with locals := REVERSE (ZIP (ns,MAP SOME vs)) ++ st.locals) env e v) -/
theorem eval_exp_Let (st : state) (env : sem_env) (args : List exp) (vs : List value) (ns : List mlstring) (e : exp) (v : value) :
    LIST_REL (eval_exp st env) args vs ∧ LENGTH ns = LENGTH args ∧ ALL_DISTINCT ns →
      eval_exp st env (exp.Let (ZIP (ns, args)) e) v =
        eval_exp { st with locals := APPEND (REVERSE (ZIP (ns, MAP some vs))) (state.locals st) } env e v := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ eq_tac
  \\ strip_tac
  >- (drule_all eval_exp_Let_lr
      \\ simp_ [])
  \\ drule_all eval_exp_Let_rl
  \\ simp_ [])

/- HOL4: ALOOKUP l' = ALOOKUP l ∧ eval_exp (st with locals := l') env e v ⇒ eval_exp (st with locals := l) env e v -/
theorem eval_exp_swap_locals_alt_aux (l' : List (mlstring × Option value)) (l : List (mlstring × Option value)) (st : state) (env : sem_env) (e : exp) (v : value) :
    ALOOKUP l' = ALOOKUP l ∧ eval_exp { st with locals := l' } env e v → eval_exp { st with locals := l } env e v := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have (∀ n, IN n (freevars e) → ALOOKUP l' n = ALOOKUP l n) by_ (gvs [])
  \\ drule eval_exp_freevars
  \\ gvs [])

/- HOL4: ALOOKUP l' = ALOOKUP l ⇒ (eval_exp (st with locals := l') env e v ⇔ eval_exp (st with locals := l) env e v) -/
theorem eval_exp_swap_locals_alt (l' : List (mlstring × Option value)) (l : List (mlstring × Option value)) (st : state) (env : sem_env) (e : exp) (v : value) :
    ALOOKUP l' = ALOOKUP l → eval_exp { st with locals := l' } env e v = eval_exp { st with locals := l } env e v := by
  hol4 ⟨⟩ (strip_tac
  \\ metis_tac [eval_exp_swap_locals_alt_aux])

/- HOL4: ALOOKUP st.locals = ALOOKUP l ⇒ eval_exp st env e = eval_exp (st with locals := l) env e -/
theorem eval_exp_swap_locals (st : state) (l : List (mlstring × Option value)) (env : sem_env) (e : exp) :
    ALOOKUP (state.locals st) = ALOOKUP l → eval_exp st env e = eval_exp { st with locals := l } env e := by
  hol4 ⟨⟩ (strip_tac
  \\ simp_ [FUN_EQ_THM]
  \\ qx_gen_tac x
  \\ mp_tac_spec eval_exp_swap_locals_alt [st.locals, l, st, env, e, x] mp_tac
  \\ Cases_on st
  \\ gvs [])

/- HOL4: ALOOKUP l' = ALOOKUP l ⇒ (eval_true (st with locals := l') env e ⇔ eval_true (st with locals := l) env e) -/
theorem eval_true_swap_locals_alt (l' : List (mlstring × Option value)) (l : List (mlstring × Option value)) (st : state) (env : sem_env) (e : exp) :
    ALOOKUP l' = ALOOKUP l → eval_true { st with locals := l' } env e = eval_true { st with locals := l } env e := by
  hol4 ⟨⟩ (strip_tac
  \\ simp_ [eval_true_def]
  \\ drule eval_exp_swap_locals_alt
  \\ simp_ [])

/- HOL4: ∀ns vs. LENGTH ns = LENGTH vs ⇒ (ALOOKUP (ZIP (ns,MAP SOME vs)) n = SOME (SOME v) ⇔ ALOOKUP (ZIP (ns,vs)) n = SOME v) -/
theorem ALOOKUP_MAP_SOME {β α : Type} [Nonempty β] [Nonempty α] (n : α) (v : β) (ns : List α) (vs : List β) :
    LENGTH ns = LENGTH vs → (ALOOKUP (ZIP (ns, MAP some vs)) n = some (some v)) = (ALOOKUP (ZIP (ns, vs)) n = some v) := by
  hol4 ⟨ns vs⟩ (Induct
  \\ Cases_on vs
  \\ gvs []
  \\ rw_ [])

/- HOL4: helper (alist$alookup_distinct_reverse) -/
theorem alookup_distinct_reverse {β α : Type} (l : List (α × β)) (k : α) :
    ALL_DISTINCT (MAP Prod.fst l) → ALOOKUP (REVERSE l) k = ALOOKUP l k := by
  hol4 ⟨⟩ (Induct_on l
  \\ gvs []
  \\ rpt gen_tac
  \\ rpt strip_tac
  \\ gvs [ALOOKUP_APPEND]
  \\ CASE_TAC
  \\ gvs [ALOOKUP_NONE])

/- HOL4: LIST_REL (eval_exp st env) args vs ∧ ALL_DISTINCT ns ∧ LENGTH ns = LENGTH args ∧ LENGTH ns = LENGTH vs ∧
  (∀n. n ∈ freevars e ⇒ ∃v. ALOOKUP l n = SOME (SOME v) ∧ ALOOKUP (ZIP (ns,vs)) n = SOME v) ⇒
  (eval_exp st env (Let (ZIP (ns,args)) e) v ⇔ eval_exp (st with locals := l) env e v) -/
theorem eval_exp_Let_equiv (st : state) (env : sem_env) (args : List exp) (vs : List value) (ns : List mlstring) (e : exp) (l : List (mlstring × Option value)) (v : value) :
    (LIST_REL (eval_exp st env) args vs ∧
        ALL_DISTINCT ns ∧
          LENGTH ns = LENGTH args ∧
            LENGTH ns = LENGTH vs ∧
              ∀ (n : mlstring),
                IN n (freevars e) → ∃ v, ALOOKUP l n = some (some v) ∧ ALOOKUP (ZIP (ns, vs)) n = some v) →
      eval_exp st env (exp.Let (ZIP (ns, args)) e) v = eval_exp { st with locals := l } env e v := by
  hol4 ⟨⟩ (strip_tac
  \\ irule EQ_TRANS
  \\ irule_at eval_exp_Let
  \\ last_x_assum irule_at
  \\ fs []
  \\ irule iff_of_eq
  \\ irule eval_exp_freevars
  \\ rw_ []
  \\ simp_ [ALOOKUP_APPEND, AllCaseEqs]
  \\ disj2_tac
  \\ res_tac
  \\ gvs []
  \\ dep_rewrite [alookup_distinct_reverse]
  \\ gvs [MAP_ZIP]
  \\ gvs [ALOOKUP_MAP_SOME])

/- HOL4: ∀xs ys.
    eval_true st env (lex_lt (ZIP (xs,ys))) ∧ LENGTH xs = LENGTH ys ⇒
    SHORTLEX opt_lt (eval_decreases st env xs) (eval_decreases st env ys) -/
theorem eval_true_lex_lt (st : state) (env : sem_env) (xs : List exp) (ys : List exp) :
    eval_true st env (lex_lt (ZIP (xs, ys))) ∧ LENGTH xs = LENGTH ys →
      SHORTLEX opt_lt (eval_decreases st env xs) (eval_decreases st env ys) := by
  hol4 ⟨xs ys⟩ (Induct
  \\ Cases_on ys
  \\ gvs [lex_lt_def]
  \\ rw_ []
  \\ gvs [eval_decreases_def, eval_true_conj_every]
  \\ imp_res_tac eval_true_le_0
  \\ imp_res_tac IMP_evaluate_exp_num
  \\ gvs [opt_lt_def, SHORTLEX]
  \\ (rename1 (k ≤ m))
  \\ imp_res_tac eval_true_If_IMP
  \\ imp_res_tac eval_true_imp
  \\ hol_have (eval_exp st env (exp.BinOp bin_op.Eq h h') (BoolV (m = k))) by_
       (imp_res_tac eval_true_eq_int
        \\ gvs [])
  \\ imp_res_tac eval_exp_bool_not
  \\ Cases_on (m = k)
  >- (gvs [eval_true_def])
  \\ gvs [eval_true_def]
  \\ mp_tac_spec eval_true_imp [st, env, exp.UnOp un_op.Not (exp.BinOp bin_op.Eq h h'), exp.BinOp bin_op.Lt h h'] mp_tac
  \\ mp_tac_spec eval_true_lt_IMP [st, env, h, int_of_num m, h', int_of_num k] mp_tac
  \\ gvs [eval_true_def])

/- HOL4: eval_true st env (Forall (vn,vt) (Foralls vars b)) ∧ v ∈ all_values vt ⇒
  eval_true (st with locals := (vn,SOME v)::st.locals) env (Foralls vars b) -/
theorem eval_true_forall_foralls (st : state) (env : sem_env) (vn : mlstring) (vt : type) (vars : List (mlstring × type)) (b : exp) (v : value) :
    eval_true st env (exp.Forall (vn, vt) (Foralls vars b)) ∧ IN v (all_values vt) →
      eval_true { st with locals := (vn, some v) :: state.locals st } env (Foralls vars b) := by
  hol4 ⟨⟩ (strip_tac
  \\ qpat_x_assum (eval_true _ _ _) mp_tac
  \\ simp_ [eval_true_def, eval_exp_def, PULL_EXISTS]
  \\ (qx_gen_tac ck
      \\ qx_gen_tac ck₁)
  \\ simp_ [evaluate_exp_def]
  \\ simp_ [state_component_equality]
  \\ simp_ [GSYM AND_IMP_INTRO]
  \\ strip_tac
  \\ gvs []
  \\ simp_ [eval_forall_def]
  \\ CASE_TAC
  \\ gvs []
  \\ CASE_TAC
  \\ gvs []
  \\ CASE_TAC
  \\ gvs []
  \\ disch_then drule
  \\ simp_ [snd_tuple, push_local_def]
  \\ strip_tac
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs []
  \\ first_x_assum irule_at)

/- HOL4: ∀vars st env b.
    eval_true st env (Foralls vars b) ⇒
    ∀xs.
      LIST_REL (λ(n,ty) (m,x). m = n ∧ ∃v. v ∈ all_values ty ∧ x = SOME v) vars xs ⇒
      eval_true (st with locals := REVERSE xs ++ st.locals) env b -/
theorem eval_true_Foralls (vars : List (mlstring × type)) (st : state) (env : sem_env) (b : exp) :
    eval_true st env (Foralls vars b) →
      ∀ (xs : List (mlstring × Option value)),
        LIST_REL (fun (n, ty) => fun (m, x) => m = n ∧ ∃ v, IN v (all_values ty) ∧ x = some v) vars xs →
          eval_true { st with locals := APPEND (REVERSE xs) (state.locals st) } env b := by
  hol4 ⟨vars st env b⟩ (Induct
  >- (gvs [Foralls_def]
      \\ qx_gen_tac st
      \\ Cases_on st
      \\ gvs [])
  \\ (qx_gen_tac var
      \\ qx_gen_tac st
      \\ qx_gen_tac env
      \\ qx_gen_tac b)
  \\ rpt strip_tac
  \\ namedCases_on (var) ["vn vt"]
  \\ namedCases_on (xs) ["", "x xs'"]
  \\ gvs [Foralls_def]
  \\ namedCases_on (x) ["xn xt"]
  \\ gvs []
  \\ drule_all eval_true_forall_foralls
  \\ strip_tac
  \\ last_x_assum drule_all
  \\ gvs []
  \\ fs [GSYM APPEND_ASSOC, APPEND])

/- HOL4: ALL_DISTINCT (MAP FST xs) ⇒ ALOOKUP (REVERSE xs ++ ys) = ALOOKUP (xs ++ ys) -/
theorem alookup_distinct_reverse_append {β α : Type} [Nonempty β] [Nonempty α] (xs : List (α × β)) (ys : List (α × β)) :
    ALL_DISTINCT (MAP Prod.fst xs) → ALOOKUP (APPEND (REVERSE xs) ys) = ALOOKUP (APPEND xs ys) := by
  hol4 ⟨⟩ (strip_tac
  \\ irule ALOOKUP_APPEND_same
  \\ simp_ [FUN_EQ_THM]
  \\ simp_ [alookup_distinct_reverse])

/- HOL4: ALL_DISTINCT (MAP FST xs) ⇒ (eval_true (st with locals := REVERSE xs ++ st.locals) env e ⇔ eval_true (st with locals := xs ++ st.locals) env e) -/
theorem eval_true_with_locals_reverse (xs : List (mlstring × Option value)) (st : state) (env : sem_env) (e : exp) :
    ALL_DISTINCT (MAP Prod.fst xs) →
      eval_true { st with locals := APPEND (REVERSE xs) (state.locals st) } env e =
        eval_true { st with locals := APPEND xs (state.locals st) } env e := by
  hol4 ⟨⟩ (strip_tac
  \\ simp_ [eval_true_def]
  \\ hol_have (ALOOKUP (REVERSE xs ++ st.locals) = ALOOKUP (xs ++ st.locals)) by_ (gvs [alookup_distinct_reverse_append])
  \\ drule eval_exp_swap_locals_alt
  \\ gvs [])

/- HOL4: ∀ns xs. LIST_REL (λ(n,ty) (m,x). m = n ∧ ∃v. v ∈ all_values ty ∧ x = SOME v) ns xs ⇒ MAP FST ns = MAP FST xs -/
theorem list_rel_locals_map_fst {α : Type} [Nonempty α] (ns : List (α × type)) (xs : List (α × Option value)) :
    LIST_REL (fun (n, ty) => fun (m, x) => m = n ∧ ∃ v, IN v (all_values ty) ∧ x = some v) ns xs →
      MAP Prod.fst ns = MAP Prod.fst xs := by
  hol4 ⟨ns xs⟩ (Induct
  \\ gvs []
  \\ Cases_on xs
  \\ gvs []
  \\ rpt strip_tac
  \\ gvs []
  \\ rpt (pairarg_tac
          \\ gvs []))

/- HOL4: eval_true st env (Foralls ns b) ∧ ALL_DISTINCT (MAP FST ns) ⇒
  ∀xs. LIST_REL (λ(n,ty) (m,x). m = n ∧ ∃v. v ∈ all_values ty ∧ x = SOME v) ns xs ⇒ eval_true (st with locals := xs ++ st.locals) env b -/
theorem eval_true_Foralls_distinct (st : state) (env : sem_env) (ns : List (mlstring × type)) (b : exp) :
    eval_true st env (Foralls ns b) ∧ ALL_DISTINCT (MAP Prod.fst ns) →
      ∀ (xs : List (mlstring × Option value)),
        LIST_REL (fun (n, ty) => fun (m, x) => m = n ∧ ∃ v, IN v (all_values ty) ∧ x = some v) ns xs →
          eval_true { st with locals := APPEND xs (state.locals st) } env b := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule eval_true_Foralls
  \\ rpt strip_tac
  \\ first_x_assum (qspecl_then [xs] mp_tac)
  \\ gvs []
  \\ dep_rewrite [eval_true_with_locals_reverse]
  \\ imp_res_tac list_rel_locals_map_fst
  \\ gvs [])

/- HOL4: locals_inv heap ((n,xv)::xs) ∧ value_inv heap v ⇒ locals_inv heap ((n,SOME v)::xs) -/
theorem locals_inv_cons_update {α : Type} [Nonempty α] (heap : List heap_value) (n : α) (xv : Option value) (xs : List (α × Option value)) (v : value) :
    locals_inv heap ((n, xv) :: xs) ∧ value_inv heap v → locals_inv heap ((n, some v) :: xs) := by
  hol4 ⟨⟩ (simp_ [locals_inv_def])

/- HOL4: locals_inv heap ((xn,xv)::xs) ⇔ locals_inv heap xs ∧ ∀val. xv = SOME val ⇒ value_inv heap val -/
theorem locals_inv_cons {α : Type} [Nonempty α] (heap : List heap_value) (xn : α) (xv : Option value) (xs : List (α × Option value)) :
    locals_inv heap ((xn, xv) :: xs) = (locals_inv heap xs ∧ ∀ (val : value), xv = some val → value_inv heap val) := by
  hol4 ⟨⟩ (eq_tac
  \\ simp_ [locals_inv_def])

/- HOL4: ∀xs n.
    IS_SOME (ALOOKUP xs n) ∧ locals_inv heap xs ∧ value_inv heap v' ⇒
    ∃ys. update_local_aux xs n v' = SOME ys ∧ ALOOKUP ys = ALOOKUP ((n,SOME v')::xs) ∧ locals_inv heap ys -/
theorem is_some_alookup_update_local_aux (heap : List heap_value) (v' : value) (xs : List (mlstring × Option value)) (n : mlstring) :
    IS_SOME (ALOOKUP xs n) ∧ locals_inv heap xs ∧ value_inv heap v' →
      ∃ ys, update_local_aux xs n v' = some ys ∧ ALOOKUP ys = ALOOKUP ((n, some v') :: xs) ∧ locals_inv heap ys := by
  hol4 ⟨xs n⟩ (Induct
  >- (simp_ [])
  \\ (qx_gen_tac x
      \\ qx_gen_tac n)
  \\ gvs [IS_SOME_EXISTS, PULL_EXISTS]
  \\ namedCases_on (x) ["xn xv"]
  \\ gvs []
  \\ CASE_TAC
  \\ gvs []
  >- (rpt strip_tac
      \\ simp_ [update_local_aux_def]
      \\ conj_tac
      >- (simp_ [FUN_EQ_THM])
      >- (drule_all locals_inv_cons_update
          \\ simp_ [locals_inv_def]))
  \\ rpt strip_tac
  \\ gvs []
  \\ fs []
  \\ last_x_assum (also drule (plain disch_then assume_tac))
  \\ simp_ [update_local_aux_def]
  \\ CASE_TAC
  \\ gvs []
  \\ gvs [locals_inv_cons]
  \\ gvs [FUN_EQ_THM]
  \\ strip_tac
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: IS_SOME (ALOOKUP st.locals n) ∧ locals_inv st.heap st.locals ∧ value_inv st.heap v ⇒
  ∃l. update_local st n v = SOME (st with locals := l) ∧ ALOOKUP l = ALOOKUP ((n,SOME v)::st.locals) ∧
      locals_inv st.heap l -/
theorem is_some_alookup_update_local (st : state) (n : mlstring) (v : value) :
    IS_SOME (ALOOKUP (state.locals st) n) ∧ locals_inv (state.heap st) (state.locals st) ∧ value_inv (state.heap st) v →
      ∃ l,
        update_local st n v = some { st with locals := l } ∧
          ALOOKUP l = ALOOKUP ((n, some v) :: state.locals st) ∧ locals_inv (state.heap st) l := by
  hol4 ⟨⟩ (strip_tac
  \\ rpt strip_tac
  \\ drule_all is_some_alookup_update_local_aux
  \\ rpt strip_tac
  \\ gvs [update_local_def, state_component_equality])

/- HOL4: eval_true st env (CanEval (Var v)) ⇔ is_initialized st.locals v -/
theorem eval_true_CanEval_Var (st : state) (env : sem_env) (v : mlstring) :
    eval_true st env (CanEval (exp.Var v)) = is_initialized (state.locals st) v := by
  hol4 ⟨⟩ (fs [eval_true_def, eval_exp_def, evaluate_exp_def, CanEval_def, read_local_def]
  \\ simp_ [AllCaseEqs, PULL_EXISTS, do_sc_def, do_bop_def]
  \\ simp_ [state_component_equality, is_initialized_def]
  \\ eq_tac
  >- (rpt strip_tac
      \\ fs [List.mem_cons]
      \\ metis_tac [])
  \\ strip_tac
  \\ Cases_on val
  \\ gvs [])

/- HOL4: ∀ns.
    EVERY (eval_true st env) (MAP CanEval (MAP Var ns)) ∧ (∀n. is_initialized st.locals n ⇒ is_initialized l n) ⇒
    EVERY (eval_true (st' with locals := l) env) (MAP CanEval (MAP Var ns)) -/
theorem can_eval_vars (st : state) (env : sem_env) (l : List (mlstring × Option value)) (st' : state) (ns : List mlstring) :
    (EVERY (eval_true st env) (MAP CanEval (MAP exp.Var ns)) ∧
        ∀ (n : mlstring), is_initialized (state.locals st) n → is_initialized l n) →
      EVERY (eval_true { st' with locals := l } env) (MAP CanEval (MAP exp.Var ns)) := by
  hol4 ⟨ns⟩ (Induct
  >- (gvs [])
  \\ qx_gen_tac n
  \\ rpt strip_tac
  \\ gvs []
  \\ gvs [eval_true_CanEval_Var])

/- HOL4: update_local st n v = SOME st' ⇒ assi_value st env (VarLhs n) v st' -/
theorem assi_value_VarLhs (st : state) (n : mlstring) (v : value) (st' : state) (env : sem_env) :
    update_local st n v = some st' → assi_value st env (lhs_exp.VarLhs n) v st' := by
  hol4 ⟨⟩ (simp_ [assi_value_def, assign_value_def, update_local_def, state_component_equality, AllCaseEqs]
  \\ strip_tac
  \\ qexists_tac st.clock
  \\ qexists_tac st.clock
  \\ qexists_tac st'
  \\ gvs [])

/- HOL4: (∃st₁. assi_value st env var val st₁ ∧ assi_values st₁ env vars vals st') ⇒
  assi_values st env (var::vars) (val::vals) st' -/
theorem assi_values_cons (st : state) (env : sem_env) (var : lhs_exp) (val : value) (vars : List lhs_exp) (vals : List value) (st' : state) :
    (∃ st₁, assi_value st env var val st₁ ∧ assi_values st₁ env vars vals st') →
      assi_values st env (var :: vars) (val :: vals) st' := by
  hol4 ⟨⟩ (simp_ [assi_value_def, assi_values_def, PULL_EXISTS]
  \\ (qx_gen_tac st₁
      \\ qx_gen_tac ck₂
      \\ qx_gen_tac ck₃
      \\ qx_gen_tac ck
      \\ qx_gen_tac ck₁)
  \\ rpt strip_tac
  \\ with_thm assign_value_add_to_clock dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₂] assume_tac)
  \\ with_thm assign_values_add_to_clock dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₁] assume_tac)
  \\ qexists_tac (ck + ck₂)
  \\ gvs [assign_values_def, state_component_equality])

/- HOL4: ALOOKUP ys = ALOOKUP zs ⇒ ALOOKUP (xs ++ ys) = ALOOKUP (xs ++ zs) -/
theorem ALOOKUP_APPEND_same_prefix {β α : Type} [Nonempty β] [Nonempty α] (ys : List (α × β)) (zs : List (α × β)) (xs : List (α × β)) :
    ALOOKUP ys = ALOOKUP zs → ALOOKUP (APPEND xs ys) = ALOOKUP (APPEND xs zs) := by
  hol4 ⟨⟩ (simp_ [FUN_EQ_THM, ALOOKUP_APPEND])

/- HOL4: ∀vs st_locals. strict_locals_ok vs st_locals ⇒ ∃xs. LIST_REL (λ(n,ty) (m,x). m = n ∧ ALOOKUP st_locals n = SOME x ∧ ∃v. v ∈ all_values ty ∧ x = SOME v) vs xs -/
theorem strict_locals_ok_IMP_LIST_REL (vs : List (mlstring × type)) (st_locals : List (mlstring × Option value)) :
    strict_locals_ok vs st_locals →
      ∃ xs,
        LIST_REL
          (fun (n, ty) => fun (m, x) => m = n ∧ ALOOKUP st_locals n = some x ∧ ∃ v, IN v (all_values ty) ∧ x = some v) vs
          xs := by
  hol4 ⟨vs st_locals⟩ (Induct
  \\ gvs []
  \\ gvs [strict_locals_ok_def, PULL_EXISTS]
  \\ rpt strip_tac
  \\ last_x_assum (qspecl_then [st_locals] mp_tac)
  \\ impl_tac
  >- (gvs [])
  \\ strip_tac
  \\ first_x_assum (qspecl_then [a, b] mp_tac)
  \\ simp_ []
  \\ rpt strip_tac
  \\ qexists_tac ((a, some val) :: xs)
  \\ gvs [])

/- HOL4: ∀xs vs.
    LIST_REL (λ(n,ty) (m,x). m = n ∧ ALOOKUP st_locals n = SOME x ∧ ∃v. v ∈ all_values ty ∧ x = SOME v) vs xs ∧ MEM x (MAP FST xs) ⇒
    ALOOKUP xs x = ALOOKUP st_locals x -/
theorem LIST_REL_ALOOKUP {α : Type} [Nonempty α] (st_locals : List (α × Option value)) (x : α) (xs : List (α × Option value)) (vs : List (α × type)) :
    LIST_REL (fun (n, ty) => fun (m, x) => m = n ∧ ALOOKUP st_locals n = some x ∧ ∃ v, IN v (all_values ty) ∧ x = some v)
          vs xs ∧
        MEM x (MAP Prod.fst xs) →
      ALOOKUP xs x = ALOOKUP st_locals x := by
  hol4 ⟨xs vs⟩ (Induct
  \\ gvs []
  \\ (qx_gen_tac x₁
      \\ qx_gen_tac v₁
      \\ qx_gen_tac vs)
  \\ namedCases_on (vs) ["", "m ty vs"]
  \\ rpt strip_tac
  \\ gvs []
  \\ CASE_TAC
  \\ gvs []
  \\ last_x_assum drule
  \\ simp_ [])

/- HOL4: ∀xs. MEM (x,y) xs ⇒ MEM y (MAP SND xs) -/
theorem MEM_MAP_SND {β α : Type} [Nonempty β] [Nonempty α] (x : α) (y : β) (xs : List (α × β)) :
    MEM (x, y) xs → MEM y (MAP Prod.snd xs) := by
  hol4 ⟨xs⟩ (Induct
  \\ gvs []
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: ALOOKUP xs x = SOME y ⇒ MEM x (MAP FST xs) -/
theorem ALOOKUP_MEM_FST {β α : Type} [Nonempty β] [Nonempty α] (xs : List (β × α)) (x : β) (y : α) :
    ALOOKUP xs x = some y → MEM x (MAP Prod.fst xs) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ (drule ALOOKUP_MEM
      \\ disch_then assume_tac)
  \\ drule MEM_MAP_FST
  \\ simp_ [])

/- HOL4: forall vs (imp (conj reqs) (conj wp_pre)) ∧ ALL_DISTINCT (MAP FST vs) ∧ conditions_hold st env reqs ∧
  strict_locals_ok vs st.locals ∧ st.locals_old = st.locals ∧ st.heap_old = st.heap ∧ state_inv st ⇒
  conditions_hold st env wp_pre -/
theorem forall_imp_conditions_hold (vs : List (mlstring × type)) (reqs : List exp) (wp_pre : List exp) (st : state) (env : sem_env) :
    «forall» vs (exp.BinOp bin_op.Imp (conj reqs) (conj wp_pre)) ∧
        ALL_DISTINCT (MAP Prod.fst vs) ∧
          conditions_hold st env reqs ∧
            strict_locals_ok vs (state.locals st) ∧
              state.locals_old st = state.locals st ∧ state.heap_old st = state.heap st ∧ state_inv st →
      conditions_hold st env wp_pre := by
  hol4 ⟨⟩ (rw_ [forall_def]
  \\ first_x_assum drule
  \\ disch_then (qspecl_then [env] mp_tac)
  \\ impl_tac
  >- fs []
  \\ strip_tac
  \\ drule eval_true_imp
  \\ rewrite_tac [eval_true_conj_every]
  \\ gvs [conditions_hold_def])

/- HOL4: locals_ok (xs ++ ys) ls ⇔ locals_ok xs ls ∧ locals_ok ys ls ∧ ALL_DISTINCT (MAP FST xs ++ MAP FST ys) -/
theorem locals_ok_append_left (xs : List (mlstring × type)) (ys : List (mlstring × type)) (ls : List (mlstring × Option value)) :
    locals_ok (APPEND xs ys) ls =
      (locals_ok xs ls ∧ locals_ok ys ls ∧ ALL_DISTINCT (APPEND (MAP Prod.fst xs) (MAP Prod.fst ys))) := by
  hol4 ⟨⟩ (eq_tac
  >- (simp_ [locals_ok_def, ALL_DISTINCT_APPEND])
  \\ simp_ [locals_ok_def, ALL_DISTINCT_APPEND]
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: strict_locals_ok xs ls ⇒ locals_ok xs ls -/
theorem strict_locals_ok_IMP_locals_ok (xs : List (mlstring × type)) (ls : List (mlstring × Option value)) :
    strict_locals_ok xs ls → locals_ok xs ls := by
  hol4 ⟨⟩ (simp_ [locals_ok_def, strict_locals_ok_def]
  \\ rw_ []
  \\ res_tac
  \\ fs [])

/- HOL4: locals_ok locals st_locals ⇒ EVERY (λn. IS_SOME (ALOOKUP st_locals n)) (MAP FST locals) -/
theorem locals_ok_is_some_alookup (locals : List (mlstring × type)) (st_locals : List (mlstring × Option value)) :
    locals_ok locals st_locals → EVERY (fun n => IS_SOME (ALOOKUP st_locals n)) (MAP Prod.fst locals) := by
  hol4 ⟨⟩ (simp_ [locals_ok_def, EVERY_MEM, MEM_MAP]
  \\ rpt strip_tac
  \\ gvs []
  \\ last_x_assum drule
  \\ rpt strip_tac
  \\ simp_ [])

/- HOL4: set xs ⊆ set ys ∧ EVERY P ys ⇒ EVERY P xs -/
theorem subset_every {α : Type} [Nonempty α] (xs : List α) (ys : List α) (P : α → Prop) :
    SUBSET (LIST_TO_SET xs) (LIST_TO_SET ys) ∧ EVERY P ys → EVERY P xs := by
  hol4 ⟨⟩ (simp_ [EVERY_MEM, SUBSET_DEF])

/- HOL4: ∀ret_names out_vs st.
    EVERY (λn. IS_SOME (ALOOKUP st.locals n)) ret_names ∧ LENGTH out_vs = LENGTH ret_names ∧
    locals_inv st.heap st.locals ∧ EVERY (value_inv st.heap) out_vs ⇒
    ∃l. assi_values st env (MAP VarLhs ret_names) out_vs (st with locals := l) ∧
        ALOOKUP l = ALOOKUP (REVERSE (ZIP (ret_names,MAP SOME out_vs)) ++ st.locals) ∧ locals_inv st.heap l -/
theorem IMP_assi_values (env : sem_env) (ret_names : List mlstring) (out_vs : List value) (st : state) :
    EVERY (fun n => IS_SOME (ALOOKUP (state.locals st) n)) ret_names ∧
        LENGTH out_vs = LENGTH ret_names ∧
          locals_inv (state.heap st) (state.locals st) ∧ EVERY (value_inv (state.heap st)) out_vs →
      ∃ l,
        assi_values st env (MAP lhs_exp.VarLhs ret_names) out_vs { st with locals := l } ∧
          ALOOKUP l = ALOOKUP (APPEND (REVERSE (ZIP (ret_names, MAP some out_vs))) (state.locals st)) ∧
            locals_inv (state.heap st) l := by
  hol4 ⟨ret_names out_vs st⟩ (Induct
  >- (gvs [assi_values_def, assign_values_def, state_component_equality])
  \\ (qx_gen_tac n
      \\ qx_gen_tac out_vs
      \\ qx_gen_tac st)
  \\ rpt strip_tac
  \\ namedCases_on (out_vs) ["", "v out_vs'"]
  \\ gvs []
  \\ irule_at assi_values_cons
  \\ drule_all is_some_alookup_update_local
  \\ disch_then (choose l mp_tac)
  \\ strip_tac
  \\ simp_ [PULL_EXISTS]
  \\ irule_at assi_value_VarLhs
  \\ qexists_tac { st with locals := l }
  \\ last_x_assum (qspecl_then [out_vs', { st with locals := l }] mp_tac)
  \\ simp_ []
  \\ impl_tac
  >- (gvs [EVERY_MEM]
      \\ rpt strip_tac
      \\ CASE_TAC
      \\ gvs [])
  \\ disch_then (choose l₁ mp_tac)
  \\ strip_tac
  \\ first_x_assum irule_at
  \\ gvs []
  \\ fs [GSYM APPEND_ASSOC, APPEND]
  \\ irule ALOOKUP_APPEND_same_prefix
  \\ simp_ [])

/- HOL4: ∀ret_names out_vs st.
    EVERY (λn. IS_SOME (ALOOKUP st.locals n)) ret_names ∧ ALL_DISTINCT ret_names ∧ LENGTH out_vs = LENGTH ret_names ∧ locals_inv st.heap st.locals ∧
    EVERY (value_inv st.heap) out_vs ⇒
    ∃l. assi_values st env (MAP VarLhs ret_names) out_vs (st with locals := l) ∧ ALOOKUP l = ALOOKUP (ZIP (ret_names,MAP SOME out_vs) ++ st.locals) ∧
        locals_inv st.heap l -/
theorem IMP_assi_values_distinct (env : sem_env) (ret_names : List mlstring) (out_vs : List value) (st : state) :
    EVERY (fun n => IS_SOME (ALOOKUP (state.locals st) n)) ret_names ∧
        ALL_DISTINCT ret_names ∧
          LENGTH out_vs = LENGTH ret_names ∧
            locals_inv (state.heap st) (state.locals st) ∧ EVERY (value_inv (state.heap st)) out_vs →
      ∃ l,
        assi_values st env (MAP lhs_exp.VarLhs ret_names) out_vs { st with locals := l } ∧
          ALOOKUP l = ALOOKUP (APPEND (ZIP (ret_names, MAP some out_vs)) (state.locals st)) ∧ locals_inv (state.heap st) l := by
  hol4 ⟨ret_names out_vs st⟩ (rpt strip_tac
  \\ drule_all IMP_assi_values
  \\ dep_rewrite [alookup_distinct_reverse_append]
  \\ simp_ [MAP_ZIP])

/- HOL4: ∀xs n. n ∈ freevars (conj xs) ⇒ ∃x. MEM x xs ∧ n ∈ freevars x -/
theorem IN_freevars_conj (xs : List exp) (n : mlstring) :
    IN n (freevars (conj xs)) → ∃ x, MEM x xs ∧ IN n (freevars x) := by
  hol4 ⟨xs n⟩ (recInduct conj_ind
  \\ rw_ [conj_def]
  \\ fs [freevars_def, freevars_aux_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ simp_ [DNF_ss]
  \\ res_tac
  \\ gvs []
  \\ metis_tac [])

/- HOL4: ∀xs. no_Old b (conj xs) ⇔ EVERY (no_Old b) xs -/
theorem no_Old_conj (b : Prop) (xs : List exp) : no_Old b (conj xs) = EVERY (no_Old b) xs := by
  hol4 ⟨xs⟩ (recInduct conj_ind
  \\ rw_ [conj_def]
  \\ fs [no_Old_def])

/- HOL4: ∀xs. no_Prev b (conj xs) ⇔ EVERY (no_Prev b) xs -/
theorem no_Prev_conj (b : Prop) (xs : List exp) : no_Prev b (conj xs) = EVERY (no_Prev b) xs := by
  hol4 ⟨xs⟩ (recInduct conj_ind
  \\ rw_ [conj_def]
  \\ fs [no_Prev_def])

/- HOL4: ∀x y. no_Prev b (imp x y) ⇔ no_Prev b x ∧ no_Prev b y -/
theorem no_Prev_imp (b : Prop) (x : exp) (y : exp) :
    no_Prev b (exp.BinOp bin_op.Imp x y) = (no_Prev b x ∧ no_Prev b y) := by
  hol4 ⟨x y⟩ (simp_ [no_Prev_def])

/- HOL4: ∀x. no_Prev b (not x) ⇔ no_Prev b x -/
theorem no_Prev_not (b : Prop) (x : exp) : no_Prev b (exp.UnOp un_op.Not x) = no_Prev b x := by
  hol4 ⟨x⟩ (simp_ [no_Prev_def])

/- HOL4: eval_exp (st with clock := ck) = eval_exp st -/
theorem eval_exp_with_clock (ck : Nat) (st : state) : eval_exp { st with clock := ck } = eval_exp st := by
  hol4 ⟨⟩ (gvs [FUN_EQ_THM, eval_exp_def])

/- HOL4: ∀es vs st. evaluate_exps st env es = (st',Rval vs) ⇒ LIST_REL (eval_exp st env) es vs -/
theorem evaluate_exps_eval_exp (env : sem_env) (st' : state) (es : List exp) (vs : List value) (st : state) :
    evaluate_exps st env es = (st', exp_result.Rval vs) → LIST_REL (eval_exp st env) es vs := by
  hol4 ⟨es vs st⟩ (Induct
  >- (gvs [evaluate_exp_def])
  \\ (qx_gen_tac e
      \\ qx_gen_tac vs
      \\ qx_gen_tac st)
  \\ simp_ [evaluate_exp_def]
  \\ namedCases_on (evaluate_exp st env e) ["st₁ r"]
  \\ gvs []
  \\ namedCases_on (r) ["v", "err"]
  \\ gvs []
  \\ namedCases_on (evaluate_exps st₁ env es) ["st₂ r"]
  \\ gvs []
  \\ namedCases_on (r) ["v", "err"]
  \\ gvs []
  \\ rpt strip_tac
  \\ gvs []
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs []
  \\ last_x_assum (also drule (plain disch_then assume_tac))
  \\ gvs [eval_exp_with_clock]
  \\ simp_ [eval_exp_def]
  \\ qexists_tac st.clock
  \\ qexists_tac ck
  \\ Cases_on st
  \\ gvs [])

/- HOL4: eval_true st env (Let (ZIP (ns,exps)) p) ∧ LENGTH exps = LENGTH ns ⇒ ∃vs. LIST_REL (eval_exp st env) exps vs -/
theorem eval_true_Let_IMP (st : state) (env : sem_env) (ns : List mlstring) (exps : List exp) (p : exp) :
    eval_true st env (exp.Let (ZIP (ns, exps)) p) ∧ LENGTH exps = LENGTH ns → ∃ vs, LIST_REL (eval_exp st env) exps vs := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [eval_true_def, eval_exp_def, evaluate_exp_def, AllCaseEqs, UNZIP_MAP, MAP_ZIP]
  \\ (drule evaluate_exps_eval_exp
      \\ disch_then assume_tac)
  \\ gvs [eval_exp_with_clock]
  \\ first_x_assum irule_at)

/- HOL4: ∀es st env. evaluate_rhs_exps st env (MAP ExpRhs es) = evaluate_exps st env es -/
theorem evaluate_rhs_exps_exprhs_eq (es : List exp) (st : state) (env : sem_env) :
    evaluate_rhs_exps st env (MAP rhs_exp.ExpRhs es) = evaluate_exps st env es := by
  hol4 ⟨es st env⟩ (Induct
  >- (simp_ [evaluate_rhs_exps_def, evaluate_exp_def])
  \\ (qx_gen_tac e
      \\ qx_gen_tac st
      \\ qx_gen_tac env)
  \\ simp_ [evaluate_rhs_exps_def, evaluate_exp_def, evaluate_rhs_exp_def])

/- HOL4: LIST_REL (eval_exp st env) exps vs ⇒ eval_rhs_exps st env (MAP ExpRhs exps) st vs -/
theorem IMP_eval_rhs_exps_MAP_ExpRhs (st : state) (env : sem_env) (exps : List exp) (vs : List value) :
    LIST_REL (eval_exp st env) exps vs → eval_rhs_exps st env (MAP rhs_exp.ExpRhs exps) st vs := by
  hol4 ⟨⟩ (strip_tac
  \\ drule eval_exp_evaluate_exps
  \\ simp_ [eval_rhs_exps_def, evaluate_rhs_exps_exprhs_eq])

/- HOL4: eval_exp st2 env e v ∧ (∀ck. st3 with clock := ck = st2 with clock := ck) ⇒ eval_exp st3 env e v -/
theorem eval_exp_swap_state (st2 : state) (env : sem_env) (e : exp) (v : value) (st3 : state) :
    (eval_exp st2 env e v ∧ ∀ (ck : Nat), { st3 with clock := ck } = { st2 with clock := ck }) → eval_exp st3 env e v := by
  hol4 ⟨⟩ (simp_ [eval_exp_def])

/- HOL4: ∀xs vs. conj (MAP (wrap_Old vs) xs) = wrap_Old vs (conj xs) -/
theorem conj_MAP_wrap_Old (xs : List exp) (vs : mlstring → Prop) :
    conj (MAP (wrap_Old vs) xs) = wrap_Old vs (conj xs) := by
  hol4 ⟨xs vs⟩ (recInduct conj_ind
  \\ fs [conj_def, wrap_Old_def])

/- HOL4: do_cond v x₀ x₁ = NONE ⇒ do_cond v y₀ y₁ = NONE -/
theorem do_cond_none (v : value) (x₀ : exp) (x₁ : exp) (y₀ : exp) (y₁ : exp) :
    do_cond v x₀ x₁ = none → do_cond v y₀ y₁ = none := by
  hol4 ⟨⟩ (Cases_on v
  \\ gvs [do_cond_def])

/- HOL4: FST ∘ (λ(x,y). (x,f y)) = FST -/
theorem fst_lambda {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (f : β → γ) :
    ((Prod.fst : α × γ → α) ∘ fun (x, y) => (x, f y) : α × β → α) = Prod.fst := by
  hol4 ⟨⟩ (simp_ [FUN_EQ_THM]
  \\ Cases
  \\ simp_ [])

/- HOL4: SND ∘ (λ(x,y). (x,f y)) = f ∘ SND -/
theorem snd_lambda {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (f : β → γ) :
    ((Prod.snd : α × γ → γ) ∘ fun (x, y) => (x, f y) : α × β → γ) = f ∘ Prod.snd := by
  hol4 ⟨⟩ (simp_ [FUN_EQ_THM]
  \\ Cases
  \\ simp_ [])

/- HOL4: ∀A B x. LENGTH A = LENGTH B ∧ MEM x A ⇒ ∃v. ALOOKUP (ZIP (A,B)) x = SOME v -/
theorem ALOOKUP_ZIP_SOME {β α : Type} [Nonempty β] [Nonempty α] (A : List α) (B : List β) (x : α) :
    LENGTH A = LENGTH B ∧ MEM x A → ∃ v, ALOOKUP (ZIP (A, B)) x = some v := by
  hol4 ⟨A B x⟩ (rpt strip_tac
  \\ Cases_on (ALOOKUP (ZIP (A,B)) x)
  \\ gvs [ALOOKUP_ZIP_FAIL])

/- HOL4: index_array (st with locals := l) arr idx = index_array st arr idx -/
theorem index_array_with_locals (l : List (mlstring × Option value)) (st : state) (arr : value) (idx : value) :
    index_array { st with locals := l } arr idx = index_array st arr idx := by
  hol4 ⟨⟩ (gvs [index_array_def])

/- HOL4: set_up_call (st with <|clock := ck; locals := l|>) in_ns in_vs outs = set_up_call (st with clock := ck) in_ns in_vs outs -/
theorem set_up_call_with_clock_locals (ck : Nat) (l : List (mlstring × Option value)) (st : state) (in_ns : List mlstring) (in_vs : List value) (outs : List mlstring) :
    set_up_call { st with clock := ck, locals := l } in_ns in_vs outs =
      set_up_call { st with clock := ck } in_ns in_vs outs := by
  hol4 ⟨⟩ (gvs [set_up_call_def])

/- HOL4: ∀A B x. LENGTH A = LENGTH B ∧ ¬MEM x A ⇒ ALOOKUP (ZIP (A,B)) x = NONE -/
theorem not_mem_alookup_zip_none {β α : Type} [Nonempty β] [Nonempty α] (A : List α) (B : List β) (x : α) :
    LENGTH A = LENGTH B ∧ ¬MEM x A → ALOOKUP (ZIP (A, B)) x = none := by
  hol4 ⟨⟩ (strip_tac
  \\ simp_ [ALOOKUP_ZIP_FAIL])

/- HOL4: helper -/
theorem wrap_Old_Let (vs : mlstring → Prop) (binds : List (mlstring × exp)) (body : exp) :
    wrap_Old vs (exp.Let binds body) =
      exp.Let (MAP (fun x => (x.1, wrap_Old vs x.2)) binds) (wrap_Old (DIFF vs (LIST_TO_SET (MAP Prod.fst binds))) body) := by
  hol4 ⟨⟩ (rw_ [wrap_Old])

/- HOL4: helper -/
-- HOL4's induction hypothesis, as definitions: `l` replaces the locals and `wrap_Old` reads the old ones
def wrap_rel (nss : mlstring → Prop) (st : state) (l : List (mlstring × Option value)) : Prop :=
  (∀ (n : mlstring), IN n nss → ∃ v, read_local st.locals_old n = some v ∧ ALOOKUP l n = some (some v)) ∧
    ∀ (n : mlstring), ¬IN n nss → ALOOKUP l n = ALOOKUP st.locals n

def wrap_ok (env : sem_env) (e : exp) : Prop :=
  ∀ (nss : mlstring → Prop) (st : state) (l : List (mlstring × Option value)),
    wrap_rel nss st l → no_Prev False e →
      evaluate_exp { st with locals := l } env e =
        ({ (evaluate_exp st env (wrap_Old nss e)).1 with locals := l }, (evaluate_exp st env (wrap_Old nss e)).2)

def wraps_ok (env : sem_env) (es : List exp) : Prop :=
  ∀ (nss : mlstring → Prop) (st : state) (l : List (mlstring × Option value)),
    wrap_rel nss st l → EVERY (no_Prev False) es →
      evaluate_exps { st with locals := l } env es =
        ({ (evaluate_exps st env (MAP (wrap_Old nss) es)).1 with locals := l },
          (evaluate_exps st env (MAP (wrap_Old nss) es)).2)

theorem wrap_rel_frame (nss : mlstring → Prop) (st : state) (l : List (mlstring × Option value)) (ck : Nat) (hs : List heap_value) :
    wrap_rel nss st l → wrap_rel nss { st with clock := ck } l ∧ wrap_rel nss { st with clock := ck, heap := hs } l := by
  hol4 ⟨⟩ (simp_ [wrap_rel])

/- HOL4: helper -/
theorem wrap_rel_push (nss : mlstring → Prop) (st : state) (l : List (mlstring × Option value))
    (bs : List (mlstring × Option value)) (xs : List mlstring) :
    wrap_rel nss st l ∧ (∀ n, MEM n xs = MEM n (MAP Prod.fst bs)) →
      wrap_rel (DIFF nss (LIST_TO_SET xs)) { st with locals := APPEND bs st.locals } (APPEND bs l) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ fs [wrap_rel, ALOOKUP_APPEND]
  \\ conj_tac
  \\ qx_gen_tac n
  \\ namedCases_on (ALOOKUP bs n) ["", "v"]
  \\ fs [ALOOKUP_NONE]
  \\ rw_ []
  \\ gvs [])

/- HOL4: helper -/
theorem wraps_ok_forall (env : sem_env) (es : List exp) :
    (∀ e, MEM e es → wrap_ok env e) → wraps_ok env es := by
  hol4 ⟨es⟩ (Induct
  >- (simp_ [wraps_ok, evaluate_exp_def])
  \\ qx_gen_tac e
  \\ qx_gen_tac es
  \\ rpt strip_tac
  \\ fs [wraps_ok]
  \\ rpt strip_tac
  \\ fs [wrap_ok, evaluate_exp_def]
  \\ first_x_assum (qspecl_then [nss, st, l] mp_tac)
  \\ simp_ []
  \\ strip_tac
  \\ namedCases_on (evaluate_exp st env (wrap_Old nss e)) ["st1 r1"]
  \\ namedCases_on (r1) ["v", "err"]
  \\ simp_ []
  \\ hol_have (wrap_rel nss st1 l) by_
       (imp_res_tac evaluate_exp_with_clock
        \\ gvs [wrap_rel])
  \\ first_x_assum (qspecl_then [nss, st1, l] mp_tac)
  \\ simp_ []
  \\ strip_tac
  \\ namedCases_on (evaluate_exps st1 env (MAP (wrap_Old nss) es)) ["st2 r2"]
  \\ namedCases_on (r2) ["vs", "err"]
  \\ simp_ [])

/- HOL4: helper -/
theorem wrap_ok_FunCall (env : sem_env) (name : mlstring) (args : List exp) :
    wraps_ok env args → wrap_ok env (exp.FunCall name args) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ fs [wraps_ok, wrap_ok]
  \\ rpt strip_tac
  \\ fs [no_Prev_def]
  \\ simp_ [wrap_Old, evaluate_exp_def]
  \\ namedCases_on (dafny_semanticPrimitives.get_member name env.prog) ["", "mem"]
  \\ simp_ []
  \\ Cases_on mem
  \\ simp_ []
  \\ first_x_assum (qspecl_then [nss, st, l] mp_tac)
  \\ simp_ []
  \\ strip_tac
  \\ namedCases_on (evaluate_exps st env (MAP (wrap_Old nss) args)) ["st1 r1"]
  \\ imp_res_tac evaluate_exp_with_clock
  \\ namedCases_on (r1) ["in_vs", "err"]
  \\ gvs [set_up_call_with_clock_locals]
  \\ CASE_TAC
  \\ simp_ [restore_caller_def]
  \\ CASE_TAC
  \\ simp_ []
  \\ CASE_TAC
  \\ simp_ [])

/- HOL4: helper -/
theorem wrap_ok_Forall (env : sem_env) (vn : mlstring) (vt : type) (body : exp) :
    wrap_ok env body → wrap_ok env (exp.Forall (vn, vt) body) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ fs [wrap_ok]
  \\ rpt strip_tac
  \\ fs [no_Prev_def]
  \\ simp_ [wrap_Old, evaluate_exp_def]
  \\ hol_have (∀ u, Prod.snd (evaluate_exp (push_local { st with locals := l } vn u) env body) = Prod.snd (evaluate_exp (push_local st vn u) env (wrap_Old (DELETE nss vn) body))) by_
   (gen_tac
    \\ hol_have (wrap_rel (DELETE nss vn) (push_local st vn u) ((vn, some u) :: l)) by_
     (gvs [wrap_rel, push_local_def]
      \\ rw_ []
      \\ gvs [])
    \\ first_x_assum (qspecl_then [DELETE nss vn, push_local st vn u, (vn, some u) :: l] mp_tac)
    \\ gvs [push_local_def])
  \\ gvs [eval_forall_def])

/- HOL4: helper -/
theorem wrap_ok_Let (env : sem_env) (binds : List (mlstring × exp)) (body : exp) :
    wraps_ok env (MAP Prod.snd binds) ∧ wrap_ok env body → wrap_ok env (exp.Let binds body) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ fs [wrap_ok]
  \\ rpt strip_tac
  \\ fs [no_Prev_def]
  \\ simp_ [wrap_Old_Let, evaluate_exp_def]
  \\ simp_ [UNZIP_MAP, List.map_map, Function.comp_def]
  \\ Cases_on (ALL_DISTINCT (MAP Prod.fst binds))
  \\ simp_ []
  \\ qpat_x_assum (wraps_ok _ _) mp_tac
  \\ simp_ [wraps_ok]
  \\ disch_then (qspecl_then [nss, st, l] mp_tac)
  \\ impl_tac
  >- gvs [EVERY_MEM, MEM_MAP, PULL_EXISTS]
  \\ simp_ [List.map_map, Function.comp_def]
  \\ strip_tac
  \\ namedCases_on (evaluate_exps st env (MAP (fun x => wrap_Old nss x.snd) binds)) ["st1 r1"]
  \\ namedCases_on (r1) ["vs", "err"]
  \\ simp_ []
  \\ imp_res_tac evaluate_exps_len_eq
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs [push_locals_zip]
  \\ mp_tac_spec wrap_rel_push [nss, { st with clock := ck' }, l, REVERSE (ZIP (MAP Prod.fst binds, MAP some vs)), MAP Prod.fst binds] mp_tac
  \\ impl_tac
  >- (imp_res_tac wrap_rel_frame
      \\ gvs [MAP_ZIP, MAP_REVERSE, List.mem_reverse])
  \\ strip_tac
  \\ first_x_assum drule
  \\ simp_ []
  \\ strip_tac
  \\ namedCases_on (evaluate_exp { st with clock := ck', locals := APPEND (REVERSE (ZIP (MAP Prod.fst binds, MAP some vs))) st.locals } env (wrap_Old (DIFF nss (LIST_TO_SET (MAP Prod.fst binds))) body)) ["st2 r2"]
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs [pop_locals_def, safe_drop_def, List.drop_append, LENGTH_ZIP])

/- HOL4: helper -/
theorem wrap_ok_ForallHeap (env : sem_env) (mods : List exp) (body : exp) :
    wraps_ok env mods ∧ wrap_ok env body → wrap_ok env (exp.ForallHeap mods body) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ fs [wrap_ok]
  \\ rpt strip_tac
  \\ fs [no_Prev_def]
  \\ simp_ [wrap_Old, evaluate_exp_def]
  \\ qpat_x_assum (wraps_ok _ _) mp_tac
  \\ simp_ [wraps_ok]
  \\ disch_then (qspecl_then [nss, st, l] mp_tac)
  \\ simp_ []
  \\ strip_tac
  \\ namedCases_on (evaluate_exps st env (MAP (wrap_Old nss) mods)) ["st1 r1"]
  \\ imp_res_tac evaluate_exp_with_clock
  \\ namedCases_on (r1) ["vs", "err"]
  \\ gvs []
  \\ namedCases_on (dafny_semanticPrimitives.get_locs vs) ["", "locs"]
  \\ simp_ []
  \\ hol_have (∀ hs, Prod.snd (evaluate_exp ({ st with clock := ck', locals := l, heap := hs }) env body) = Prod.snd (evaluate_exp ({ st with clock := ck', heap := hs }) env (wrap_Old nss body))) by_
   (gen_tac
    \\ imp_res_tac wrap_rel_frame
    \\ first_x_assum (qspecl_then [nss, { st with clock := ck', heap := hs }, l] mp_tac)
    \\ simp_ [])
  \\ simp_ [eval_forall_def])

/- HOL4: helper -/
theorem wrap_ok_all (env : sem_env) (e : exp) : wrap_ok env e := by
  hol4 ⟨e⟩ (Induct
  \\ rpt gen_tac
  >~ [(List.cons head tail)]
  >- (rpt strip_tac
      \\ fs [List.mem_cons]
      \\ metis_tac [])
  >~ [(List.cons head tail)]
  >- (rpt strip_tac
      \\ fs [List.mem_cons]
      \\ metis_tac [])
  >~ [(exp.FunCall name args)]
  >- (rpt strip_tac
      \\ irule wrap_ok_FunCall
      \\ irule wraps_ok_forall
      \\ simp_ [])
  >~ [(exp.Forall q body)]
  >- (rpt strip_tac
      \\ Cases_on q
      \\ irule wrap_ok_Forall
      \\ simp_ [])
  >~ [(exp.Let vars b)]
  >- (rpt strip_tac
      \\ irule wrap_ok_Let
      \\ simp_ []
      \\ irule wraps_ok_forall
      \\ simp_ [MEM_MAP, PULL_EXISTS]
      \\ qx_gen_tac e0
      \\ qx_gen_tac n
      \\ strip_tac
      \\ first_x_assum (qspecl_then [(n, e0)] mp_tac)
      \\ simp_ [])
  >~ [(exp.ForallHeap mods t)]
  >- (rpt strip_tac
      \\ irule wrap_ok_ForallHeap
      \\ simp_ []
      \\ irule wraps_ok_forall
      \\ simp_ [])
  \\ rpt gen_tac
  \\ fs [wrap_ok]
  \\ rpt strip_tac
  \\ fs [no_Prev_def]
  >~ [(exp.Lit x)]
  >- simp_ [wrap_Old, evaluate_exp_def]
  >~ [(exp.Var vname)]
  >- (simp_ [wrap_Old, evaluate_exp_def]
      \\ Cases_on (nss vname)
      \\ gvs [wrap_rel, evaluate_exp_def, use_old_def, unuse_old_def, read_local_def]
      >- (first_x_assum drule
          \\ strip_tac
          \\ gvs [])
      \\ CASE_TAC
      \\ gvs [])
  >~ [(exp.Old b1)]
  >- (simp_ [wrap_Old, evaluate_exp_def]
      \\ first_x_assum (qspecl_then [nss, use_old st, st.locals_old] mp_tac)
      \\ impl_tac
      >- (gvs [wrap_rel, use_old_def, read_local_def, AllCaseEqs]
          \\ rw_ []
          \\ first_x_assum drule
          \\ strip_tac
          \\ gvs [])
      \\ namedCases_on (evaluate_exp (use_old st) env (wrap_Old nss b1)) ["st1 r1"]
      \\ gvs [use_old_def, unuse_old_def])
  >~ [(exp.OldHeap b2)]
  >- (simp_ [wrap_Old, evaluate_exp_def]
      \\ first_x_assum (qspecl_then [nss, use_old_heap st, l] mp_tac)
      \\ impl_tac
      >- gvs [wrap_rel, use_old_heap_def]
      \\ namedCases_on (evaluate_exp (use_old_heap st) env (wrap_Old nss b2)) ["st1 r1"]
      \\ gvs [use_old_heap_def, unuse_old_heap_def])
  \\ last_x_assum (qspecl_then [nss, st, l] mp_tac)
  \\ simp_ []
  \\ strip_tac
  >~ [(exp.UnOp uop b3)]
  >- (simp_ [wrap_Old, evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st env (wrap_Old nss b3)) ["st1 r1"]
      \\ namedCases_on (r1) ["v", "err"]
      \\ simp_ []
      \\ CASE_TAC
      \\ simp_ [])
  >~ [(exp.ArrLen b4)]
  >- (simp_ [wrap_Old, evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st env (wrap_Old nss b4)) ["st1 r1"]
      \\ namedCases_on (r1) ["v", "err"]
      \\ simp_ []
      \\ CASE_TAC
      \\ simp_ [])
  >~ [(exp.Exp_If tst thn els)]
  >- (simp_ [wrap_Old, evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st env (wrap_Old nss tst)) ["st1 r1"]
      \\ namedCases_on (r1) ["v", "err"]
      \\ simp_ []
      \\ hol_have (wrap_rel nss st1 l) by_
           (imp_res_tac evaluate_exp_with_clock
            \\ gvs [wrap_rel])
      \\ Cases_on v
      \\ simp_ [do_cond_def]
      \\ Cases_on f
      \\ simp_ []
      >- (first_x_assum (qspecl_then [nss, st1, l] mp_tac)
          \\ simp_ [])
      \\ last_x_assum (qspecl_then [nss, st1, l] mp_tac)
      \\ simp_ [])
  >~ [(exp.BinOp bop e₀ e₁)]
  >- (simp_ [wrap_Old, evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st env (wrap_Old nss e₀)) ["st1 r1"]
      \\ namedCases_on (r1) ["v", "err"]
      \\ simp_ []
      \\ hol_have (wrap_rel nss st1 l) by_
           (imp_res_tac evaluate_exp_with_clock
            \\ gvs [wrap_rel])
      \\ namedCases_on (dafny_semanticPrimitives.do_sc bop v) ["", "w", ""]
      \\ simp_ []
      \\ first_x_assum (qspecl_then [nss, st1, l] mp_tac)
      \\ simp_ []
      \\ strip_tac
      \\ namedCases_on (evaluate_exp st1 env (wrap_Old nss e₁)) ["st2 r2"]
      \\ namedCases_on (r2) ["w", "err"]
      \\ simp_ []
      \\ CASE_TAC
      \\ simp_ [])
  >~ [(exp.ArrSel arr idx)]
  >- (simp_ [wrap_Old, evaluate_exp_def]
      \\ namedCases_on (evaluate_exp st env (wrap_Old nss arr)) ["st1 r1"]
      \\ namedCases_on (r1) ["v", "err"]
      \\ simp_ []
      \\ hol_have (wrap_rel nss st1 l) by_
           (imp_res_tac evaluate_exp_with_clock
            \\ gvs [wrap_rel])
      \\ first_x_assum (qspecl_then [nss, st1, l] mp_tac)
      \\ simp_ []
      \\ strip_tac
      \\ namedCases_on (evaluate_exp st1 env (wrap_Old nss idx)) ["st2 r2"]
      \\ namedCases_on (r2) ["i", "err"]
      \\ simp_ [index_array_with_locals]
      \\ CASE_TAC
      \\ simp_ []))

/- HOL4: (∀st env e' nss e st' r l.
     evaluate_exp st env e' = (st',r) ∧ e' = wrap_Old nss e ∧
     (∀n. n ∈ nss ⇒ ∃v. read_local st.locals_old n = SOME v ∧ ALOOKUP l n = SOME (SOME v)) ∧
     (∀n. n ∉ nss ⇒ ALOOKUP l n = ALOOKUP st.locals n) ∧ no_Prev F e ⇒
     evaluate_exp (st with locals := l) env e = (st' with locals := l,r)) ∧
  ∀st env es' nss es st' r l.
    evaluate_exps st env es' = (st',r) ∧ es' = MAP (wrap_Old nss) es ∧
    (∀n. n ∈ nss ⇒ ∃v. read_local st.locals_old n = SOME v ∧ ALOOKUP l n = SOME (SOME v)) ∧
    (∀n. n ∉ nss ⇒ ALOOKUP l n = ALOOKUP st.locals n) ∧ EVERY (no_Prev F) es ⇒
    evaluate_exps (st with locals := l) env es = (st' with locals := l,r) -/
theorem evaluate_exp_wrap_Old_locals :
    (∀ (st : state) (env : sem_env) (e' : exp) (nss : mlstring → Prop) (e : exp) (st' : state) (r : exp_result value)
        (l : List (mlstring × Option value)),
        evaluate_exp st env e' = (st', r) ∧
            e' = wrap_Old nss e ∧
              (∀ (n : mlstring),
                  IN n nss → ∃ v, read_local (state.locals_old st) n = some v ∧ ALOOKUP l n = some (some v)) ∧
                (∀ (n : mlstring), ¬IN n nss → ALOOKUP l n = ALOOKUP (state.locals st) n) ∧ no_Prev False e →
          evaluate_exp { st with locals := l } env e = ({ st' with locals := l }, r)) ∧
      ∀ (st : state) (env : sem_env) (es' : List exp) (nss : mlstring → Prop) (es : List exp) (st' : state)
        (r : exp_result (List value)) (l : List (mlstring × Option value)),
        evaluate_exps st env es' = (st', r) ∧
            es' = MAP (wrap_Old nss) es ∧
              (∀ (n : mlstring),
                  IN n nss → ∃ v, read_local (state.locals_old st) n = some v ∧ ALOOKUP l n = some (some v)) ∧
                (∀ (n : mlstring), ¬IN n nss → ALOOKUP l n = ALOOKUP (state.locals st) n) ∧ EVERY (no_Prev False) es →
          evaluate_exps { st with locals := l } env es = ({ st' with locals := l }, r) := by
  hol4 ⟨⟩ (conj_tac
  \\ rpt strip_tac
  \\ hol_have (wrap_rel nss st l) by_ (gvs [wrap_rel])
  >- (mp_tac_spec wrap_ok_all [env, e] mp_tac
      \\ simp_ [wrap_ok]
      \\ disch_then (qspecl_then [nss, st, l] mp_tac)
      \\ gvs [])
  \\ hol_have (wraps_ok env es) by_
       (irule wraps_ok_forall
        \\ simp_ [wrap_ok_all])
  \\ fs [wraps_ok]
  \\ first_x_assum (qspecl_then [nss, st, l] mp_tac)
  \\ gvs [])

/- HOL4: ∀ns vs n st env.
    LIST_REL (eval_exp st env) (MAP (Old ∘ Var) ns) vs ∧ MEM n ns ⇒
    ∃v. read_local st.locals_old n = SOME v ∧ ALOOKUP (ZIP (ns,MAP SOME vs) ++ st.locals) n = SOME (SOME v) -/
theorem list_rel_eval_exp_old_var (ns : List mlstring) (vs : List value) (n : mlstring) (st : state) (env : sem_env) :
    LIST_REL (eval_exp st env) (MAP (exp.Old ∘ exp.Var) ns) vs ∧ MEM n ns →
      ∃ v,
        read_local (state.locals_old st) n = some v ∧
          ALOOKUP (APPEND (ZIP (ns, MAP some vs)) (state.locals st)) n = some (some v) := by
  hol4 ⟨ns vs n st env⟩ (Induct
  \\ gvs [PULL_EXISTS]
  \\ (qx_gen_tac n'
      \\ qx_gen_tac vs
      \\ qx_gen_tac n
      \\ qx_gen_tac st
      \\ qx_gen_tac env)
  \\ namedCases_on (vs) ["", "v vs"]
  \\ rpt strip_tac
  \\ gvs []
  >- (gvs [eval_exp_def, evaluate_exp_def, use_old_def, AllCaseEqs])
  \\ CASE_TAC
  \\ gvs []
  >- (gvs [eval_exp_def, evaluate_exp_def, use_old_def, AllCaseEqs])
  \\ last_x_assum drule_all
  \\ simp_ [])

/- HOL4: eval_exp st env (wrap_Old (set ns) x) v ∧ LIST_REL (eval_exp st env) (MAP (Old ∘ Var) ns) vs ∧ no_Prev F x ⇒
  eval_exp (st with locals := ZIP (ns,MAP SOME vs) ++ st.locals) env x v -/
theorem eval_exp_wrap_Old_IMP (st : state) (env : sem_env) (ns : List mlstring) (x : exp) (v : value) (vs : List value) :
    eval_exp st env (wrap_Old (LIST_TO_SET ns) x) v ∧
        LIST_REL (eval_exp st env) (MAP (exp.Old ∘ exp.Var) ns) vs ∧ no_Prev False x →
      eval_exp { st with locals := APPEND (ZIP (ns, MAP some vs)) (state.locals st) } env x v := by
  hol4 ⟨⟩ (simp_ [eval_exp_def, PULL_EXISTS]
  \\ (qx_gen_tac ck
      \\ qx_gen_tac ck₁)
  \\ rpt strip_tac
  \\ imp_res_tac LIST_REL_LENGTH
  \\ drule evaluate_exp_wrap_Old_locals
  \\ gvs []
  \\ disch_then (qspecl_then [LIST_TO_SET ns, x, ZIP (ns, MAP some vs) ++ st.locals] mp_tac)
  \\ simp_ []
  \\ impl_tac
  >- (rpt strip_tac
      >- (drule_all list_rel_eval_exp_old_var
          \\ simp_ [])
      \\ simp_ [ALOOKUP_APPEND]
      \\ simp_ [AllCaseEqs]
      \\ disj1_tac
      \\ simp_ [ALOOKUP_ZIP_FAIL]
      \\ simp_ [])
  \\ disch_then irule_at)

/- HOL4: helper (alist$ALOOKUP_ALL_DISTINCT_EL) -/
theorem ALOOKUP_ALL_DISTINCT_EL {α β : Type} [Nonempty α] [Nonempty β] (ls : List (α × β)) (n : Nat) :
    n < ls.length ∧ ALL_DISTINCT (MAP Prod.fst ls) → ALOOKUP ls (EL n ls).1 = some (EL n ls).2 := by
  induction ls generalizing n with
  | nil => simp
  | cons p t ih =>
    intro ⟨hn, hd⟩
    obtain ⟨hx, ht⟩ : ¬MEM p.1 (MAP Prod.fst t) ∧ ALL_DISTINCT (MAP Prod.fst t) := by simpa [ALL_DISTINCT] using hd
    cases n with
    | zero => simp [ALOOKUP, EL, HD]
    | succ m =>
      have hm : m < t.length := by simpa using hn
      have k := ih m ⟨hm, ht⟩
      have : p.1 ≠ (EL m t).1 := by
        intro e; apply hx; rw [e]; exact List.mem_map_of_mem (Hol4Facts.ALOOKUP_MEM _ _ _ k)
      show (if p.1 = (EL m t).1 then some p.2 else ALOOKUP t (EL m t).1) = some (EL m t).2
      rw [if_neg this]; exact k

/- HOL4: st5.locals = ZIP (ret_names,MAP SOME out_vs) ++ rest ∧ LENGTH ret_names = LENGTH out_vs ∧ ALL_DISTINCT ret_names ⇒
  LIST_REL (eval_exp st5 env) (MAP Var ret_names) out_vs -/
theorem IMP_LIST_REL_eval_exp_MAP_Var (st5 : state) (ret_names : List mlstring) (out_vs : List value) (rest : List (mlstring × Option value)) (env : sem_env) :
    state.locals st5 = APPEND (ZIP (ret_names, MAP some out_vs)) rest ∧
        LENGTH ret_names = LENGTH out_vs ∧ ALL_DISTINCT ret_names →
      LIST_REL (eval_exp st5 env) (MAP exp.Var ret_names) out_vs := by
  hol4 ⟨⟩ (rw_ [LIST_REL_EL_EQN]
  \\ gvs [EL_MAP]
  \\ gvs [eval_exp_def, evaluate_exp_def, read_local_def, AllCaseEqs]
  \\ simp_ [state_component_equality]
  \\ simp_ [ALOOKUP_APPEND, AllCaseEqs]
  \\ disj2_tac
  \\ mp_tac_spec ALOOKUP_ALL_DISTINCT_EL [(ZIP (ret_names, MAP some out_vs)), n] mp_tac
  \\ gvs [EL_ZIP, MAP_ZIP, LENGTH_ZIP])

/- HOL4: ∀xs n. n ∈ freevars (conj xs) ⇔ ∃x. MEM x xs ∧ n ∈ freevars x -/
theorem freevars_conj (xs : List exp) (n : mlstring) :
    IN n (freevars (conj xs)) = ∃ x, MEM x xs ∧ IN n (freevars x) := by
  hol4 ⟨xs n⟩ (recInduct conj_ind
  \\ fs [conj_def, freevars_def, freevars_aux_def, DNF_ss]
  \\ rw_ []
  \\ rpt (pairarg_tac
          \\ gvs []))

/- HOL4: ∀names out_vs n st.
    OPT_MMAP (read_local st.locals) names = SOME out_vs ∧ MEM n names ∧ ALL_DISTINCT names ⇒
    ∃v. ALOOKUP st.locals n = SOME v ∧ ALOOKUP (ZIP (names,MAP SOME out_vs)) n = SOME v -/
theorem read_out_lemma (names : List mlstring) (out_vs : List value) (n : mlstring) (st : state) :
    OPT_MMAP (read_local (state.locals st)) names = some out_vs ∧ MEM n names ∧ ALL_DISTINCT names →
      ∃ v, ALOOKUP (state.locals st) n = some v ∧ ALOOKUP (ZIP (names, MAP some out_vs)) n = some v := by
  hol4 ⟨names out_vs n st⟩ (Induct
  \\ simp_ [PULL_EXISTS]
  \\ (qx_gen_tac n'
      \\ qx_gen_tac out_vs
      \\ qx_gen_tac n
      \\ qx_gen_tac st)
  \\ rpt strip_tac
  \\ gvs [OPT_MMAP_def, AllCaseEqs]
  >- (gvs [read_local_def, AllCaseEqs])
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: EVERY (λx. ∃y. R x y ∧ P y) xs ⇒ ∃ys. LIST_REL R xs ys ∧ EVERY P ys -/
theorem IMP_LIST_REL_EXISTS_EVERY {β α : Type} [Nonempty β] [Nonempty α] (R : α → β → Prop) (P : β → Prop) (xs : List α) :
    EVERY (fun x => ∃ y, R x y ∧ P y) xs → ∃ ys, LIST_REL R xs ys ∧ EVERY P ys := by
  hol4 ⟨⟩ (Induct_on xs
  \\ rw_ [PULL_EXISTS]
  \\ res_tac
  \\ qexists_tac (x :: ys)
  \\ gvs [])

/- HOL4: value_same_type v (BoolV b) ⇒ v ∈ all_values BoolT -/
theorem value_same_type_bool (v : value) (b : Prop) :
    value_same_type v (value.BoolV b) → IN v (all_values type.BoolT) := by
  hol4 ⟨⟩ (Cases_on v
  \\ gvs [all_values_def])

/- HOL4: value_same_type v (IntV i) ⇒ v ∈ all_values IntT -/
theorem value_same_type_int (v : value) (i : Int) :
    value_same_type v (value.IntV i) → IN v (all_values type.IntT) := by
  hol4 ⟨⟩ (Cases_on v
  \\ gvs [all_values_def])

/- HOL4: eval_exp st env e v ∧ eval_exp st env e v' ⇒ v' = v -/
theorem eval_exp_eq_value (st : state) (env : sem_env) (e : exp) (v : value) (v' : value) :
    eval_exp st env e v ∧ eval_exp st env e v' → v' = v := by
  hol4 ⟨⟩ (gvs [eval_exp_def, PULL_EXISTS]
  \\ (qx_gen_tac ck
      \\ qx_gen_tac ck₁
      \\ qx_gen_tac ck₂
      \\ qx_gen_tac ck₃)
  \\ rpt strip_tac
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck] assume_tac)
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₂] assume_tac)
  \\ gvs [])

/- HOL4: IS_SOME x ⇔ x ≠ NONE -/
theorem is_some_none {α : Type} [Nonempty α] (x : Option α) : IS_SOME x = ¬x = none := by
  hol4 ⟨⟩ (Cases_on x
  \\ simp_ [])

/- HOL4: eval_stmt (st with locals := (n,NONE)::st.locals) env stmt st₁ ret ∧ pop_locals 1 st₁ = SOME st' ⇒
  eval_stmt st env (Dec (n,ty) stmt) st' ret -/
theorem eval_stmt_Dec (n : mlstring) (st : state) (env : sem_env) (stmt : statement) (st₁ : state) (ret : stmt_result) (st' : state) (ty : type) :
    eval_stmt { st with locals := (n, none) :: state.locals st } env stmt st₁ ret ∧ pop_locals 1 st₁ = some st' →
      eval_stmt st env (statement.Dec (n, ty) stmt) st' ret := by
  hol4 ⟨⟩ (simp_ [eval_stmt_def, PULL_EXISTS]
  \\ (qx_gen_tac ck₁
      \\ qx_gen_tac ck₂)
  \\ rpt strip_tac
  \\ qexistsl_tac [ck₁, ck₂]
  \\ simp_ [evaluate_stmt_def]
  \\ simp_ [declare_local_def]
  \\ gvs [pop_locals_def, AllCaseEqs])

/- HOL4: eval_stmt st env stmt st' ret ⇒ MAP FST st'.locals = MAP FST st.locals -/
theorem eval_stmt_locals (st : state) (env : sem_env) (stmt : statement) (st' : state) (ret : stmt_result) :
    eval_stmt st env stmt st' ret → MAP Prod.fst (state.locals st') = MAP Prod.fst (state.locals st) := by
  hol4 ⟨⟩ (simp_ [eval_stmt_def]
  \\ rpt strip_tac
  \\ imp_res_tac evaluate_stmt_locals
  \\ gvs [state_component_equality])

/- HOL4: eval_measure (st with locals := xs) env (wrap_old r_es) = eval_measure st env (wrap_old r_es) -/
theorem eval_measure_with_locals_wrap_old (xs : List (mlstring × Option value)) (st : state) (env : sem_env) (r_es : Nat × List exp) :
    eval_measure { st with locals := xs } env (wrap_old r_es) = eval_measure st env (wrap_old r_es) := by
  hol4 ⟨⟩ (namedCases_on (r_es) ["r es"]
  \\ simp_ [wrap_old_def]
  \\ simp_ [eval_measure_def, eval_decreases_def]
  \\ irule MAP_CONG
  \\ simp_ [MEM_MAP]
  \\ rpt strip_tac
  \\ gvs []
  \\ simp_ [evaluate_exp_num_def, evaluate_exp_total_def]
  \\ rpt AP_THM_TAC
  \\ rpt AP_TERM_TAC
  \\ simp_ [FUN_EQ_THM]
  \\ rpt strip_tac
  \\ irule iff_of_eq
  \\ irule eval_exp_old_eq_2
  \\ simp_ [])

/- HOL4: locals_ok xs ys ∧ ¬MEM n (MAP FST xs) ⇒ locals_ok ((n,ty)::xs) ((n,NONE)::ys) -/
theorem locals_ok_cons_none (xs : List (mlstring × type)) (ys : List (mlstring × Option value)) (n : mlstring) (ty : type) :
    locals_ok xs ys ∧ ¬MEM n (MAP Prod.fst xs) → locals_ok ((n, ty) :: xs) ((n, none) :: ys) := by
  hol4 ⟨⟩ (simp_ [locals_ok_def]
  \\ rpt strip_tac
  \\ gvs []
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: locals_ok xs ys ∧ ¬MEM n (MAP FST xs) ∧ v ∈ all_values ty ⇒ locals_ok ((n,ty)::xs) ((n,SOME v)::ys) -/
theorem locals_ok_cons_some (xs : List (mlstring × type)) (ys : List (mlstring × Option value)) (n : mlstring) (v : value) (ty : type) :
    locals_ok xs ys ∧ ¬MEM n (MAP Prod.fst xs) ∧ IN v (all_values ty) →
      locals_ok ((n, ty) :: xs) ((n, some v) :: ys) := by
  hol4 ⟨⟩ (simp_ [locals_ok_def]
  \\ rpt strip_tac
  \\ gvs []
  \\ CASE_TAC
  \\ gvs []
  \\ drule MEM_MAP_FST
  \\ simp_ [])

/- HOL4: ∀xs ys n v. MAP FST xs = MAP FST ys ∧ ALOOKUP ys n = SOME v ⇒ ∃v'. ALOOKUP xs n = SOME v' -/
theorem map_fst_alookup_some {β α : Type} [Nonempty β] [Nonempty α] (xs : List (α × β)) (ys : List (α × β)) (n : α) (v : β) :
    MAP Prod.fst xs = MAP Prod.fst ys ∧ ALOOKUP ys n = some v → ∃ v', ALOOKUP xs n = some v' := by
  hol4 ⟨xs ys n v⟩ (Induct
  \\ gvs []
  \\ (qx_gen_tac x
      \\ qx_gen_tac y
      \\ qx_gen_tac ys
      \\ qx_gen_tac n
      \\ qx_gen_tac v)
  \\ rpt strip_tac
  \\ namedCases_on (ys) ["", "z ys'"]
  \\ gvs []
  \\ Cases_on z
  \\ gvs [ALOOKUP]
  \\ CASE_TAC
  \\ gvs []
  \\ last_x_assum irule
  \\ simp_ []
  \\ qexists_tac ys'
  \\ simp_ [])

/- HOL4: locals_ok ((n,ty)::xs) ys ∧ locals_ok xs zs ∧ ¬MEM n (MAP FST xs) ∧ MAP FST ys = n::MAP FST zs ⇒ locals_ok xs (DROP 1 ys) -/
theorem locals_ok_cons_drop (n : mlstring) (ty : type) (xs : List (mlstring × type)) (ys : List (mlstring × Option value)) (zs : List (mlstring × Option value)) :
    locals_ok ((n, ty) :: xs) ys ∧
        locals_ok xs zs ∧ ¬MEM n (MAP Prod.fst xs) ∧ MAP Prod.fst ys = n :: MAP Prod.fst zs →
      locals_ok xs (DROP 1 ys) := by
  hol4 ⟨⟩ (simp_ [locals_ok_def]
  \\ rpt strip_tac
  \\ simp_ []
  \\ (rename1 (MEM (n',ty') _))
  \\ last_x_assum (qspecl_then [n', ty'] mp_tac)
  \\ simp_ []
  \\ rpt strip_tac
  \\ namedCases_on (ys) ["", "y ys'"]
  \\ simp_ []
  \\ Cases_on y
  \\ gvs [AllCaseEqs]
  \\ drule MEM_MAP_FST
  \\ gvs [])

/- HOL4: EVERY (λe. n ∉ freevars e) es ∧ conditions_hold (st with locals := xs) env es ⇒ conditions_hold (st with locals := (n,v)::xs) env es -/
theorem conditions_hold_cons_not_free (n : mlstring) (es : List exp) (xs : List (mlstring × Option value)) (st : state) (env : sem_env) (v : Option value) :
    EVERY (fun e => ¬IN n (freevars e)) es ∧ conditions_hold { st with locals := xs } env es →
      conditions_hold { st with locals := (n, v) :: xs } env es := by
  hol4 ⟨⟩ (simp_ [conditions_hold_def]
  \\ simp_ [EVERY_MEM]
  \\ rpt strip_tac
  \\ last_x_assum (also drule (plain disch_then assume_tac))
  \\ last_x_assum (also drule (plain disch_then assume_tac))
  \\ gvs [eval_true_def]
  \\ irule eval_exp_freevars_lemma
  \\ first_x_assum irule_at
  \\ simp_ []
  \\ rpt strip_tac
  \\ CASE_TAC
  \\ gvs [ALOOKUP])

/- HOL4: EVERY (λe. n ∉ freevars e) es ∧ conditions_hold st env es ∧ MAP FST st.locals = n::ys ⇒ conditions_hold (st with locals := DROP 1 st.locals) env es -/
theorem conditions_hold_cons_drop (n : mlstring) (es : List exp) (st : state) (env : sem_env) (ys : List mlstring) :
    EVERY (fun e => ¬IN n (freevars e)) es ∧ conditions_hold st env es ∧ MAP Prod.fst (state.locals st) = n :: ys →
      conditions_hold { st with locals := DROP 1 (state.locals st) } env es := by
  hol4 ⟨⟩ (simp_ [conditions_hold_def]
  \\ simp_ [EVERY_MEM]
  \\ rpt strip_tac
  \\ namedCases_on (st.locals) ["", "x xs"]
  \\ gvs []
  \\ namedCases_on (x) ["n v"]
  \\ gvs []
  \\ last_x_assum (also drule (plain disch_then assume_tac))
  \\ last_x_assum (also drule (plain disch_then assume_tac))
  \\ gvs [eval_true_def]
  \\ irule eval_exp_freevars_lemma
  \\ qexists_tac (st.locals)
  \\ simp_ []
  \\ rpt strip_tac
  \\ CASE_TAC
  \\ gvs []
  \\ Cases_on st
  \\ gvs [])

/- HOL4: ALL_DISTINCT (MAP FST xs ++ MAP FST ys) ⇒ ALOOKUP (xs ++ ys) = ALOOKUP (ys ++ xs) -/
theorem ALOOKUP_append_distinct {β α : Type} [Nonempty β] [Nonempty α] (xs : List (α × β)) (ys : List (α × β)) :
    ALL_DISTINCT (APPEND (MAP Prod.fst xs) (MAP Prod.fst ys)) → ALOOKUP (APPEND xs ys) = ALOOKUP (APPEND ys xs) := by
  hol4 ⟨⟩ (simp_ [FUN_EQ_THM]
  \\ rpt strip_tac
  \\ simp_ [ALOOKUP_APPEND]
  \\ rpt CASE_TAC
  \\ gvs []
  \\ gvs [ALL_DISTINCT_APPEND]
  \\ qpat_x_assum (ALOOKUP xs _ = _) assume_tac
  \\ imp_res_tac ALOOKUP_MEM_FST
  \\ gvs [])

/- HOL4: MEM n (MAP FST xs) ⇒ ALOOKUP (xs ++ ys) n = ALOOKUP xs n -/
theorem MEM_MAP_FST_ALOOKUP {β α : Type} [Nonempty β] [Nonempty α] (n : α) (xs : List (α × β)) (ys : List (α × β)) :
    MEM n (MAP Prod.fst xs) → ALOOKUP (APPEND xs ys) n = ALOOKUP xs n := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ [ALOOKUP_APPEND]
  \\ CASE_TAC
  \\ gvs []
  \\ gvs [ALOOKUP_NONE])

/- HOL4: ∀xs cnt n val. MEM n xs ∧ LENGTH xs = cnt ⇒ ALOOKUP (ZIP (xs,REPLICATE cnt val)) n = SOME val -/
theorem ALOOKUP_ZIP_REPLICATE {β α : Type} [Nonempty β] [Nonempty α] (xs : List α) (cnt : Nat) (n : α) (val : β) :
    MEM n xs ∧ LENGTH xs = cnt → ALOOKUP (ZIP (xs, REPLICATE cnt val)) n = some val := by
  hol4 ⟨xs cnt n val⟩ (Induct
  \\ gvs []
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: ALOOKUP xs = ALOOKUP ys ⇒ (locals_ok ls xs ⇔ locals_ok ls ys) -/
theorem ALOOKUP_locals_ok_eq (xs : List (mlstring × Option value)) (ys : List (mlstring × Option value)) (ls : List (mlstring × type)) :
    ALOOKUP xs = ALOOKUP ys → locals_ok ls xs = locals_ok ls ys := by
  hol4 ⟨⟩ (gvs [locals_ok_def])

/- HOL4: locals_ok ls ys ∧ (∀n ty. MEM (n,ty) ls ∧ MEM n (MAP FST xs) ⇒ ∃oval. ALOOKUP xs n = SOME oval ∧ ∀val. oval = SOME val ⇒ val ∈ all_values ty) ⇒
  locals_ok ls (xs ++ ys) -/
theorem locals_ok_append_right (ls : List (mlstring × type)) (ys : List (mlstring × Option value)) (xs : List (mlstring × Option value)) :
    (locals_ok ls ys ∧
        ∀ (n : mlstring) (ty : type),
          MEM (n, ty) ls ∧ MEM n (MAP Prod.fst xs) →
            ∃ oval, ALOOKUP xs n = some oval ∧ ∀ (val : value), oval = some val → IN val (all_values ty)) →
      locals_ok ls (APPEND xs ys) := by
  hol4 ⟨⟩ (simp_ [locals_ok_def]
  \\ rpt strip_tac
  \\ simp_ [ALOOKUP_APPEND]
  \\ CASE_TAC
  \\ gvs []
  \\ (drule ALOOKUP_MEM_FST
      \\ disch_then assume_tac)
  \\ rpt strip_tac
  \\ gvs []
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: value_has_type ty val ⇔ val ∈ all_values ty -/
theorem value_has_type_eq_all_values (ty : type) (val : value) :
    value_has_type ty val = IN val (all_values ty) := by
  hol4 ⟨⟩ (Cases_on ty
  \\ Cases_on val
  \\ simp_ [value_has_type_def, all_values_def])

/- HOL4: arr ∈ all_values (ArrT ty) ∧ idx ∈ all_values IntT ∧ index_array st arr idx = SOME val ∧ value_inv st.heap arr ∧ heap_inv st.heap ⇒ val ∈ all_values ty -/
theorem index_array_all_values (arr : value) (ty : type) (idx : value) (st : state) (val : value) :
    IN arr (all_values (type.ArrT ty)) ∧
        IN idx (all_values type.IntT) ∧
          index_array st arr idx = some val ∧ value_inv (state.heap st) arr ∧ heap_inv (state.heap st) →
      IN val (all_values ty) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [index_array_def, all_values_def, val_to_num_def, value_inv_def, heap_inv_def, AllCaseEqs]
  \\ first_x_assum drule_all
  \\ Cases_on x''
  \\ Cases_on val
  \\ gvs [all_values_def])

/- HOL4: value_inv heap (BoolV b) -/
theorem value_inv_boolv (heap : List heap_value) (b : Prop) : value_inv heap (value.BoolV b) := by
  hol4 ⟨⟩ (simp_ [value_inv_def])

/- HOL4: value_inv heap (IntV b) -/
theorem value_inv_intv (heap : List heap_value) (b : Int) : value_inv heap (value.IntV b) := by
  hol4 ⟨⟩ (simp_ [value_inv_def])

/- HOL4: value_inv heap (ArrV len loc ty) ∧ LLOOKUP heap loc = SOME (HArr arr ty') ∧ LLOOKUP arr idx = SOME v ∧ heap_inv heap ⇒ value_inv heap v ∧ value_has_type ty v -/
theorem arrv_idx_heap_inv (heap : List heap_value) (len : Nat) (loc : Nat) (ty : type) (arr : List value) (ty' : type) (idx : Nat) (v : value) :
    value_inv heap (value.ArrV len loc ty) ∧
        oEL loc heap = some (heap_value.HArr arr ty') ∧ oEL idx arr = some v ∧ heap_inv heap →
      value_inv heap v ∧ value_has_type ty v := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ qpat_x_assum (value_inv _ _) mp_tac
  \\ rewrite_tac [value_inv_def]
  \\ strip_tac
  \\ gvs []
  \\ gvs [heap_inv_def]
  \\ last_x_assum drule_all
  \\ simp_ [])

/- HOL4: read_local st.locals name = SOME v ∧ state_inv st ⇒ value_inv st.heap v -/
theorem read_local_value_inv (st : state) (name : mlstring) (v : value) :
    read_local (state.locals st) name = some v ∧ state_inv st → value_inv (state.heap st) v := by
  hol4 ⟨⟩ (simp_ [state_inv_def, locals_inv_def, EVERY_MEM, read_local_def, AllCaseEqs]
  \\ rpt strip_tac
  \\ drule ALOOKUP_MEM
  \\ strip_tac
  \\ first_x_assum drule
  \\ simp_ [])

/- HOL4: (∀st env e st' v. evaluate_exp st env e = (st',Rval v) ∧ state_inv st ∧ can_get_type e ⇒ state_inv st' ∧ value_inv st.heap v) ∧
  ∀st env es st' vs. evaluate_exps st env es = (st',Rval vs) ∧ state_inv st ∧ EVERY (λe. can_get_type e) es ⇒ state_inv st' ∧ EVERY (value_inv st.heap) vs -/
theorem evaluate_exp_value_inv :
    (∀ (st : state) (env : sem_env) (e : exp) (st' : state) (v : value),
        evaluate_exp st env e = (st', exp_result.Rval v) ∧ state_inv st ∧ can_get_type e →
          state_inv st' ∧ value_inv (state.heap st) v) ∧
      ∀ (st : state) (env : sem_env) (es : List exp) (st' : state) (vs : List value),
        evaluate_exps st env es = (st', exp_result.Rval vs) ∧ state_inv st ∧ EVERY (fun e => can_get_type e) es →
          state_inv st' ∧ EVERY (value_inv (state.heap st)) vs := by
  hol4 ⟨⟩ (recInduct evaluate_exp_ind
  \\ rpt conj_tac
  \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  >~ [(exp.Lit l)]
  >- (gvs [evaluate_exp_def, value_inv_def, lit_to_val_def]
      \\ Cases_on l
      \\ gvs [])
  >~ [(exp.Var name)]
  >- (gvs [evaluate_exp_def, AllCaseEqs]
      \\ drule_all read_local_value_inv
      \\ simp_ [])
  >~ [(exp.Exp_If tst thn els)]
  >- (gvs [evaluate_exp_def, can_get_type_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ imp_res_tac do_cond_some_cases
      \\ gvs [])
  >~ [(exp.UnOp uop e)]
  >- (gvs [evaluate_exp_def, can_get_type_def, AllCaseEqs]
      \\ gvs [oneline do_uop_def, AllCaseEqs]
      \\ rewrite_tac [value_inv_boolv])
  >~ [(exp.BinOp bop e₀ e₁)]
  >- (gvs [evaluate_exp_def, can_get_type_def, AllCaseEqs]
      >- (gvs [oneline do_sc_def, AllCaseEqs]
          \\ rewrite_tac [value_inv_boolv])
      \\ gvs [oneline do_bop_def, AllCaseEqs]
      \\ rewrite_tac [value_inv_boolv, value_inv_intv])
  >~ [(exp.ArrLen e)]
  >- (gvs [evaluate_exp_def, can_get_type_def, AllCaseEqs]
      \\ rewrite_tac [value_inv_intv])
  >~ [(exp.ArrSel arr idx)]
  >- (gvs [evaluate_exp_def, can_get_type_def, AllCaseEqs]
      \\ gvs [index_array_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ gvs [state_inv_def]
      \\ drule_all arrv_idx_heap_inv
      \\ simp_ [])
  >~ [(evaluate_exps _ _ [])]
  >- (gvs [evaluate_exp_def])
  >~ [(evaluate_exps _ _ (e :: es))]
  >- (namedCases_on (evaluate_exp st₀ env e) ["st₁ r₁"]
      \\ namedCases_on (r₁) ["v₁", "err"]
      \\ namedCases_on (evaluate_exps st₁ env es) ["st₂ r₂"]
      \\ namedCases_on (r₂) ["vs₂", "err"]
      \\ gvs [evaluate_exp_def]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [])
  \\ gvs [can_get_type_def])

/- HOL4: eval_exp st env e v ∧ state_inv st ∧ can_get_type e ⇒ value_inv st.heap v -/
theorem eval_exp_value_inv (st : state) (env : sem_env) (e : exp) (v : value) :
    eval_exp st env e v ∧ state_inv st ∧ can_get_type e → value_inv (state.heap st) v := by
  hol4 ⟨⟩ (simp_ [eval_exp_def]
  \\ rpt strip_tac
  \\ imp_res_tac evaluate_exp_value_inv
  \\ gvs [state_inv_with_clock])

/- HOL4: ∀es vs. LIST_REL (eval_exp st env) es vs ∧ state_inv st ∧ EVERY (λe. can_get_type e) es ⇒ EVERY (value_inv st.heap) vs -/
theorem list_rel_eval_exp_value_inv (st : state) (env : sem_env) (es : List exp) (vs : List value) :
    LIST_REL (eval_exp st env) es vs ∧ state_inv st ∧ EVERY (fun e => can_get_type e) es →
      EVERY (value_inv (state.heap st)) vs := by
  hol4 ⟨es vs⟩ (Induct
  >- (simp_ [])
  \\ strip_tac
  \\ Cases
  \\ simp_ []
  \\ rpt strip_tac
  \\ drule_all eval_exp_value_inv
  \\ simp_ [])

/- HOL4: ∀locals e ty val st. get_type locals e = INR ty ∧ eval_exp st env e val ∧ locals_ok locals st.locals ∧ state_inv st ⇒ val ∈ all_values ty -/
theorem eval_exp_get_type (env : sem_env) (locals : List (mlstring × type)) (e : exp) (ty : type) (val : value) (st : state) :
    get_type locals e = Sum.inr ty ∧ eval_exp st env e val ∧ locals_ok locals (state.locals st) ∧ state_inv st →
      IN val (all_values ty) := by
  hol4 ⟨locals e ty val st⟩ (recInduct get_type_ind
  \\ rpt strip_tac
  >~ [(ALOOKUP _ _ = some _)]
  >- (gvs [get_type_def, eval_exp_def, evaluate_exp_def, read_local_def, locals_ok_def, AllCaseEqs]
      \\ rev_drule ALOOKUP_MEM
      \\ strip_tac
      \\ last_x_assum drule
      \\ rpt strip_tac
      \\ gvs [])
  >~ [(exp.Exp_If _ _ _)]
  >- (gvs [get_type_def, oneline bind_def, eval_exp_def, evaluate_exp_def, PULL_EXISTS, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ imp_res_tac do_cond_some_cases
      \\ gvs []
      \\ pop_mp
      \\ strip_tac
      \\ gvs []
      \\ metis_tac [])
  >~ [(exp.UnOp _)]
  >- (gvs [get_type_def, oneline bind_def, eval_exp_def, evaluate_exp_def, oneline do_uop_def, all_values_def, PULL_EXISTS, AllCaseEqs])
  >~ [(exp.BinOp _ _ _)]
  >- (Cases_on bop
      \\ gvs [get_type_def, oneline bind_def, AllCaseEqs]
      \\ gvs [eval_exp_def, evaluate_exp_def, do_sc_def, AllCaseEqs]
      \\ gvs [do_bop_def, all_values_def, AllCaseEqs])
  >~ [(exp.ArrSel _ _)]
  >- (gvs [get_type_def, oneline bind_def, oneline dest_ArrT_def, AllCaseEqs]
   \\ gvs [eval_exp_def, evaluate_exp_def, PULL_EXISTS, AllCaseEqs]
   \\ imp_res_tac evaluate_exp_with_clock
   \\ gvs [state_component_equality]
   \\ hol_have (IN x (all_values (type.ArrT ty))) by_ (metis_tac [])
   \\ hol_have (IN x'' (all_values type.IntT)) by_ (metis_tac [])
   \\ mp_tac_spec index_array_all_values [x, ty, x'', { st with clock := ck' }, val] mp_tac
   \\ impl_tac >- (mp_tac_spec get_type_inr_can_get_type [ls, arr, type.ArrT ty] mp_tac
     \\ simp_ []
     \\ strip_tac
     \\ hol_have (state_inv { st with clock := ck1 }) by_ (simp_ [state_inv_with_clock])
     \\ imp_res_tac evaluate_exp_value_inv
     \\ gvs [state_inv_def])
   \\ simp_ [])
  \\ gvs [get_type_def, oneline bind_def, eval_exp_def, evaluate_exp_def, all_values_def, AllCaseEqs])

/- HOL4: ∀exps vs tys.
    LIST_REL (eval_exp st env) exps vs ∧ get_types locals exps = INR tys ∧ locals_ok locals st.locals ∧ state_inv st ⇒
    LIST_REL (λv ty. v ∈ all_values ty) vs tys -/
theorem list_rel_eval_exp_get_types (st : state) (env : sem_env) (locals : List (mlstring × type)) (exps : List exp) (vs : List value) (tys : List type) :
    LIST_REL (eval_exp st env) exps vs ∧
        get_types locals exps = Sum.inr tys ∧ locals_ok locals (state.locals st) ∧ state_inv st →
      LIST_REL (fun v ty => IN v (all_values ty)) vs tys := by
  hol4 ⟨exps vs tys⟩ (Induct
  \\ gvs [PULL_EXISTS]
  >- (simp_ [get_types_def, result_mmap_def])
  \\ rpt strip_tac
  \\ Cases_on vs
  \\ gvs [get_types_def, result_mmap_def, oneline bind_def, AllCaseEqs]
  \\ drule_all eval_exp_get_type
  \\ simp_ [])

/- HOL4: ∀ns tys. get_types ls (MAP Var ns) = INR tys ⇒ LIST_REL (λn ty. MEM (n,ty) ls) ns tys -/
theorem get_types_var (ls : List (mlstring × type)) (ns : List mlstring) (tys : List type) :
    get_types ls (MAP exp.Var ns) = Sum.inr tys → LIST_REL (fun n ty => MEM (n, ty) ls) ns tys := by
  hol4 ⟨ns tys⟩ (Induct
  \\ gvs []
  \\ rpt strip_tac
  \\ gvs [get_types_def, result_mmap_def, oneline bind_def, AllCaseEqs]
  \\ gvs [get_type_def, AllCaseEqs]
  \\ drule ALOOKUP_MEM
  \\ simp_ [])

/- HOL4: ∀vs lhs_tys ret_names n locals.
    MEM n ret_names ∧ LIST_REL (λv ty. v ∈ all_values ty) vs lhs_tys ∧ LIST_REL (λn ty. MEM (n,ty) locals) ret_names lhs_tys ⇒
    ∃val lhs_ty. ALOOKUP (ZIP (ret_names,vs)) n = SOME val ∧ val ∈ all_values lhs_ty ∧ MEM lhs_ty lhs_tys ∧ MEM (n,lhs_ty) locals -/
theorem lookup_ret_name {α : Type} [Nonempty α] (vs : List value) (lhs_tys : List type) (ret_names : List α) (n : α) (locals : List (α × type)) :
    MEM n ret_names ∧
        LIST_REL (fun v ty => IN v (all_values ty)) vs lhs_tys ∧
          LIST_REL (fun n ty => MEM (n, ty) locals) ret_names lhs_tys →
      ∃ val lhs_ty,
        ALOOKUP (ZIP (ret_names, vs)) n = some val ∧
          IN val (all_values lhs_ty) ∧ MEM lhs_ty lhs_tys ∧ MEM (n, lhs_ty) locals := by
  hol4 ⟨vs lhs_tys ret_names⟩ (Induct
  \\ gvs []
  \\ rpt strip_tac
  >- (gvs [])
  \\ Cases_on lhs_tys
  \\ Cases_on ret_names
  \\ gvs []
  \\ Cases_on (h'' = n)
  \\ gvs []
  >- (qexists_tac h'
      \\ simp_ [])
  \\ first_x_assum (qspecl_then [t, t'] mp_tac)
  \\ impl_tac
  >- (gvs [])
  \\ strip_tac
  \\ simp_ []
  \\ metis_tac [])

/- HOL4: ∀xs x y y'. ALL_DISTINCT (MAP FST xs) ∧ MEM (x,y) xs ∧ MEM (x,y') xs ⇒ y' = y -/
theorem ALL_DISTINCT_MAP_FST_EQ {β α : Type} [Nonempty β] [Nonempty α] (xs : List (α × β)) (x : α) (y : β) (y' : β) :
    ALL_DISTINCT (MAP Prod.fst xs) ∧ MEM (x, y) xs ∧ MEM (x, y') xs → y' = y := by
  hol4 ⟨xs x y y'⟩ (Induct
  \\ gvs []
  \\ rpt strip_tac
  \\ gvs []
  >- (drule MEM_MAP_FST
      \\ simp_ [])
  >- (drule MEM_MAP_FST
      \\ simp_ [])
  \\ metis_tac [])

/- HOL4: locals_ok locals st_locals ∧ MEM (n,ty) locals ∧ MEM (n,ty') locals ⇒ ty' = ty -/
theorem locals_unique_types (locals : List (mlstring × type)) (st_locals : List (mlstring × Option value)) (n : mlstring) (ty : type) (ty' : type) :
    locals_ok locals st_locals ∧ MEM (n, ty) locals ∧ MEM (n, ty') locals → ty' = ty := by
  hol4 ⟨⟩ (simp_ [locals_ok_def]
  \\ rpt strip_tac
  \\ mp_tac_spec ALL_DISTINCT_MAP_FST_EQ [locals, n, ty, ty'] mp_tac
  \\ simp_ [])

/- HOL4: ∀ns vs. LENGTH ns = LENGTH vs ⇒ (ALOOKUP (ZIP (ns,MAP SOME vs)) n = SOME (SOME val) ⇔ ALOOKUP (ZIP (ns,vs)) n = SOME val) -/
theorem ALOOKUP_ZIP_MAP_SOME {β α : Type} [Nonempty β] [Nonempty α] (n : α) (val : β) (ns : List α) (vs : List β) :
    LENGTH ns = LENGTH vs → (ALOOKUP (ZIP (ns, MAP some vs)) n = some (some val)) = (ALOOKUP (ZIP (ns, vs)) n = some val) := by
  hol4 ⟨ns vs⟩ (Induct
  \\ gvs []
  \\ gen_tac
  \\ Cases
  \\ gvs []
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: locals_ok locals st.locals ⇒ locals_ok locals (restore_caller st' st).locals -/
theorem locals_ok_restore_caller (locals : List (mlstring × type)) (st : state) (st' : state) :
    locals_ok locals (state.locals st) → locals_ok locals (state.locals (restore_caller st' st)) := by
  hol4 ⟨⟩ (simp_ [locals_ok_def, restore_caller_def])

/- HOL4: eval_exp st env e v1 ∧ eval_exp st env e v2 ⇒ v1 = v2 -/
theorem eval_exp_11 (st : state) (env : sem_env) (e : exp) (v1 : value) (v2 : value) :
    eval_exp st env e v1 ∧ eval_exp st env e v2 → v1 = v2 := by
  hol4 ⟨⟩ (gvs [eval_exp_def, PULL_EXISTS]
  \\ (qx_gen_tac ck
      \\ qx_gen_tac ck₁
      \\ qx_gen_tac ck₂
      \\ qx_gen_tac ck₃)
  \\ rpt strip_tac
  \\ with_thm evaluate_exp_add_to_clock dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck₂] assume_tac)
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck] assume_tac)
  \\ gvs [])

/- HOL4: (∀n ty. MEM (n,ty) ls ⇒ ALOOKUP xs n = ALOOKUP ys n) ⇒ strict_locals_ok ls xs ⇒ strict_locals_ok ls ys -/
theorem strict_locals_ok_swap_imp (ls : List (mlstring × type)) (xs : List (mlstring × Option value)) (ys : List (mlstring × Option value)) :
    (∀ (n : mlstring) (ty : type), MEM (n, ty) ls → ALOOKUP xs n = ALOOKUP ys n) →
      strict_locals_ok ls xs → strict_locals_ok ls ys := by
  hol4 ⟨⟩ (simp_ [strict_locals_ok_def]
  \\ rpt strip_tac)

/- HOL4: (∀n ty. MEM (n,ty) ls ⇒ ALOOKUP xs n = ALOOKUP ys n) ⇒ (strict_locals_ok ls xs ⇔ strict_locals_ok ls ys) -/
theorem strict_locals_ok_swap (ls : List (mlstring × type)) (xs : List (mlstring × Option value)) (ys : List (mlstring × Option value)) :
    (∀ (n : mlstring) (ty : type), MEM (n, ty) ls → ALOOKUP xs n = ALOOKUP ys n) →
      strict_locals_ok ls xs = strict_locals_ok ls ys := by
  hol4 ⟨⟩ (metis_tac [strict_locals_ok_swap_imp])

/- HOL4: strict_locals_ok ((n,ty)::ls) ((n,SOME v)::rs) ⇒ v ∈ all_values ty ∧ strict_locals_ok ls rs ∧ ¬MEM n (MAP FST ls) -/
theorem strict_locals_ok_cons_lr (n : mlstring) (ty : type) (ls : List (mlstring × type)) (v : value) (rs : List (mlstring × Option value)) :
    strict_locals_ok ((n, ty) :: ls) ((n, some v) :: rs) →
      IN v (all_values ty) ∧ strict_locals_ok ls rs ∧ ¬MEM n (MAP Prod.fst ls) := by
  hol4 ⟨⟩ (gvs [strict_locals_ok_def]
  \\ rpt strip_tac
  >- (last_x_assum (qspecl_then [n, ty] mp_tac)
      \\ simp_ [])
  \\ rpt strip_tac
  \\ (rename1 (MEM (n', ty') _))
  \\ last_x_assum (qspecl_then [n', ty'] mp_tac)
  \\ simp_ []
  \\ CASE_TAC
  \\ gvs []
  \\ drule MEM_MAP_FST
  \\ simp_ [])

/- HOL4: v ∈ all_values ty ∧ strict_locals_ok ls rs ∧ ¬MEM n (MAP FST ls) ⇒ strict_locals_ok ((n,ty)::ls) ((n,SOME v)::rs) -/
theorem strict_locals_ok_cons_rl (v : value) (ty : type) (ls : List (mlstring × type)) (rs : List (mlstring × Option value)) (n : mlstring) :
    IN v (all_values ty) ∧ strict_locals_ok ls rs ∧ ¬MEM n (MAP Prod.fst ls) →
      strict_locals_ok ((n, ty) :: ls) ((n, some v) :: rs) := by
  hol4 ⟨⟩ (simp_ [strict_locals_ok_def]
  \\ rpt strip_tac
  \\ gvs []
  \\ CASE_TAC
  \\ gvs []
  \\ drule MEM_MAP_FST
  \\ simp_ [])

/- HOL4: strict_locals_ok ((n,ty)::ls) ((n,SOME v)::rs) ⇔ v ∈ all_values ty ∧ strict_locals_ok ls rs ∧ ¬MEM n (MAP FST ls) -/
theorem strict_locals_ok_cons (n : mlstring) (ty : type) (ls : List (mlstring × type)) (v : value) (rs : List (mlstring × Option value)) :
    strict_locals_ok ((n, ty) :: ls) ((n, some v) :: rs) =
      (IN v (all_values ty) ∧ strict_locals_ok ls rs ∧ ¬MEM n (MAP Prod.fst ls)) := by
  hol4 ⟨⟩ (metis_tac [strict_locals_ok_cons_rl, strict_locals_ok_cons_lr])

/- HOL4: locals_ok (xs ++ ys) zs ⇔ locals_ok xs zs ∧ locals_ok ys zs ∧ ∀e. MEM e (MAP FST xs) ⇒ ¬MEM e (MAP FST ys) -/
theorem locals_ok_append_left_2 (xs : List (mlstring × type)) (ys : List (mlstring × type)) (zs : List (mlstring × Option value)) :
    locals_ok (APPEND xs ys) zs =
      (locals_ok xs zs ∧
        locals_ok ys zs ∧ ∀ (e : mlstring), MEM e (MAP Prod.fst xs) → ¬MEM e (MAP Prod.fst ys)) := by
  hol4 ⟨⟩ (eq_tac
  >- (simp_ [locals_ok_def, ALL_DISTINCT_APPEND])
  \\ simp_ [locals_ok_def, ALL_DISTINCT_APPEND]
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: ∀ls vs.
    LENGTH vs = LENGTH ls ⇒
    (strict_locals_ok ls (ZIP (MAP FST ls,MAP SOME vs)) ⇔ ALL_DISTINCT (MAP FST ls) ∧ LIST_REL (λv ty. v ∈ all_values ty) vs (MAP SND ls)) -/
theorem strict_locals_ok_zip_some (ls : List (mlstring × type)) (vs : List value) :
    LENGTH vs = LENGTH ls →
      strict_locals_ok ls (ZIP (MAP Prod.fst ls, MAP some vs)) =
        (ALL_DISTINCT (MAP Prod.fst ls) ∧ LIST_REL (fun v ty => IN v (all_values ty)) vs (MAP Prod.snd ls)) := by
  hol4 ⟨ls vs⟩ (Induct
  \\ gvs []
  >- (simp_ [strict_locals_ok_def])
  \\ (qx_gen_tac n
      \\ qx_gen_tac ty)
  \\ namedCases ["", "v vs'"]
  \\ gvs []
  \\ strip_tac
  \\ last_x_assum drule
  \\ strip_tac
  \\ simp_ [strict_locals_ok_cons, CONJ_COMM])

/- HOL4: MEM x (MAP FST xs) ⇒ ∃y. MEM (x,y) xs -/
theorem MEM_MAP_FST_TUPLE {β α : Type} [Nonempty β] [Nonempty α] (x : α) (xs : List (α × β)) :
    MEM x (MAP Prod.fst xs) → ∃ y, MEM (x, y) xs := by
  hol4 ⟨⟩ (simp_ [MEM_MAP]
  \\ strip_tac
  \\ (rename1 (MEM y _))
  \\ Cases_on y
  \\ gvs [])

/- HOL4: ∀ys xs st_ls. strict_locals_ok xs st_ls ∧ (∀y. MEM y ys ⇒ MEM y (MAP FST xs)) ⇒ ∃out_vs. OPT_MMAP (read_local st_ls) ys = SOME out_vs -/
theorem strict_locals_ok_opt_mmap_read_local (ys : List mlstring) (xs : List (mlstring × type)) (st_ls : List (mlstring × Option value)) :
    (strict_locals_ok xs st_ls ∧ ∀ (y : mlstring), MEM y ys → MEM y (MAP Prod.fst xs)) →
      ∃ out_vs, OPT_MMAP (read_local st_ls) ys = some out_vs := by
  hol4 ⟨ys xs st_ls⟩ (Induct
  \\ gvs [OPT_MMAP]
  \\ rpt strip_tac
  \\ last_x_assum (qspecl_then [xs, st_ls] mp_tac)
  \\ impl_tac
  >- simp_ []
  \\ strip_tac
  \\ drule MEM_MAP_FST_TUPLE
  \\ strip_tac
  \\ fs [strict_locals_ok_def]
  \\ first_x_assum drule
  \\ strip_tac
  \\ gvs [read_local_def])

/- HOL4: strict_locals_ok ((n,ty)::ls) st_ls ⇔ strict_locals_ok ls st_ls ∧ ∃v. ALOOKUP st_ls n = SOME (SOME v) ∧ v ∈ all_values ty ∧ ¬MEM n (MAP FST ls) -/
theorem strict_locals_ok_cons_left (n : mlstring) (ty : type) (ls : List (mlstring × type)) (st_ls : List (mlstring × Option value)) :
    strict_locals_ok ((n, ty) :: ls) st_ls =
      (strict_locals_ok ls st_ls ∧
        ∃ v, ALOOKUP st_ls n = some (some v) ∧ IN v (all_values ty) ∧ ¬MEM n (MAP Prod.fst ls)) := by
  hol4 ⟨⟩ (eq_tac
  \\ simp_ [strict_locals_ok_def]
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: locals_ok ((n,ty)::ls) st_ls ⇔ locals_ok ls st_ls ∧ ¬MEM n (MAP FST ls) ∧ ∃oval. ALOOKUP st_ls n = SOME oval ∧ ∀v. oval = SOME v ⇒ v ∈ all_values ty -/
theorem locals_ok_cons_left (n : mlstring) (ty : type) (ls : List (mlstring × type)) (st_ls : List (mlstring × Option value)) :
    locals_ok ((n, ty) :: ls) st_ls =
      (locals_ok ls st_ls ∧
        ¬MEM n (MAP Prod.fst ls) ∧
          ∃ oval, ALOOKUP st_ls n = some oval ∧ ∀ (v : value), oval = some v → IN v (all_values ty)) := by
  hol4 ⟨⟩ (eq_tac
  \\ simp_ [locals_ok_def]
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: ∀ls st_ls. strict_locals_ok ls st_ls ⇒ ∃vs. OPT_MMAP (read_local st_ls) (MAP FST ls) = SOME vs ∧ LIST_REL (λv ty. v ∈ all_values ty) vs (MAP SND ls) -/
theorem strict_locals_ok_opt_mmap_read_local_2 (ls : List (mlstring × type)) (st_ls : List (mlstring × Option value)) :
    strict_locals_ok ls st_ls →
      ∃ vs,
        OPT_MMAP (read_local st_ls) (MAP Prod.fst ls) = some vs ∧
          LIST_REL (fun v ty => IN v (all_values ty)) vs (MAP Prod.snd ls) := by
  hol4 ⟨ls st_ls⟩ (Induct
  \\ simp_ [PULL_EXISTS, OPT_MMAP]
  \\ (qx_gen_tac n
      \\ qx_gen_tac ty)
  \\ rpt strip_tac
  \\ fs [strict_locals_ok_cons_left]
  \\ last_x_assum drule
  \\ strip_tac
  \\ simp_ [read_local_def])

/- HOL4: ∀ls vals st env. locals_ok ls st.locals ∧ LIST_REL (eval_exp st env) (MAP Var (MAP FST ls)) vals ⇒ LIST_REL (λv ty. v ∈ all_values ty) vals (MAP SND ls) -/
theorem locals_ok_list_rel_all_values (ls : List (mlstring × type)) (vals : List value) (st : state) (env : sem_env) :
    locals_ok ls (state.locals st) ∧ LIST_REL (eval_exp st env) (MAP exp.Var (MAP Prod.fst ls)) vals →
      LIST_REL (fun v ty => IN v (all_values ty)) vals (MAP Prod.snd ls) := by
  hol4 ⟨ls vals st env⟩ (Induct
  \\ simp_ [PULL_EXISTS]
  \\ (qx_gen_tac n
      \\ qx_gen_tac ty
      \\ qx_gen_tac vals
      \\ qx_gen_tac st
      \\ qx_gen_tac env)
  \\ simp_ [locals_ok_cons_left]
  \\ Cases_on vals
  \\ rpt strip_tac
  \\ gvs []
  >- (gvs [eval_exp_def, evaluate_exp_def, read_local_def, AllCaseEqs])
  \\ first_x_assum drule_all
  \\ simp_ [])

/- HOL4: eval_true st env (CanEval guard) ∧ get_type locals guard = INR BoolT ∧ locals_ok locals st.locals ∧ state_inv st ⇒
  ∃guard_b. eval_exp st env guard (BoolV guard_b) -/
theorem eval_bool_IMP (st : state) (env : sem_env) (guard : exp) (locals : List (mlstring × type)) :
    eval_true st env (CanEval guard) ∧
        get_type locals guard = Sum.inr type.BoolT ∧ locals_ok locals (state.locals st) ∧ state_inv st →
      ∃ guard_b, eval_exp st env guard (value.BoolV guard_b) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule eval_true_CanEval
  \\ strip_tac
  \\ drule_all eval_exp_get_type
  \\ strip_tac
  \\ gvs [all_values_def])

/- HOL4: eval_exp st env guard (BoolV F) ⇒ eval_stmt st env (While guard invs ds mods body) st Rcont -/
theorem eval_stmt_While_stop (st : state) (env : sem_env) (guard : exp) (invs : List exp) (ds : List exp) (mods : List exp) (body : statement) :
    eval_exp st env guard (value.BoolV False) →
      eval_stmt st env (statement.While guard invs ds mods body) st stmt_result.Rcont := by
  hol4 ⟨⟩ (simp_ [eval_exp_def, PULL_EXISTS]
  \\ (qx_gen_tac ck
      \\ qx_gen_tac ck1)
  \\ rpt strip_tac
  \\ simp_ [eval_stmt_def, evaluate_stmt_def]
  \\ (qexists_tac (ck + 1))
  \\ simp_ [dafny_evaluate.dec_clock_def])

/- HOL4: eval_exp st env guard (BoolV T) ∧ eval_stmt st env body st1 res1 ∧
  (if res1 = Rcont then eval_stmt st1 env (While guard invs ds mods body) st2 res else res = res1 ∧ st2 = st1) ⇒
  eval_stmt st env (While guard invs ds mods body) st2 res -/
theorem eval_stmt_While_unroll (st : state) (env : sem_env) (guard : exp) (body : statement) (st1 : state) (res1 : stmt_result) (invs : List exp) (ds : List exp) (mods : List exp) (st2 : state) (res : stmt_result) :
    (eval_exp st env guard (value.BoolV True) ∧
        eval_stmt st env body st1 res1 ∧
          if res1 = stmt_result.Rcont then eval_stmt st1 env (statement.While guard invs ds mods body) st2 res
          else res = res1 ∧ st2 = st1) →
      eval_stmt st env (statement.While guard invs ds mods body) st2 res := by
  hol4 ⟨⟩ (simp_ [eval_exp_def, eval_stmt_def, PULL_EXISTS]
  \\ (qx_gen_tac ck
      \\ qx_gen_tac ck1
      \\ qx_gen_tac ck2
      \\ qx_gen_tac ck3)
  \\ Cases_on (res1 = stmt_result.Rcont)
  \\ rpt strip_tac
  \\ gvs []
  >- (simp_ [evaluate_stmt_def]
      \\ (qexists_tac (ck2 + ck + x + 1))
      \\ simp_ [dafny_evaluate.dec_clock_def]
      \\ with_thm evaluate_exp_add_to_clock rev_dxrule
      \\ simp_ []
      \\ disch_then (qspecl_then [ck + x] assume_tac)
      \\ with_thm evaluate_stmt_add_to_clock rev_dxrule
      \\ simp_ []
      \\ disch_then (qspecl_then [ck3 + x] assume_tac)
      \\ with_thm evaluate_stmt_add_to_clock rev_dxrule
      \\ simp_ []
      \\ disch_then (qspecl_then [ck1 + ck3] assume_tac)
      \\ gvs [dafny_evaluate.STOP_def, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc])
  \\ simp_ [evaluate_stmt_def]
  \\ (qexists_tac (ck2 + ck + 1))
  \\ simp_ [dafny_evaluate.dec_clock_def]
  \\ with_thm evaluate_exp_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck] assume_tac)
  \\ with_thm evaluate_stmt_add_to_clock rev_dxrule
  \\ simp_ []
  \\ disch_then (qspecl_then [ck3] assume_tac)
  \\ gvs [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  \\ Cases_on res
  \\ gvs [])

/- HOL4: ALOOKUP st.locals v = SOME (SOME val) ⇒ eval_exp st env (Var v) val -/
theorem eval_exp_Var (st : state) (v : mlstring) (val : value) (env : sem_env) :
    ALOOKUP (state.locals st) v = some (some val) → eval_exp st env (exp.Var v) val := by
  hol4 ⟨⟩ (gvs [eval_exp_def, evaluate_exp_def, read_local_def, state_component_equality])

/- HOL4: eval_true st env (CanEval d) ⇒ ∃v. eval_exp st env d v -/
theorem CanEval_IMP (st : state) (env : sem_env) (d : exp) :
    eval_true st env (CanEval d) → ∃ v, eval_exp st env d v := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [eval_true_def, eval_exp_def, CanEval_def, evaluate_exp_def, do_sc_def, AllCaseEqs]
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs []
  \\ first_x_assum irule_at)

/- HOL4: ∀ds. conditions_hold st env (MAP CanEval ds) ⇒ ∃ds_vals. LIST_REL (λe v. eval_exp st env e v) ds ds_vals -/
theorem MAP_CanEval_IMP (st : state) (env : sem_env) (ds : List exp) :
    conditions_hold st env (MAP CanEval ds) → ∃ ds_vals, LIST_REL (fun e v => eval_exp st env e v) ds ds_vals := by
  hol4 ⟨ds⟩ (Induct
  >- (simp_ [])
  \\ qx_gen_tac d
  \\ simp_ [conditions_hold_cons]
  \\ strip_tac
  \\ drule CanEval_IMP
  \\ strip_tac
  \\ last_x_assum drule
  \\ strip_tac
  \\ (qexists_tac (v :: ds_vals))
  \\ simp_ [])

/- HOL4: ∀xs seen. locals_rel seen xs xs -/
theorem locals_rel_same {α β : Type} [Nonempty α] [Nonempty β] (xs : List (α × β)) (seen : α → Prop) :
    locals_rel seen xs xs := by
  hol4 ⟨xs seen⟩ (Induct
  >- (simp_ [locals_rel_def])
  \\ Cases
  \\ simp_ [locals_rel_def])
attribute [hol_ss] locals_rel_same

/- HOL4: ∀seen xs ys zs. locals_rel seen xs ys ∧ locals_rel seen ys zs ⇒ locals_rel seen xs zs -/
theorem locals_rel_trans {α β : Type} [Nonempty α] [Nonempty β] (seen : α → Prop) (xs : List (α × β)) (ys : List (α × β)) (zs : List (α × β)) :
    locals_rel seen xs ys ∧ locals_rel seen ys zs → locals_rel seen xs zs := by
  hol4 ⟨seen xs ys zs⟩ (recInduct locals_rel_ind
  \\ gvs [locals_rel_def]
  >- ((qx_gen_tac seen
       \\ qx_gen_tac n₁
       \\ qx_gen_tac v₁
       \\ qx_gen_tac xs
       \\ qx_gen_tac ns₂
       \\ qx_gen_tac v₂
       \\ qx_gen_tac ys)
      \\ rpt strip_tac
      \\ gvs []
      \\ namedCases_on (zs) ["", "z zs'"]
      >- (gvs [locals_rel_def])
      \\ namedCases_on (z) ["n₃ v₃"]
      \\ gvs [locals_rel_def]))

/- HOL4: ∀seen xs ys. locals_rel seen xs ys ⇒ ∀n. n ∈ seen ⇒ LIST_REL (λ(n₁,v₁) (n₂,v₂). n₁ = n ⇒ v₁ = v₂) xs ys -/
theorem locals_rel_seen_imp {β α : Type} [Nonempty β] [Nonempty α] (seen : α → Prop) (xs : List (α × β)) (ys : List (α × β)) :
    locals_rel seen xs ys → ∀ (n : α), IN n seen → LIST_REL (fun (n₁, v₁) => fun (_, v₂) => n₁ = n → v₁ = v₂) xs ys := by
  hol4 ⟨seen xs ys⟩ (recInduct locals_rel_ind
  \\ gvs [locals_rel_def])

/- HOL4: helper (pred_set INSERT_COMM) -/
theorem INSERT_COMM {α : Type} (x y : α) (s : α → Prop) : INSERT x (INSERT y s) = INSERT y (INSERT x s) := by
  funext z; simp [Hol4Base.INSERT_app, or_left_comm]

/- HOL4: ∀xs ys seen. locals_rel (n INSERT seen) xs ys ⇒ locals_rel seen xs ys -/
theorem locals_rel_insert_imp {β α : Type} [Nonempty β] [Nonempty α] (n : α) (xs : List (α × β)) (ys : List (α × β)) (seen : α → Prop) :
    locals_rel (INSERT n seen) xs ys → locals_rel seen xs ys := by
  hol4 ⟨xs ys seen⟩ (Induct
  >- (namedCases ["", "y ys'"]
      \\ gvs []
      \\ Cases_on y
      \\ gvs [locals_rel_def])
  \\ Cases
  \\ namedCases ["", "y ys'"]
  \\ gvs [locals_rel_def]
  \\ rpt strip_tac
  \\ Cases_on y
  \\ gvs [locals_rel_def]
  \\ last_x_assum irule_at
  \\ once_rewrite_tac [INSERT_COMM]
  \\ gvs [])

/- HOL4: locals_rel (n INSERT seen) xs ys ⇒ locals_rel seen xs ys ∧ LIST_REL (λ(n₁,v₁) (n₂,v₂). n₁ = n ⇒ v₁ = v₂) xs ys -/
theorem locals_rel_insert_lr {β α : Type} [Nonempty β] [Nonempty α] (n : α) (seen : α → Prop) (xs : List (α × β)) (ys : List (α × β)) :
    locals_rel (INSERT n seen) xs ys →
      locals_rel seen xs ys ∧ LIST_REL (fun (n₁, v₁) => fun (_, v₂) => n₁ = n → v₁ = v₂) xs ys := by
  hol4 ⟨⟩ (rpt strip_tac
  >- (drule locals_rel_insert_imp
      \\ simp_ [])
  \\ drule locals_rel_seen_imp
  \\ disch_then (qspecl_then [n] assume_tac)
  \\ gvs [])

/- HOL4: ∀seen xs ys. locals_rel seen xs ys ∧ LIST_REL (λ(n₁,v₁) (n₂,v₂). n₁ = n ⇒ v₁ = v₂) xs ys ⇒ locals_rel (n INSERT seen) xs ys -/
theorem locals_rel_insert_rl {β α : Type} [Nonempty β] [Nonempty α] (n : α) (seen : α → Prop) (xs : List (α × β)) (ys : List (α × β)) :
    locals_rel seen xs ys ∧ LIST_REL (fun (n₁, v₁) => fun (_, v₂) => n₁ = n → v₁ = v₂) xs ys →
      locals_rel (INSERT n seen) xs ys := by
  hol4 ⟨seen xs ys⟩ (recInduct locals_rel_ind
  \\ gvs [locals_rel_def]
  \\ rpt strip_tac
  \\ gvs []
  \\ once_rewrite_tac [INSERT_COMM]
  \\ gvs [])

/- HOL4: locals_rel (n INSERT seen) xs ys ⇔ locals_rel seen xs ys ∧ LIST_REL (λ(n₁,v₁) (n₂,v₂). n₁ = n ⇒ v₁ = v₂) xs ys -/
theorem locals_rel_insert {α β : Type} [Nonempty α] [Nonempty β] (n : α) (seen : α → Prop) (xs : List (α × β)) (ys : List (α × β)) :
    locals_rel (INSERT n seen) xs ys =
      (locals_rel seen xs ys ∧ LIST_REL (fun (n₁, v₁) => fun (_, v₂) => n₁ = n → v₁ = v₂) xs ys) := by
  hol4 ⟨⟩ (metis_tac [locals_rel_insert_lr, locals_rel_insert_rl])

/- HOL4: ∀seen xs ys. locals_rel seen xs ys ∧ seen₁ ⊆ seen ⇒ locals_rel seen₁ xs ys -/
theorem locals_rel_seen_subset {α β : Type} [Nonempty α] [Nonempty β] (seen₁ : α → Prop) (seen : α → Prop) (xs : List (α × β)) (ys : List (α × β)) :
    locals_rel seen xs ys ∧ SUBSET seen₁ seen → locals_rel seen₁ xs ys := by
  hol4 ⟨seen xs ys seen₁⟩ (recInduct locals_rel_ind
  \\ gvs [locals_rel_def]
  \\ rpt gen_tac
  \\ rpt strip_tac
  \\ gvs []
  >- (first_x_assum irule
      \\ gvs [INSERT_DEF, SUBSET_DEF])
  \\ gvs [SUBSET_DEF])

/- HOL4: ∀seen xs ys. locals_rel seen xs ys ⇒ LENGTH ys = LENGTH xs -/
theorem locals_rel_length {α β : Type} [Nonempty α] [Nonempty β] (seen : α → Prop) (xs : List (α × β)) (ys : List (α × β)) :
    locals_rel seen xs ys → LENGTH ys = LENGTH xs := by
  hol4 ⟨seen xs ys⟩ (recInduct locals_rel_ind
  \\ gvs [locals_rel_def])

/- HOL4: evaluate_rhs_exp s env rhs = (s',r) ⇒ s'.locals = s.locals -/
theorem evaluate_rhs_exp_same_locals (s : state) (env : sem_env) (rhs : rhs_exp) (s' : state) (r : exp_result value) :
    evaluate_rhs_exp s env rhs = (s', r) → state.locals s' = state.locals s := by
  hol4 ⟨⟩ (Cases_on rhs
  \\ rpt strip_tac
  >~ [(ExpRhs e)]
  >- (gvs [evaluate_rhs_exp_def]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [state_component_equality])
  >~ [(ArrAlloc len initv ty)]
  >- (gvs [evaluate_rhs_exp_def]
      \\ namedCases_on (evaluate_exp s env len) ["s₁ r₁"]
      \\ gvs []
      \\ (with_thm evaluate_exp_with_clock dxrule
          \\ disch_then assume_tac)
      \\ gvs []
      \\ reverse (namedCases_on (r₁) ["len", "err"])
      \\ gvs []
      \\ qmatch_asmsub_abbrev_tac (evaluate_exp s₁)
      \\ namedCases_on (evaluate_exp s₁ env initv) ["s₂ r₂"]
      \\ gvs []
      \\ (with_thm evaluate_exp_with_clock dxrule
          \\ disch_then assume_tac)
      \\ gvs []
      \\ reverse (namedCases_on (r₂) ["init", "err"])
      \\ gvs []
      \\ unabbrev_all_tac
      \\ gvs [AllCaseEqs]
      \\ pop_mp
      \\ CASE_TAC
      \\ strip_tac
      \\ gvs [alloc_array_def, AllCaseEqs]))

/- HOL4: ∀rhss s env s' r. evaluate_rhs_exps s env rhss = (s',r) ⇒ s'.locals = s.locals -/
theorem evaluate_rhs_exps_same_locals (rhss : List rhs_exp) (s : state) (env : sem_env) (s' : state) (r : exp_result (List value)) :
    evaluate_rhs_exps s env rhss = (s', r) → state.locals s' = state.locals s := by
  hol4 ⟨rhss s env s' r⟩ (Induct
  >- (simp_ [evaluate_rhs_exps_def, state_component_equality])
  \\ rpt strip_tac
  \\ gvs [evaluate_rhs_exps_def]
  \\ (rename1 (evaluate_rhs_exp _ _ rhs))
  \\ namedCases_on (evaluate_rhs_exp s env rhs) ["s₁ r₁"]
  \\ gvs []
  \\ (drule evaluate_rhs_exp_same_locals
      \\ disch_then assume_tac)
  \\ Cases_on (r₁)
  \\ gvs []
  \\ namedCases_on (evaluate_rhs_exps s₁ env rhss) ["s₂ r₂"]
  \\ gvs []
  \\ first_x_assum drule
  \\ rpt strip_tac
  \\ gvs [AllCaseEqs])

/- HOL4: evaluate_rhs_exps s env rhss = (s',r) ⇒ locals_rel ∅ s.locals s'.locals -/
theorem evaluate_rhs_exps_locals_rel (s : state) (env : sem_env) (rhss : List rhs_exp) (s' : state) (r : exp_result (List value)) :
    evaluate_rhs_exps s env rhss = (s', r) → locals_rel EMPTY (state.locals s) (state.locals s') := by
  hol4 ⟨⟩ (strip_tac
  \\ drule evaluate_rhs_exps_same_locals
  \\ simp_ [])

/- HOL4: ∀locals locals' seen. update_local_aux locals var val = SOME locals' ∧ var ∉ seen ⇒ locals_rel seen locals locals' -/
theorem update_local_aux_locals_rel {α β : Type} [Nonempty α] [Nonempty β] (var : α) (val : β) (locals : List (α × Option β)) (locals' : List (α × Option β)) (seen : α → Prop) :
    update_local_aux locals var val = some locals' ∧ ¬IN var seen → locals_rel seen locals locals' := by
  hol4 ⟨locals locals' seen⟩ (Induct
  >- (simp_ [update_local_aux_def])
  \\ namedCases ["n ov"]
  \\ simp_ [update_local_aux_def]
  \\ CASE_TAC
  \\ gvs []
  >- (rpt strip_tac
      \\ simp_ [locals_rel_def, locals_rel_same])
  \\ Cases_on (update_local_aux locals var val)
  \\ gvs []
  \\ rpt strip_tac
  \\ gvs [locals_rel_def]
  \\ first_x_assum irule
  \\ gvs [INSERT_DEF])

/- HOL4: update_local s var val = SOME s' ∧ var ∉ seen ⇒ locals_rel seen s.locals s'.locals -/
theorem update_local_locals_rel (s : state) (var : mlstring) (val : value) (s' : state) (seen : mlstring → Prop) :
    update_local s var val = some s' ∧ ¬IN var seen → locals_rel seen (state.locals s) (state.locals s') := by
  hol4 ⟨⟩ (simp_ [update_local_def]
  \\ CASE_TAC
  \\ strip_tac
  \\ gvs []
  \\ drule update_local_aux_locals_rel
  \\ simp_ [])

/- HOL4: assign_value s env lhs rhs = (s',r) ⇒ locals_rel ∅ s.locals s'.locals -/
theorem assign_value_locals_rel (s : state) (env : sem_env) (lhs : lhs_exp) (rhs : value) (s' : state) (r : stmt_result) :
    assign_value s env lhs rhs = (s', r) → locals_rel EMPTY (state.locals s) (state.locals s') := by
  hol4 ⟨⟩ (Cases_on lhs
  >~ [(VarLhs)]
  >- (simp_ [assign_value_def]
      \\ CASE_TAC
      \\ gvs []
      \\ rpt strip_tac
      \\ gvs []
      \\ drule update_local_locals_rel
      \\ simp_ [])
  >~ [(ArrSelLhs)]
  >- (simp_ [assign_value_def]
      \\ CASE_TAC
      \\ drule evaluate_exp_with_clock
      \\ strip_tac
      \\ gvs []
      \\ reverse CASE_TAC
      >- (gvs [state_component_equality])
      \\ CASE_TAC
      \\ drule evaluate_exp_with_clock
      \\ strip_tac
      \\ gvs []
      \\ reverse CASE_TAC
      >- (gvs [state_component_equality])
      \\ CASE_TAC
      >- (gvs [state_component_equality])
      \\ rpt strip_tac
      \\ gvs []
      \\ gvs [update_array_def, AllCaseEqs]))

/- HOL4: ∀s env lhss rhss. assign_values s env lhss rhss = (s',r) ⇒ locals_rel ∅ s.locals s'.locals -/
theorem assign_values_locals_rel (s' : state) (r : stmt_result) (s : state) (env : sem_env) (lhss : List lhs_exp) (rhss : List value) :
    assign_values s env lhss rhss = (s', r) → locals_rel EMPTY (state.locals s) (state.locals s') := by
  hol4 ⟨s env lhss rhss⟩ (recInduct assign_values_ind
  \\ gvs [assign_values_def]
  \\ rpt gen_tac
  \\ strip_tac
  \\ CASE_TAC
  \\ gvs []
  \\ drule assign_value_locals_rel
  \\ strip_tac
  \\ gvs []
  \\ reverse CASE_TAC
  \\ gvs []
  \\ rpt strip_tac
  \\ gvs []
  \\ drule_all locals_rel_trans
  \\ simp_ [])

/- HOL4: ∀s env stmt s' r. evaluate_stmt s env stmt = (s',r) ⇒ locals_rel ∅ s.locals s'.locals -/
theorem evaluate_stmt_locals_rel (s : state) (env : sem_env) (stmt : statement) (s' : state) (r : stmt_result) :
    evaluate_stmt s env stmt = (s', r) → locals_rel EMPTY (state.locals s) (state.locals s') := by
  hol4 ⟨s env stmt s' r⟩ (recInduct evaluate_stmt_ind
  \\ rpt strip_tac
  >~ [(statement.Skip)]
  >- (gvs [evaluate_stmt_def])
  >~ [(statement.Assert _)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ CASE_TAC
      \\ simp_ [state_component_equality, locals_rel_same]
      \\ CASE_TAC
      \\ simp_ [state_component_equality, locals_rel_same])
  >~ [(statement.Then _ _)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs]
      \\ irule locals_rel_trans
      \\ first_x_assum irule_at
      \\ simp_ [])
  >~ [(statement.If _ _ _)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ reverse CASE_TAC
      >- (simp_ [state_component_equality, locals_rel_same])
      \\ CASE_TAC
      >- (simp_ [state_component_equality, locals_rel_same])
      \\ strip_tac
      \\ gvs []
      \\ metis_tac [])
  >~ [(statement.Dec lcl body)]
  >- (namedCases_on (lcl) ["n ty"]
      \\ gvs [evaluate_stmt_def]
      \\ namedCases_on (evaluate_stmt (declare_local st₀ n) env body) ["s₁ r₁"]
      \\ gvs []
      \\ (drule locals_rel_length
          \\ disch_then assume_tac)
      \\ gvs [declare_local_def]
      \\ namedCases_on (s₁.locals) ["", "h rest"]
      \\ gvs []
      \\ namedCases_on (h) ["v' ov"]
      \\ gvs [pop_locals_def, safe_drop_def]
      \\ gvs [locals_rel_def]
      \\ irule locals_rel_seen_subset
      \\ first_x_assum irule_at
      \\ simp_ [])
  >~ [(statement.Assign ass)]
  >- (gvs [evaluate_stmt_def]
      \\ Cases_on (evaluate_rhs_exps st₀ env (MAP Prod.snd ass))
      \\ gvs []
      \\ with_thm evaluate_rhs_exps_locals_rel dxrule
      \\ strip_tac
      \\ gvs [AllCaseEqs]
      \\ with_thm assign_values_locals_rel dxrule
      \\ strip_tac
      \\ drule_all locals_rel_trans
      \\ simp_ [])
  >~ [(statement.While _ _ _ _ _)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      >- (simp_ [])
      \\ gvs [dec_clock_def]
      \\ CASE_TAC
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ reverse CASE_TAC
      >- (simp_ [state_component_equality, locals_rel_same])
      \\ CASE_TAC
      >- (simp_ [state_component_equality, locals_rel_same])
      \\ reverse CASE_TAC
      >- (simp_ [state_component_equality, locals_rel_same])
      \\ CASE_TAC
      \\ reverse CASE_TAC
      >- (rpt strip_tac
          \\ gvs [state_component_equality, locals_rel_same]
          \\ metis_tac [locals_rel_trans])
      \\ rpt strip_tac
      \\ gvs [state_component_equality, locals_rel_same]
      \\ metis_tac [locals_rel_trans])
  >~ [(statement.Print _ _)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      \\ imp_res_tac evaluate_exp_with_clock
      \\ rpt strip_tac
      \\ gvs [AllCaseEqs])
  >~ [(statement.MetCall _ _ _)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      \\ simp_ []
      \\ CASE_TAC
      \\ simp_ []
      \\ CASE_TAC
      \\ simp_ []
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ reverse CASE_TAC
      >- (simp_ [state_component_equality, locals_rel_same])
      \\ CASE_TAC
      >- (simp_ [state_component_equality, locals_rel_same])
      \\ CASE_TAC
      >- (simp_ [restore_caller_def, state_component_equality, locals_rel_same])
      \\ CASE_TAC
      \\ gvs []
      \\ CASE_TAC
      >- (simp_ [restore_caller_def, state_component_equality, locals_rel_same])
      \\ reverse CASE_TAC
      >- (simp_ [restore_caller_def, state_component_equality, locals_rel_same])
      \\ CASE_TAC
      >- (simp_ [restore_caller_def, state_component_equality, locals_rel_same])
      \\ CASE_TAC
      \\ rpt strip_tac
      \\ TRY (drule assign_values_locals_rel)
      \\ gvs [restore_caller_def, state_component_equality, locals_rel_same])
  >~ [(statement.Return)]
  >- (gvs [evaluate_stmt_def]))

/- HOL4: ∀seen xs ys. locals_rel seen xs ys ⇒ ∀n. n ∈ seen ⇒ ALOOKUP ys n = ALOOKUP xs n -/
theorem locals_rel_seen_alookup {α β : Type} [Nonempty α] [Nonempty β] (seen : α → Prop) (xs : List (α × β)) (ys : List (α × β)) :
    locals_rel seen xs ys → ∀ (n : α), IN n seen → ALOOKUP ys n = ALOOKUP xs n := by
  hol4 ⟨seen xs ys⟩ (recInduct locals_rel_ind
  \\ gvs [locals_rel_def])

/- HOL4: evaluate_stmt (declare_local s v) env stmt = (s₁,r) ∧ pop_locals 1 s₁ = SOME s' ⇒ ALOOKUP s'.locals v = ALOOKUP s.locals v -/
theorem evaluate_stmt_declare_local_alookup (s : state) (v : mlstring) (env : sem_env) (stmt : statement) (s₁ : state) (r : stmt_result) (s' : state) :
    evaluate_stmt (declare_local s v) env stmt = (s₁, r) ∧ pop_locals 1 s₁ = some s' →
      ALOOKUP (state.locals s') v = ALOOKUP (state.locals s) v := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule evaluate_stmt_locals_rel
  \\ strip_tac
  \\ fs [declare_local_def]
  \\ (drule locals_rel_length
      \\ disch_then assume_tac)
  \\ gvs []
  \\ namedCases_on (s₁.locals) ["", "h rest"]
  \\ gvs []
  \\ namedCases_on (h) ["v' ov"]
  \\ gvs [locals_rel_def]
  \\ gvs [pop_locals_def, safe_drop_def]
  \\ (drule locals_rel_seen_alookup
      \\ disch_then assume_tac)
  \\ gvs [])

/- HOL4: VarLhs v ≠ lhs ∧ assign_value s env lhs val = (s',r) ⇒ ALOOKUP s'.locals v = ALOOKUP s.locals v -/
theorem varlhs_neq_assign_value (v : mlstring) (lhs : lhs_exp) (s : state) (env : sem_env) (val : value) (s' : state) (r : stmt_result) :
    ¬lhs_exp.VarLhs v = lhs ∧ assign_value s env lhs val = (s', r) →
      ALOOKUP (state.locals s') v = ALOOKUP (state.locals s) v := by
  hol4 ⟨⟩ (namedCases_on (lhs) ["v'", ""]
  >~ [(VarLhs)]
  >- (simp_ [assign_value_def]
      \\ CASE_TAC
      \\ strip_tac
      \\ gvs []
      \\ drule update_local_locals_rel
      \\ disch_then (qspecl_then [INSERT v EMPTY] mp_tac)
      \\ impl_tac
      >- (gvs [eq_comm])
      \\ strip_tac
      \\ drule locals_rel_seen_alookup
      \\ simp_ [])
  >~ [(ArrSelLhs)]
  >- (simp_ [assign_value_def]
      \\ CASE_TAC
      \\ with_thm evaluate_exp_with_clock dxrule
      \\ strip_tac
      \\ gvs []
      \\ reverse CASE_TAC
      >- (simp_ [state_component_equality])
      \\ CASE_TAC
      \\ with_thm evaluate_exp_with_clock dxrule
      \\ strip_tac
      \\ gvs []
      \\ reverse CASE_TAC
      >- (simp_ [state_component_equality])
      \\ rpt strip_tac
      \\ gvs [update_array_def, AllCaseEqs]))

/- HOL4: ∀lhss vals st.
    ¬MEM (VarLhs v) lhss ∧ assign_values st env lhss vals = (st',r) ⇒ ALOOKUP st'.locals v = ALOOKUP st.locals v -/
theorem not_mem_assign_values (v : mlstring) (env : sem_env) (st' : state) (r : stmt_result) (lhss : List lhs_exp) (vals : List value) (st : state) :
    ¬MEM (lhs_exp.VarLhs v) lhss ∧ assign_values st env lhss vals = (st', r) →
      ALOOKUP (state.locals st') v = ALOOKUP (state.locals st) v := by
  hol4 ⟨lhss vals st⟩ (Induct
  >- (Cases
      \\ simp_ [assign_values_def])
  \\ gen_tac
  \\ Cases
  \\ gen_tac
  \\ simp_ [assign_values_def]
  \\ CASE_TAC
  \\ strip_tac
  \\ gvs []
  \\ (drule_all varlhs_neq_assign_value
      \\ disch_then assume_tac)
  \\ gvs [AllCaseEqs]
  \\ last_x_assum (also drule (plain disch_then assume_tac))
  \\ gvs [])

/- HOL4: ∀st env stmt st' r.
    evaluate_stmt st env stmt = (st',r) ⇒ ∀v. ¬assigned_in stmt v ⇒ ALOOKUP st'.locals v = ALOOKUP st.locals v -/
theorem evaluate_stmt_not_assigned_in (st : state) (env : sem_env) (stmt : statement) (st' : state) (r : stmt_result) :
    evaluate_stmt st env stmt = (st', r) →
      ∀ (v : mlstring), ¬assigned_in stmt v → ALOOKUP (state.locals st') v = ALOOKUP (state.locals st) v := by
  hol4 ⟨st env stmt st' r⟩ (recInduct evaluate_stmt_ind
  \\ rpt strip_tac
  >~ [(statement.Skip)]
  >- (gvs [evaluate_stmt_def])
  >~ [(statement.Assert _)]
  >- (gvs [evaluate_stmt_def, assigned_in_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [])
  >~ [(statement.Then _ _)]
  >- (gvs [evaluate_stmt_def, assigned_in_def, AllCaseEqs])
  >~ [(statement.If _ _ _)]
  >- (gvs [evaluate_stmt_def, assigned_in_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ imp_res_tac do_cond_some_cases
      \\ gvs [])
  >~ [(statement.Dec lcl body)]
  >- (namedCases_on (lcl) ["n ty"]
      \\ gvs [evaluate_stmt_def, AllCaseEqs]
      \\ namedCases_on (evaluate_stmt (declare_local st₀ n) env body) ["st₁ r₁"]
      \\ gvs []
      \\ hol_have (st₁.locals ≠ []) by_
           ((CCONTR_TAC
             \\ pop_assum assume_tac)
            \\ imp_res_tac evaluate_stmt_locals
            \\ gvs [declare_local_def])
      \\ imp_res_tac pop_local_some
      \\ gvs []
      \\ Cases_on (n = v)
      \\ gvs []
      >- (drule evaluate_stmt_declare_local_alookup
          \\ strip_tac
          \\ gvs [])
      \\ gvs [assigned_in_def]
      \\ hol_have (ALOOKUP st₁.locals v = ALOOKUP (declare_local st₀ n).locals v) by_ (metis_tac [])
      \\ gvs [declare_local_def]
      \\ drule evaluate_stmt_locals
      \\ strip_tac
      \\ gvs []
      \\ namedCases_on (st₁.locals) ["", "local' locals"]
      \\ gvs []
      \\ gvs [pop_locals_def, safe_drop_def]
      \\ namedCases_on (local') ["n' ov"]
      \\ gvs [])
  >~ [(statement.Assign ass)]
  >- (gvs [evaluate_stmt_def, assigned_in_def, AllCaseEqs]
      \\ with_thm evaluate_rhs_exps_same_locals dxrule
      \\ simp_ []
      \\ rpt strip_tac
      \\ gvs []
      \\ hol_have (¬MEM (lhs_exp.VarLhs v) (MAP Prod.fst ass)) by_ (gvs [])
      \\ imp_res_tac not_mem_assign_values
      \\ gvs [])
  >~ [(statement.While _ _ _ _ _)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ rpt CASE_TAC
      \\ rpt strip_tac
      \\ TRY (imp_res_tac evaluate_exp_with_clock
              \\ gvs [dec_clock_def]
              \\ done)
      \\ gvs [assigned_in_def, STOP_def]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [dec_clock_def, assigned_in_def, STOP_def]
      \\ metis_tac [])
  >~ [(statement.Print _ _)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      \\ imp_res_tac evaluate_exp_with_clock
      \\ strip_tac
      \\ gvs []
      \\ strip_tac
      \\ gvs [AllCaseEqs])
  >~ [(statement.MetCall _ _ _)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ rpt CASE_TAC
      \\ imp_res_tac evaluate_exp_with_clock
      \\ rpt strip_tac
      \\ fs [assigned_in_def]
      \\ TRY (drule_all not_mem_assign_values)
      \\ gvs [restore_caller_def, state_component_equality])
  >~ [(statement.Return)]
  >- (gvs [evaluate_stmt_def]))

/- HOL4: eval_stmt st env stmt st1 res ⇒ ∀v. ¬assigned_in stmt v ⇒ ALOOKUP st1.locals v = ALOOKUP st.locals v -/
theorem assigned_in_thm (st : state) (env : sem_env) (stmt : statement) (st1 : state) (res : stmt_result) :
    eval_stmt st env stmt st1 res →
      ∀ (v : mlstring), ¬assigned_in stmt v → ALOOKUP (state.locals st1) v = ALOOKUP (state.locals st) v := by
  hol4 ⟨⟩ (simp_ [eval_stmt_def]
  \\ rpt strip_tac
  \\ drule_all evaluate_stmt_not_assigned_in
  \\ simp_ [])

/- HOL4: (∀ck. st with clock := ck = st' with clock := ck) ⇒ eval_exp st = eval_exp st' -/
theorem eval_exp_eq_ignore_clock (st : state) (st' : state) :
    (∀ (ck : Nat), { st with clock := ck } = { st' with clock := ck }) → eval_exp st = eval_exp st' := by
  hol4 ⟨⟩ (gvs [eval_exp_def, FUN_EQ_THM])

/- HOL4: ∀xs. (∀e. MEM e xs ⇒ freevars e ⊆ set (get_vars_exp e)) ⇒ BIGUNION (set (MAP (λa. freevars a) xs)) ⊆ BIGUNION (set (MAP set (MAP get_vars_exp xs))) -/
theorem bigunion_freevars_subset_vars (xs : List exp) :
    (∀ (e : exp), MEM e xs → SUBSET (freevars e) (LIST_TO_SET (get_vars_exp e))) →
      SUBSET (BIGUNION (LIST_TO_SET (MAP (fun a => freevars a) xs)))
        (BIGUNION (LIST_TO_SET (MAP LIST_TO_SET (MAP get_vars_exp xs)))) := by
  hol4 ⟨xs⟩ (Induct
  >- (simp_ [])
  \\ qx_gen_tac x
  \\ rpt strip_tac
  \\ gvs [SUBSET_DEF, MEM_MAP, PULL_EXISTS]
  \\ (qx_gen_tac w
      \\ strip_tac)
  \\ gvs []
  \\ disj2_tac
  \\ first_x_assum irule
  \\ (qexists_tac x')
  \\ simp_ [])

/- HOL4: helper (list MEM_FLAT) -/
theorem MEM_FLAT_FLAT {α : Type} (x : α) (L : List (List α)) : MEM x (FLAT L) = ∃ l, MEM l L ∧ MEM x l := by
  induction L <;> simp [FLAT, *]

/- HOL4: ∀e. FST (freevars_aux e) ⊆ set (get_vars_exp e) ∧ SND (freevars_aux e) ⊆ set (get_vars_exp e) -/
theorem freevars_aux_subset_vars (e : exp) :
    SUBSET (Prod.fst (freevars_aux e)) (LIST_TO_SET (get_vars_exp e)) ∧
      SUBSET (Prod.snd (freevars_aux e)) (LIST_TO_SET (get_vars_exp e)) := by
  hol4 ⟨e⟩ (recInduct freevars_aux_ind
  \\ rw_ [freevars_aux_def, get_vars_exp_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ gvs [SUBSET_DEF, MEM_FLAT_FLAT, MEM_MAP, PULL_EXISTS]
  \\ rpt strip_tac
  \\ gvs [Prod.ext_iff]
  \\ simp_ [MEM_FLAT_FLAT, MEM_MAP, PULL_EXISTS]
  \\ metis_tac [])

/- HOL4: ∀e. freevars e ⊆ set (get_vars_exp e) -/
theorem freevars_subset_vars (e : exp) : SUBSET (freevars e) (LIST_TO_SET (get_vars_exp e)) := by
  hol4 ⟨e⟩ (rw_ [freevars_def, freevars_aux_subset_vars])

/- HOL4: ∀vs. DISJOINT (set (MAP FST vs)) xs ⇒ ∀n. n ∈ xs ⇒ ALOOKUP (vs ++ ys) n = ALOOKUP ys n -/
theorem disjoint_alookup_append {β α : Type} [Nonempty β] [Nonempty α] (xs : α → Prop) (ys : List (α × β)) (vs : List (α × β)) :
    DISJOINT (LIST_TO_SET (MAP Prod.fst vs)) xs → ∀ (n : α), IN n xs → ALOOKUP (APPEND vs ys) n = ALOOKUP ys n := by
  hol4 ⟨vs⟩ (Induct
  >- simp_ []
  \\ namedCases ["n val"]
  \\ rpt strip_tac
  \\ gvs []
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: DISJOINT (set (get_vars_exp e)) (set (MAP FST ys)) ⇒ ∀n. n ∈ freevars e ⇒ ALOOKUP (xs ++ ys ++ zs) n = ALOOKUP (xs ++ zs) n -/
theorem disjoint_get_vars_exp_alookup {α : Type} [Nonempty α] (e : exp) (ys : List (mlstring × α)) (xs : List (mlstring × α)) (zs : List (mlstring × α)) :
    DISJOINT (LIST_TO_SET (get_vars_exp e)) (LIST_TO_SET (MAP Prod.fst ys)) →
      ∀ (n : mlstring), IN n (freevars e) → ALOOKUP (APPEND (APPEND xs ys) zs) n = ALOOKUP (APPEND xs zs) n := by
  hol4 ⟨⟩ (once_rewrite_tac [DISJOINT_SYM]
  \\ rpt strip_tac
  \\ with_thm DISJOINT_SUBSET dxrule
  \\ disch_then (qspecl_then [freevars e] mp_tac)
  \\ impl_tac
  >- (simp_ [freevars_subset_vars])
  \\ rpt strip_tac
  \\ qsuff_tac (ALOOKUP (ys ++ zs) n = ALOOKUP zs n)
  >- (strip_tac
      \\ rewrite_tac [GSYM APPEND_ASSOC]
      \\ simp_ [ALOOKUP_APPEND])
  \\ drule_all disjoint_alookup_append
  \\ simp_ [])

/- HOL4: ∀es. DISJOINT (set (FLAT (MAP get_vars_exp es))) (set (MAP FST ys)) ⇒ EVERY (λe. ∀n. n ∈ freevars e ⇒ ALOOKUP (xs ++ ys ++ zs) n = ALOOKUP (xs ++ zs) n) es -/
theorem disjoint_get_vars_exp_every_alookup {α : Type} [Nonempty α] (ys : List (mlstring × α)) (xs : List (mlstring × α)) (zs : List (mlstring × α)) (es : List exp) :
    DISJOINT (LIST_TO_SET (FLAT (MAP get_vars_exp es))) (LIST_TO_SET (MAP Prod.fst ys)) →
      EVERY
        (fun e => ∀ (n : mlstring), IN n (freevars e) → ALOOKUP (APPEND (APPEND xs ys) zs) n = ALOOKUP (APPEND xs zs) n)
        es := by
  hol4 ⟨es⟩ (Induct
  >- (simp_ [])
  \\ rpt strip_tac
  \\ gvs [get_vars_exp_def]
  \\ drule disjoint_get_vars_exp_alookup
  \\ simp_ [])

/- HOL4: evaluate_exp st env e = (st',r) ∧ DISJOINT (set (get_vars_exp e)) (set (MAP FST ys)) ∧ st.locals = xs ++ ys ++ zs ⇒
  evaluate_exp (st with locals := xs ++ zs) env e = (st' with locals := xs ++ zs,r) -/
theorem evaluate_exp_ignore_unused (st : state) (env : sem_env) (e : exp) (st' : state) (r : exp_result value) (ys : List (mlstring × Option value)) (xs : List (mlstring × Option value)) (zs : List (mlstring × Option value)) :
    evaluate_exp st env e = (st', r) ∧
        DISJOINT (LIST_TO_SET (get_vars_exp e)) (LIST_TO_SET (MAP Prod.fst ys)) ∧
          state.locals st = APPEND (APPEND xs ys) zs →
      evaluate_exp { st with locals := APPEND xs zs } env e = ({ st' with locals := APPEND xs zs }, r) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have (∀ n, IN n (freevars e) → ALOOKUP st.locals n = ALOOKUP (xs ++ zs) n) by_
       (drule disjoint_get_vars_exp_alookup
        \\ simp_ [])
  \\ drule_all evaluate_exp_freevars
  \\ simp_ [])

/- HOL4: evaluate_exps st env es = (st',r) ∧ DISJOINT (set (FLAT (MAP get_vars_exp es))) (set (MAP FST ys)) ∧ st.locals = xs ++ ys ++ zs ⇒
  evaluate_exps (st with locals := xs ++ zs) env es = (st' with locals := xs ++ zs,r) -/
theorem evaluate_exps_ignore_unused (st : state) (env : sem_env) (es : List exp) (st' : state) (r : exp_result (List value)) (ys : List (mlstring × Option value)) (xs : List (mlstring × Option value)) (zs : List (mlstring × Option value)) :
    evaluate_exps st env es = (st', r) ∧
        DISJOINT (LIST_TO_SET (FLAT (MAP get_vars_exp es))) (LIST_TO_SET (MAP Prod.fst ys)) ∧
          state.locals st = APPEND (APPEND xs ys) zs →
      evaluate_exps { st with locals := APPEND xs zs } env es = ({ st' with locals := APPEND xs zs }, r) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have (EVERY (fun e => ∀ n, IN n (freevars e) → ALOOKUP st.locals n = ALOOKUP (xs ++ zs) n) es) by_
       (drule disjoint_get_vars_exp_every_alookup
        \\ simp_ [])
  \\ drule_all evaluate_exps_freevars
  \\ simp_ [])

/- HOL4: evaluate_rhs_exp st env lhs = (st',r) ∧ DISJOINT (set (get_vars_rhs_exp lhs)) (set (MAP FST ys)) ∧ st.locals = xs ++ ys ++ zs ⇒
  evaluate_rhs_exp (st with locals := xs ++ zs) env lhs = (st' with locals := xs ++ zs,r) -/
theorem evaluate_rhs_exp_ignore_unused (st : state) (env : sem_env) (lhs : rhs_exp) (st' : state) (r : exp_result value) (ys : List (mlstring × Option value)) (xs : List (mlstring × Option value)) (zs : List (mlstring × Option value)) :
    evaluate_rhs_exp st env lhs = (st', r) ∧
        DISJOINT (LIST_TO_SET (get_vars_rhs_exp lhs)) (LIST_TO_SET (MAP Prod.fst ys)) ∧
          state.locals st = APPEND (APPEND xs ys) zs →
      evaluate_rhs_exp { st with locals := APPEND xs zs } env lhs = ({ st' with locals := APPEND xs zs }, r) := by
  hol4 ⟨⟩ (Cases_on lhs
  \\ rpt strip_tac
  >~ [(ExpRhs)]
  >- (gvs [evaluate_rhs_exp_def, get_vars_rhs_exp_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_ignore_unused
      \\ simp_ [])
  >~ [(ArrAlloc)]
  >- (gvs [evaluate_rhs_exp_def, get_vars_rhs_exp_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ imp_res_tac evaluate_exp_ignore_unused
      \\ gvs []
      \\ gvs [alloc_array_def, AllCaseEqs]
      \\ qpat_x_assum (evaluate_exp _ _ e' = _) mp_tac
      \\ strip_tac
      \\ drule evaluate_exp_ignore_unused
      \\ disch_then (qspecl_then [ys, xs, zs] mp_tac)
      \\ simp_ []
      \\ strip_tac
      \\ simp_ []))

/- HOL4: ∀rhss st st' r.
    evaluate_rhs_exps st env rhss = (st',r) ∧ DISJOINT (set (FLAT (MAP get_vars_rhs_exp rhss))) (set (MAP FST ys)) ∧ st.locals = xs ++ ys ++ zs ⇒
    evaluate_rhs_exps (st with locals := xs ++ zs) env rhss = (st' with locals := xs ++ zs,r) -/
theorem evaluate_rhs_exps_ignore_unused (env : sem_env) (ys : List (mlstring × Option value)) (xs : List (mlstring × Option value)) (zs : List (mlstring × Option value)) (rhss : List rhs_exp) (st : state) (st' : state) (r : exp_result (List value)) :
    evaluate_rhs_exps st env rhss = (st', r) ∧
        DISJOINT (LIST_TO_SET (FLAT (MAP get_vars_rhs_exp rhss))) (LIST_TO_SET (MAP Prod.fst ys)) ∧
          state.locals st = APPEND (APPEND xs ys) zs →
      evaluate_rhs_exps { st with locals := APPEND xs zs } env rhss = ({ st' with locals := APPEND xs zs }, r) := by
  hol4 ⟨rhss st st' r⟩ (Induct
  >- (simp_ [evaluate_rhs_exps_def])
  \\ rpt strip_tac
  \\ gvs [evaluate_rhs_exps_def, get_vars_rhs_exp_def, AllCaseEqs]
  \\ imp_res_tac evaluate_rhs_exp_ignore_unused
  \\ gvs []
  \\ imp_res_tac evaluate_rhs_exp_same_locals
  \\ gvs [])

/- HOL4: update_local_aux xs m val = NONE ⇔ ¬MEM m (MAP FST xs) -/
theorem update_local_aux_none_eq {β α : Type} [Nonempty β] [Nonempty α] (xs : List (α × Option β)) (m : α) (val : β) :
    (update_local_aux xs m val = none) = ¬MEM m (MAP Prod.fst xs) := by
  hol4 ⟨⟩ (Induct_on xs
  >- (simp_ [update_local_aux_def])
  \\ namedCases ["n ov"]
  \\ gvs [update_local_aux_def, AllCaseEqs]
  \\ metis_tac [])

/- HOL4: ∀xs m. MEM m (MAP FST xs) ⇒ ∃xs₁. ∀ys. update_local_aux (xs ++ ys) m val = SOME (xs₁ ++ ys) ∧ MAP FST xs₁ = MAP FST xs -/
theorem update_local_aux_mem {β α : Type} [Nonempty β] [Nonempty α] (val : β) (xs : List (α × Option β)) (m : α) :
    MEM m (MAP Prod.fst xs) →
      ∃ xs₁,
        ∀ (ys : List (α × Option β)),
          update_local_aux (APPEND xs ys) m val = some (APPEND xs₁ ys) ∧ MAP Prod.fst xs₁ = MAP Prod.fst xs := by
  hol4 ⟨xs m⟩ (Induct
  >- (simp_ [])
  \\ namedCases ["n ov"]
  \\ rpt strip_tac
  \\ gvs [update_local_aux_def]
  \\ Cases_on (n = m)
  \\ gvs []
  >- (qexists_tac ((m, some val) :: xs)
      \\ simp_ [])
  \\ last_x_assum (qspecl_then [m] mp_tac)
  \\ impl_tac
  >- gvs []
  \\ strip_tac
  \\ qexists_tac ((n, ov) :: xs₁)
  \\ qx_gen_tac ys
  \\ first_x_assum (qspecl_then [ys] assume_tac)
  \\ gvs [])

/- HOL4: ∀xs m locals.
    ¬MEM m (MAP FST xs) ∧ update_local_aux (xs ++ ys) m val = SOME locals ⇒
    ∃rest. update_local_aux ys m val = SOME rest ∧ MAP FST rest = MAP FST ys ∧ locals = xs ++ rest -/
theorem update_local_aux_not_mem_lr {β α : Type} [Nonempty β] [Nonempty α] (ys : List (α × Option β)) (val : β) (xs : List (α × Option β)) (m : α) (locals : List (α × Option β)) :
    ¬MEM m (MAP Prod.fst xs) ∧ update_local_aux (APPEND xs ys) m val = some locals →
      ∃ rest, update_local_aux ys m val = some rest ∧ MAP Prod.fst rest = MAP Prod.fst ys ∧ locals = APPEND xs rest := by
  hol4 ⟨xs m locals⟩ (Induct
  >- (simp_ []
      \\ rpt strip_tac
      \\ drule update_local_aux_locals
      \\ simp_ [])
  \\ namedCases ["n ov"]
  \\ rpt strip_tac
  \\ gvs []
  \\ gvs [update_local_aux_def, AllCaseEqs])

/- HOL4: ∀xs m rest. ¬MEM m (MAP FST xs) ∧ update_local_aux ys m val = SOME rest ⇒ update_local_aux (xs ++ ys) m val = SOME (xs ++ rest) -/
theorem update_local_aux_not_mem_rl {β α : Type} [Nonempty β] [Nonempty α] (ys : List (α × Option β)) (val : β) (xs : List (α × Option β)) (m : α) (rest : List (α × Option β)) :
    ¬MEM m (MAP Prod.fst xs) ∧ update_local_aux ys m val = some rest →
      update_local_aux (APPEND xs ys) m val = some (APPEND xs rest) := by
  hol4 ⟨xs m rest⟩ (Induct
  >- (simp_ [])
  \\ namedCases ["n ov"]
  \\ rpt strip_tac
  \\ gvs []
  \\ gvs [update_local_aux_def, AllCaseEqs])

/- HOL4: ¬MEM m (MAP FST xs) ⇒
  (update_local_aux (xs ++ ys) m val = SOME locals ⇔ ∃rest. update_local_aux ys m val = SOME rest ∧ MAP FST rest = MAP FST ys ∧ locals = xs ++ rest) -/
theorem update_local_aux_not_mem {β α : Type} [Nonempty β] [Nonempty α] (m : α) (xs : List (α × Option β)) (ys : List (α × Option β)) (val : β) (locals : List (α × Option β)) :
    ¬MEM m (MAP Prod.fst xs) →
      (update_local_aux (APPEND xs ys) m val = some locals) =
        ∃ rest, update_local_aux ys m val = some rest ∧ MAP Prod.fst rest = MAP Prod.fst ys ∧ locals = APPEND xs rest := by
  hol4 ⟨⟩ (strip_tac
  \\ eq_tac
  >- (strip_tac
      \\ mp_tac_spec update_local_aux_not_mem_lr [ys, val, xs, m, locals] mp_tac
      \\ simp_ [])
  \\ strip_tac
  \\ gvs []
  \\ mp_tac_spec update_local_aux_not_mem_rl [ys, val, xs, m, rest] mp_tac
  \\ simp_ [])

/- HOL4: update_local_aux (xs ++ ys ++ zs) m val = SOME new_locals ∧ ¬MEM m (MAP FST ys) ⇒
  ∃xs₁ zs₁. new_locals = xs₁ ++ ys ++ zs₁ ∧ update_local_aux (xs ++ zs) m val = SOME (xs₁ ++ zs₁) ∧ MAP FST xs₁ = MAP FST xs ∧ MAP FST zs₁ = MAP FST zs -/
theorem update_local_aux_ignore_unused {β α : Type} [Nonempty β] [Nonempty α] (xs : List (α × Option β)) (ys : List (α × Option β)) (zs : List (α × Option β)) (m : α) (val : β) (new_locals : List (α × Option β)) :
    update_local_aux (APPEND (APPEND xs ys) zs) m val = some new_locals ∧ ¬MEM m (MAP Prod.fst ys) →
      ∃ xs₁ zs₁,
        new_locals = APPEND (APPEND xs₁ ys) zs₁ ∧
          update_local_aux (APPEND xs zs) m val = some (APPEND xs₁ zs₁) ∧
            MAP Prod.fst xs₁ = MAP Prod.fst xs ∧ MAP Prod.fst zs₁ = MAP Prod.fst zs := by
  hol4 ⟨⟩ (rewrite_tac [APPEND, List.append_assoc]
  \\ rpt strip_tac
  \\ Cases_on (MEM m (MAP Prod.fst xs))
  >- (drule update_local_aux_mem
      \\ disch_then (qspecl_then [val] mp_tac)
      \\ rewrite_tac [APPEND]
      \\ strip_tac
      \\ (qexists_tac xs₁
          \\ qexists_tac zs)
      \\ hol_have (update_local_aux (xs ++ (ys ++ zs)) m val = some (xs₁ ++ (ys ++ zs))) by_
           (first_x_assum (qspecl_then [ys ++ zs] mp_tac)
            \\ rw_ [])
      \\ gvs []
      \\ first_x_assum (qspecl_then [zs] assume_tac)
      \\ gvs [])
  \\ drule_all update_local_aux_not_mem_lr
  \\ strip_tac
  \\ drule_all update_local_aux_not_mem_lr
  \\ strip_tac
  \\ mp_tac_spec update_local_aux_not_mem_rl [zs, val, xs, m, rest'] mp_tac
  \\ simp_ []
  \\ strip_tac
  \\ (qexists_tac xs
      \\ qexists_tac rest')
  \\ gvs [])

/- HOL4: assign_value st env lhs val = (st',r) ∧ DISJOINT (set (get_vars_lhs_exp lhs)) (set (MAP FST ys)) ∧ st.locals = xs ++ ys ++ zs ⇒
  ∃xs₁ zs₁.
    st'.locals = xs₁ ++ ys ++ zs₁ ∧ assign_value (st with locals := xs ++ zs) env lhs val = (st' with locals := xs₁ ++ zs₁,r) ∧ MAP FST xs₁ = MAP FST xs ∧
    MAP FST zs₁ = MAP FST zs -/
theorem assign_value_ignore_unused (st : state) (env : sem_env) (lhs : lhs_exp) (val : value) (st' : state) (r : stmt_result) (ys : List (mlstring × Option value)) (xs : List (mlstring × Option value)) (zs : List (mlstring × Option value)) :
    assign_value st env lhs val = (st', r) ∧
        DISJOINT (LIST_TO_SET (get_vars_lhs_exp lhs)) (LIST_TO_SET (MAP Prod.fst ys)) ∧
          state.locals st = APPEND (APPEND xs ys) zs →
      ∃ xs₁ zs₁,
        state.locals st' = APPEND (APPEND xs₁ ys) zs₁ ∧
          assign_value { st with locals := APPEND xs zs } env lhs val = ({ st' with locals := APPEND xs₁ zs₁ }, r) ∧
            MAP Prod.fst xs₁ = MAP Prod.fst xs ∧ MAP Prod.fst zs₁ = MAP Prod.fst zs := by
  hol4 ⟨⟩ (Induct_on lhs
  \\ rpt strip_tac
  >~ [(VarLhs)]
  >- (gvs [assign_value_def, get_vars_lhs_exp_def, update_local_def, AllCaseEqs]
      >- (irule_at EQ_REFL
          \\ simp_ []
          \\ gvs [update_local_aux_none_eq])
      \\ (drule update_local_aux_ignore_unused
          \\ disch_then assume_tac)
      \\ gvs []
      \\ irule_at EQ_REFL
      \\ simp_ [])
  >~ [(ArrSelLhs)]
  >- ((rename1 (lhs_exp.ArrSelLhs arr idx))
   \\ hol_have (∀ ck s' r, evaluate_exp { st with clock := ck, locals := APPEND (APPEND xs ys) zs } env idx = (s', r) ∧ DISJOINT (LIST_TO_SET (get_vars_exp idx)) (LIST_TO_SET (MAP Prod.fst ys)) → evaluate_exp { st with clock := ck, locals := APPEND xs zs } env idx = ({ s' with locals := APPEND xs zs }, r)) by_ (rpt strip_tac
   \\ mp_tac_spec evaluate_exp_ignore_unused [{ st with clock := ck, locals := APPEND (APPEND xs ys) zs }, env, idx, s', r', ys, xs, zs] mp_tac
   \\ simp_ [])
   \\ gvs [assign_value_def, get_vars_lhs_exp_def, AllCaseEqs]
   \\ imp_res_tac evaluate_exp_with_clock
   \\ gvs []
   \\ imp_res_tac evaluate_exp_ignore_unused
   \\ gvs []
   \\ gvs [update_array_def, AllCaseEqs]
   \\ (qexists_tac xs \\ qexists_tac zs)
   \\ simp_ []
   \\ gvs []))

/- HOL4: ∀st env lhss vals st' r xs ys zs.
    assign_values st env lhss vals = (st',r) ∧ DISJOINT (set (FLAT (MAP get_vars_lhs_exp lhss))) (set (MAP FST ys)) ∧ st.locals = xs ++ ys ++ zs ⇒
    ∃xs₁ zs₁.
      st'.locals = xs₁ ++ ys ++ zs₁ ∧ assign_values (st with locals := xs ++ zs) env lhss vals = (st' with locals := xs₁ ++ zs₁,r) ∧ MAP FST xs₁ = MAP FST xs ∧
      MAP FST zs₁ = MAP FST zs -/
theorem assign_values_ignore_unused (st : state) (env : sem_env) (lhss : List lhs_exp) (vals : List value) (st' : state) (r : stmt_result) (xs : List (mlstring × Option value)) (ys : List (mlstring × Option value)) (zs : List (mlstring × Option value)) :
    assign_values st env lhss vals = (st', r) ∧
        DISJOINT (LIST_TO_SET (FLAT (MAP get_vars_lhs_exp lhss))) (LIST_TO_SET (MAP Prod.fst ys)) ∧
          state.locals st = APPEND (APPEND xs ys) zs →
      ∃ xs₁ zs₁,
        state.locals st' = APPEND (APPEND xs₁ ys) zs₁ ∧
          assign_values { st with locals := APPEND xs zs } env lhss vals = ({ st' with locals := APPEND xs₁ zs₁ }, r) ∧
            MAP Prod.fst xs₁ = MAP Prod.fst xs ∧ MAP Prod.fst zs₁ = MAP Prod.fst zs := by
  hol4 ⟨st env lhss vals st' r xs ys zs⟩ (recInduct assign_values_ind
  \\ rpt strip_tac
  \\ gvs [assign_values_def, AllCaseEqs]
  >~ [(assign_value _ _ _ _ = (_, stmt_result.Rcont))]
  >- (drule assign_value_ignore_unused
      \\ disch_then (qspecl_then [ys, xs, zs] mp_tac)
      \\ simp_ []
      \\ strip_tac
      \\ gvs []
      \\ first_x_assum (qspecl_then [xs₁, ys, zs₁] mp_tac)
      \\ simp_ []
      \\ strip_tac
      \\ (qexists_tac xs₁_1
          \\ qexists_tac zs₁_1)
      \\ gvs [])
  >~ [(assign_value _ _ _ _ = (_, stmt_result.Rstop _))]
  >- (drule assign_value_ignore_unused
      \\ disch_then (qspecl_then [ys, xs, zs] mp_tac)
      \\ simp_ []
      \\ strip_tac
      \\ (qexists_tac xs₁
          \\ qexists_tac zs₁)
      \\ gvs [])
  \\ (qexists_tac xs
      \\ qexists_tac zs)
  \\ simp_ [])

/- HOL4: set_up_call s in_ns in_vs outs = NONE ⇒ set_up_call s' in_ns in_vs outs = NONE -/
theorem set_up_call_none (s : state) (in_ns : List mlstring) (in_vs : List value) (outs : List mlstring) (s' : state) :
    set_up_call s in_ns in_vs outs = none → set_up_call s' in_ns in_vs outs = none := by
  hol4 ⟨⟩ (simp_ [set_up_call_def, AllCaseEqs])

/- HOL4: set_up_call st in_ns in_vs outs = SOME st₁ ⇒ set_up_call (st with locals := ls) in_ns in_vs outs = SOME st₁ -/
theorem set_up_call_some_with_locals (st : state) (in_ns : List mlstring) (in_vs : List value) (outs : List mlstring) (st₁ : state) (ls : List (mlstring × Option value)) :
    set_up_call st in_ns in_vs outs = some st₁ → set_up_call { st with locals := ls } in_ns in_vs outs = some st₁ := by
  hol4 ⟨⟩ (gvs [set_up_call_def, safe_zip_def, AllCaseEqs])

/- HOL4: ∀st env c st1 res xs ys zs.
    evaluate_stmt st env c = (st1,res) ∧ DISJOINT (set (get_vars_stmt c)) (set (MAP FST ys)) ∧
    st.locals = xs ++ ys ++ zs ⇒
    ∃xs1 zs1.
      st1.locals = xs1 ++ ys ++ zs1 ∧ MAP FST xs1 = MAP FST xs ∧ MAP FST zs1 = MAP FST zs ∧
      evaluate_stmt (st with locals := xs ++ zs) env c = (st1 with locals := xs1 ++ zs1,res) -/
theorem evaluate_stmt_ignore_unused (st : state) (env : sem_env) (c : statement) (st1 : state) (res : stmt_result) (xs : List (mlstring × Option value)) (ys : List (mlstring × Option value)) (zs : List (mlstring × Option value)) :
    evaluate_stmt st env c = (st1, res) ∧
        DISJOINT (LIST_TO_SET (get_vars_stmt c)) (LIST_TO_SET (MAP Prod.fst ys)) ∧
          state.locals st = APPEND (APPEND xs ys) zs →
      ∃ xs1 zs1,
        state.locals st1 = APPEND (APPEND xs1 ys) zs1 ∧
          MAP Prod.fst xs1 = MAP Prod.fst xs ∧
            MAP Prod.fst zs1 = MAP Prod.fst zs ∧
              evaluate_stmt { st with locals := APPEND xs zs } env c = ({ st1 with locals := APPEND xs1 zs1 }, res) := by
  hol4 ⟨st env c st1 res xs ys zs⟩ (recInduct evaluate_stmt_ind
  \\ rpt strip_tac
  >~ [(statement.Skip)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ strip_tac
      \\ qexists_tac xs
      \\ qexists_tac zs
      \\ gvs [])
  >~ [(statement.Assert e)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ fs [get_vars_stmt_def]
      \\ simp_ [evaluate_stmt_def]
      \\ namedCases_on (evaluate_exp st₀ env e) ["st₁ r₁"]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ imp_res_tac evaluate_exp_ignore_unused
      \\ gvs []
      \\ namedCases_on (r₁) ["v", "err"]
      \\ simp_ []
      \\ TRY (Cases_on (v = value.BoolV True))
      \\ simp_ []
      \\ strip_tac
      \\ qexists_tac xs
      \\ qexists_tac zs
      \\ gvs [])
  >~ [(statement.Then _ _)]
  >- (gvs [evaluate_stmt_def, get_vars_stmt_def, AllCaseEqs]
      \\ first_x_assum (qspecl_then [xs, ys, zs] mp_tac)
      \\ simp_ []
      \\ rpt strip_tac
      \\ TRY (first_x_assum (qspecl_then [xs1, ys, zs1] mp_tac)
              \\ simp_ []
              \\ rpt strip_tac)
      \\ TRY (qexists_tac xs1_1
              \\ qexists_tac zs1_1
              \\ gvs []
              \\ done)
      \\ qexists_tac xs1
      \\ qexists_tac zs1
      \\ gvs [])
  >~ [(statement.If _ _ _)]
  >- (gvs [evaluate_stmt_def, get_vars_stmt_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ imp_res_tac evaluate_exp_ignore_unused
      \\ gvs []
      \\ TRY (qexists_tac xs
              \\ qexists_tac zs
              \\ gvs []
              \\ done)
      \\ imp_res_tac do_cond_some_cases
      \\ gvs []
      \\ first_x_assum (qspecl_then [xs, ys, zs] mp_tac)
      \\ simp_ []
      \\ metis_tac [])
  >~ [(statement.Dec lcl body)]
  >- (namedCases_on (lcl) ["n ty"]
      \\ gvs [evaluate_stmt_def, get_vars_stmt_def]
      \\ namedCases_on (evaluate_stmt (declare_local st₀ n) env body) ["st₂ r₂"]
      \\ gvs [declare_local_def]
      \\ first_x_assum (qspecl_then [(n, none) :: xs, ys, zs] mp_tac)
      \\ simp_ []
      \\ rpt strip_tac
      \\ namedCases_on (xs1) ["", "b xs2"]
      \\ gvs [pop_locals_def, safe_drop_def]
      \\ qexists_tac xs2
      \\ qexists_tac zs1
      \\ gvs [pop_locals_def, safe_drop_def])
  >~ [(statement.Assign ass)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ fs [get_vars_stmt_def]
      \\ simp_ [evaluate_stmt_def]
      \\ namedCases_on (evaluate_rhs_exps st₀ env (MAP Prod.snd ass)) ["st₁ r₁"]
      \\ imp_res_tac evaluate_rhs_exps_same_locals
      \\ imp_res_tac evaluate_rhs_exps_ignore_unused
      \\ gvs []
      \\ namedCases_on (r₁) ["vals", "err"]
      \\ simp_ []
      \\ strip_tac
      \\ TRY (drule assign_values_ignore_unused
              \\ disch_then (qspecl_then [ys, xs, zs] mp_tac)
              \\ simp_ []
              \\ rpt strip_tac
              \\ qexists_tac xs₁
              \\ qexists_tac zs₁
              \\ gvs []
              \\ done)
      \\ qexists_tac xs
      \\ qexists_tac zs
      \\ gvs [])
  >~ [(statement.While _ _ _ _ _)]
  >- (gvs [evaluate_stmt_def, get_vars_stmt_def, AllCaseEqs]
      \\ TRY (qexists_tac xs
              \\ qexists_tac zs
              \\ gvs []
              \\ done)
      \\ hol_have ((dafny_evaluate.dec_clock st₀).locals = APPEND (APPEND xs ys) zs) by_ (gvs [dec_clock_def])
      \\ imp_res_tac evaluate_exp_ignore_unused
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [dec_clock_def]
      \\ TRY (qexists_tac xs
              \\ qexists_tac zs
              \\ gvs [dec_clock_def, STOP_def]
              \\ done)
      \\ first_x_assum (qspecl_then [xs, ys, zs] mp_tac)
      \\ simp_ []
      \\ rpt strip_tac
      \\ TRY (first_x_assum (qspecl_then [xs1, ys, zs1] mp_tac)
              \\ simp_ [STOP_def, get_vars_stmt_def]
              \\ rpt strip_tac)
      \\ TRY (qexists_tac xs1_1
              \\ qexists_tac zs1_1
              \\ gvs [dec_clock_def, STOP_def]
              \\ done)
      \\ qexists_tac xs1
      \\ qexists_tac zs1
      \\ gvs [dec_clock_def, STOP_def])
  >~ [(statement.Print e t)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ fs [get_vars_stmt_def]
      \\ simp_ [evaluate_stmt_def]
      \\ namedCases_on (evaluate_exp st₀ env e) ["st₁ r₁"]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ imp_res_tac evaluate_exp_ignore_unused
      \\ gvs []
      \\ namedCases_on (r₁) ["v", "err"]
      \\ simp_ []
      \\ TRY (Cases_on (value_has_type t v))
      \\ simp_ []
      \\ strip_tac
      \\ qexists_tac xs
      \\ qexists_tac zs
      \\ gvs [])
  >~ [(statement.MetCall _ _ _)]
  >- (last_x_assum kall_tac
   \\ qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
   \\ fs [get_vars_stmt_def]
   \\ simp_ [evaluate_stmt_def]
   \\ namedCases_on (dafny_semanticPrimitives.get_member name env.prog) ["", "mem"]
   \\ TRY (Cases_on mem)
   \\ simp_ []
   \\ TRY (strip_tac \\ qexists_tac xs \\ qexists_tac zs \\ gvs [] \\ done)
   \\ namedCases_on (evaluate_exps st₀ env args) ["st₁ r₁"]
   \\ imp_res_tac evaluate_exp_with_clock
   \\ imp_res_tac evaluate_exps_ignore_unused
   \\ gvs []
   \\ namedCases_on (r₁) ["in_vs", "err"]
   \\ simp_ []
   \\ TRY (strip_tac \\ qexists_tac xs \\ qexists_tac zs \\ gvs [] \\ done)
   \\ namedCases_on (set_up_call { st₀ with clock := ck } (MAP Prod.fst l) in_vs (MAP Prod.fst l''''')) ["", "st₂"]
   \\ TRY (imp_res_tac set_up_call_none)
   \\ TRY (imp_res_tac set_up_call_some_with_locals)
   \\ simp_ []
   \\ TRY (strip_tac \\ qexists_tac xs \\ qexists_tac zs \\ gvs [] \\ done)
   \\ Cases_on (st₂.clock = 0)
   \\ namedCases_on (evaluate_stmt (dafny_evaluate.dec_clock st₂) env s) ["st₃ r₃"]
   \\ namedCases_on (r₃) ["", "stp"]
   \\ TRY (Cases_on stp)
   \\ namedCases_on (OPT_MMAP (read_local st₃.locals) (MAP Prod.fst l''''')) ["", "out_vs"]
   \\ TRY (Cases_on (lhss.length = out_vs.length))
   \\ simp_ [restore_caller_def]
   \\ strip_tac
   \\ TRY (drule assign_values_ignore_unused \\ disch_then (qspecl_then [ys, xs, zs] mp_tac) \\ simp_ [] \\ rpt strip_tac \\ qexists_tac xs₁ \\ qexists_tac zs₁ \\ gvs [] \\ done)
   \\ qexists_tac xs
   \\ qexists_tac zs
   \\ gvs [])
  >~ [(statement.Return)]
  >- (gvs [evaluate_stmt_def]
      \\ qexists_tac xs
      \\ qexists_tac zs
      \\ gvs [dec_clock_def, STOP_def]))

/- HOL4: ∀st env c st1 res xs ys zs.
    eval_stmt st env c st1 res ∧ DISJOINT (set (get_vars_stmt c)) (set (MAP FST ys)) ∧ st.locals = xs ++ ys ++ zs ⇒
    ∃xs1 zs1.
      st1.locals = xs1 ++ ys ++ zs1 ∧ MAP FST xs1 = MAP FST xs ∧ MAP FST zs1 = MAP FST zs ∧
      eval_stmt (st with locals := xs ++ zs) env c (st1 with locals := xs1 ++ zs1) res -/
theorem eval_stmt_ignore_unused (st : state) (env : sem_env) (c : statement) (st1 : state) (res : stmt_result) (xs : List (mlstring × Option value)) (ys : List (mlstring × Option value)) (zs : List (mlstring × Option value)) :
    eval_stmt st env c st1 res ∧
        DISJOINT (LIST_TO_SET (get_vars_stmt c)) (LIST_TO_SET (MAP Prod.fst ys)) ∧
          state.locals st = APPEND (APPEND xs ys) zs →
      ∃ xs1 zs1,
        state.locals st1 = APPEND (APPEND xs1 ys) zs1 ∧
          MAP Prod.fst xs1 = MAP Prod.fst xs ∧
            MAP Prod.fst zs1 = MAP Prod.fst zs ∧
              eval_stmt { st with locals := APPEND xs zs } env c { st1 with locals := APPEND xs1 zs1 } res := by
  hol4 ⟨⟩ (simp_ [eval_stmt_def]
  \\ rw_ []
  \\ drule evaluate_stmt_ignore_unused
  \\ simp_ []
  \\ disch_then drule
  \\ disch_then (qspecl_then [xs, zs] mp_tac)
  \\ impl_tac
  >- simp_ []
  \\ strip_tac
  \\ first_x_assum irule_at
  \\ simp_ []
  \\ first_x_assum irule_at
  \\ simp_ [])

/- HOL4: eval_stmt (st with locals := ys ++ zs) env c st1 res ∧ DISJOINT (set (get_vars_stmt c)) (set (MAP FST ys)) ⇒
  ∃zs1. st1.locals = ys ++ zs1 ∧ MAP FST zs1 = MAP FST zs ∧ eval_stmt (st with locals := zs) env c (st1 with locals := zs1) res -/
theorem eval_stmt_ignore_unused_prefix (ys : List (mlstring × Option value)) (zs : List (mlstring × Option value)) (st : state) (env : sem_env) (c : statement) (st1 : state) (res : stmt_result) :
    eval_stmt { st with locals := APPEND ys zs } env c st1 res ∧
        DISJOINT (LIST_TO_SET (get_vars_stmt c)) (LIST_TO_SET (MAP Prod.fst ys)) →
      ∃ zs1,
        state.locals st1 = APPEND ys zs1 ∧
          MAP Prod.fst zs1 = MAP Prod.fst zs ∧ eval_stmt { st with locals := zs } env c { st1 with locals := zs1 } res := by
  hol4 ⟨⟩ (strip_tac
  \\ mp_tac_spec eval_stmt_ignore_unused [{ st with locals := APPEND ys zs }, env, c, st1, res, ([] : List (mlstring × Option value)), ys, zs] mp_tac
  \\ simp_ []
  \\ strip_tac
  \\ gvs [])

/- HOL4: eval_stmt (st1 with locals := ds1 ++ st1.locals) env body st2 ret ∧
  strict_locals_ok (MAP (λv. (v,IntT)) (MAP FST ds1) ++ locals) st2.locals ∧
  DISJOINT (set (MAP FST locals)) (set (MAP FST ds1)) ∧ DISJOINT (set (get_vars_stmt body)) (set (MAP FST ds1)) ∧
  state_inv st2 ⇒
  ∃rest.
    (∀v. ¬MEM v (MAP FST ds1) ⇒ ALOOKUP rest v = ALOOKUP st2.locals v) ∧ strict_locals_ok locals rest ∧
    eval_stmt st1 env body (st2 with locals := rest) ret ∧ state_inv (st2 with locals := rest) ∧
    ∀e v.
      eval_exp st2 env e v ∧ DISJOINT (set (get_vars_exp e)) (set (MAP FST ds1)) ⇒
      eval_exp (st2 with locals := rest) env e v -/
theorem eval_stmt_drop_locals (ds1 : List (mlstring × Option value)) (st1 : state) (env : sem_env) (body : statement) (st2 : state) (ret : stmt_result) (locals : List (mlstring × type)) :
    eval_stmt { st1 with locals := APPEND ds1 (state.locals st1) } env body st2 ret ∧
        strict_locals_ok (APPEND (MAP (fun v => (v, type.IntT)) (MAP Prod.fst ds1)) locals) (state.locals st2) ∧
          DISJOINT (LIST_TO_SET (MAP Prod.fst locals)) (LIST_TO_SET (MAP Prod.fst ds1)) ∧
            DISJOINT (LIST_TO_SET (get_vars_stmt body)) (LIST_TO_SET (MAP Prod.fst ds1)) ∧ state_inv st2 →
      ∃ rest,
        (∀ (v : mlstring), ¬MEM v (MAP Prod.fst ds1) → ALOOKUP rest v = ALOOKUP (state.locals st2) v) ∧
          strict_locals_ok locals rest ∧
            eval_stmt st1 env body { st2 with locals := rest } ret ∧
              state_inv { st2 with locals := rest } ∧
                ∀ (e : exp) (v : value),
                  eval_exp st2 env e v ∧ DISJOINT (LIST_TO_SET (get_vars_exp e)) (LIST_TO_SET (MAP Prod.fst ds1)) →
                    eval_exp { st2 with locals := rest } env e v := by
  hol4 ⟨⟩ (strip_tac
  \\ drule_all eval_stmt_ignore_unused_prefix
  \\ strip_tac
  \\ gvs []
  \\ first_x_assum irule_at
  \\ gvs [state_inv_def]
  >- simp_ [ALOOKUP_APPEND, AllCaseEqs, ALOOKUP_NONE]
  >- (qpat_x_assum (strict_locals_ok _ _) mp_tac
      \\ fs [strict_locals_ok_def, DNF_ss, ALL_DISTINCT_APPEND]
      \\ rw_ []
      \\ first_x_assum drule
      \\ gvs [ALOOKUP_APPEND, AllCaseEqs]
      \\ qsuff_tac (ALOOKUP ds1 n = none)
      >- fs []
      \\ simp_ [ALOOKUP_NONE]
      \\ fs [IN_DISJOINT, MEM_MAP, PULL_EXISTS, EXISTS_PROD]
      \\ metis_tac [])
  >- fs [locals_inv_def]
  \\ rpt strip_tac
  \\ irule eval_exp_freevars_lemma
  \\ qexists_tac (st2.locals)
  \\ reverse conj_tac
  >- (hol_have (({ st2 with locals := APPEND ds1 zs1 }) = st2) by_ gvs [state_component_equality]
   \\ metis_tac [])
  \\ fs [ALOOKUP_APPEND, AllCaseEqs, DNF_ss]
  \\ rw_ []
  \\ disj1_tac
  \\ simp_ [ALOOKUP_NONE]
  \\ with_thm freevars_subset_vars (qspecl_then [e] assume_tac)
  \\ gvs [IN_DISJOINT, SUBSET_DEF]
  \\ metis_tac [])

/- HOL4: DISJOINT (set (MAP FST vs)) (freevars e) ⇒ (eval_exp st env e v ⇔ eval_exp (st with locals := vs ++ st.locals) env e v) -/
theorem disjoint_freevars_eval_exp_locals (vs : List (mlstring × Option value)) (e : exp) (st : state) (env : sem_env) (v : value) :
    DISJOINT (LIST_TO_SET (MAP Prod.fst vs)) (freevars e) →
      eval_exp st env e v = eval_exp { st with locals := APPEND vs (state.locals st) } env e v := by
  hol4 ⟨⟩ (strip_tac
  \\ drule disjoint_alookup_append
  \\ disch_then (qspecl_then [st.locals] assume_tac)
  \\ mp_tac_spec eval_exp_freevars [e, vs ++ st.locals, st.locals, st, env, v] mp_tac
  \\ impl_tac
  >- simp_ []
  \\ strip_tac
  \\ gvs [])

/- HOL4: DISJOINT (set (get_vars_exp e)) (set (MAP FST vs)) ⇒ (eval_exp st env e v ⇔ eval_exp (st with locals := vs ++ st.locals) env e v) -/
theorem disjoint_vars_eval_exp_locals (e : exp) (vs : List (mlstring × Option value)) (st : state) (env : sem_env) (v : value) :
    DISJOINT (LIST_TO_SET (get_vars_exp e)) (LIST_TO_SET (MAP Prod.fst vs)) →
      eval_exp st env e v = eval_exp { st with locals := APPEND vs (state.locals st) } env e v := by
  hol4 ⟨⟩ (once_rewrite_tac [DISJOINT_SYM]
  \\ strip_tac
  \\ with_thm DISJOINT_SUBSET dxrule
  \\ disch_then (qspecl_then [freevars e] mp_tac)
  \\ impl_tac
  >- (simp_ [freevars_subset_vars])
  \\ rewrite_tac [disjoint_freevars_eval_exp_locals])

/- HOL4: eval_exp st env e v ∧ ¬MEM ds_var (get_vars_exp e) ⇒ eval_exp (st with locals := (ds_var,ov)::st.locals) env e v -/
theorem not_mem_var_eval_exp_locals (st : state) (env : sem_env) (e : exp) (v : value) (ds_var : mlstring) (ov : Option value) :
    eval_exp st env e v ∧ ¬MEM ds_var (get_vars_exp e) →
      eval_exp { st with locals := (ds_var, ov) :: state.locals st } env e v := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have (DISJOINT (LIST_TO_SET (get_vars_exp e)) (LIST_TO_SET (MAP Prod.fst [(ds_var, ov)]))) by_ (gvs [])
  \\ mp_tac_spec disjoint_vars_eval_exp_locals [e, [(ds_var, ov)], st, env, v] mp_tac
  \\ gvs [])

/- HOL4: eval_true st1 env guard ∧ DISJOINT (set (get_vars_exp guard)) (set (MAP FST ds1)) ⇒ eval_true (st1 with locals := ds1 ++ st1.locals) env guard -/
theorem eval_true_drop_unused (st1 : state) (env : sem_env) (guard : exp) (ds1 : List (mlstring × Option value)) :
    eval_true st1 env guard ∧ DISJOINT (LIST_TO_SET (get_vars_exp guard)) (LIST_TO_SET (MAP Prod.fst ds1)) →
      eval_true { st1 with locals := APPEND ds1 (state.locals st1) } env guard := by
  hol4 ⟨⟩ (simp_ [eval_true_def]
  \\ strip_tac
  \\ dep_rewrite [GSYM disjoint_vars_eval_exp_locals]
  \\ simp_ [])

/- HOL4: eval_true s env (dec_assum var d) ⇔ ∃ds_val. eval_exp s env d ds_val ∧ eval_exp s env (Var var) ds_val -/
theorem eval_true_dec_assum_eq (s : state) (env : sem_env) (var : mlstring) (d : exp) :
    eval_true s env (dec_assum var d) = ∃ ds_val, eval_exp s env d ds_val ∧ eval_exp s env (exp.Var var) ds_val := by
  hol4 ⟨⟩ (simp_ [eval_true_def, dec_assum_def]
  \\ eq_tac
  >- (simp_ [eval_exp_def, PULL_EXISTS]
      \\ rpt strip_tac
      \\ gvs [evaluate_exp_def, do_sc_def, do_bop_def, AllCaseEqs]
      \\ gvs []
      \\ metis_tac [])
  \\ simp_ [eval_exp_def, evaluate_exp_def, do_sc_def, do_bop_def, PULL_EXISTS]
  \\ rpt strip_tac
  \\ gvs [AllCaseEqs])

/- HOL4: ¬MEM ds_var (get_vars_exp d) ∧ eval_exp (s with locals := xs) env d ds_val ⇒ eval_true (s with locals := (ds_var,SOME ds_val)::xs) env (dec_assum ds_var d) -/
theorem eval_exp_eval_true_dec_assum (ds_var : mlstring) (d : exp) (xs : List (mlstring × Option value)) (s : state) (env : sem_env) (ds_val : value) :
    ¬MEM ds_var (get_vars_exp d) ∧ eval_exp { s with locals := xs } env d ds_val →
      eval_true { s with locals := (ds_var, some ds_val) :: xs } env (dec_assum ds_var d) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ [eval_true_dec_assum_eq]
  \\ qexists_tac (ds_val)
  \\ mp_tac_spec not_mem_var_eval_exp_locals [({ s with locals := xs }), env, d, ds_val, ds_var, (some ds_val)] mp_tac
  \\ simp_ []
  \\ strip_tac
  \\ simp_ [eval_exp_def, evaluate_exp_def, read_local_def, state_component_equality])

/- HOL4: ∀ds ds_vars.
    ¬MEM ds_var ds_vars ∧ ¬MEM ds_var (FLAT (MAP get_vars_exp ds)) ∧ EVERY (eval_true (s with locals := xs) env) (MAP2 dec_assum ds_vars ds) ⇒
    EVERY (eval_true (s with locals := (ds_var,ov)::xs) env) (MAP2 dec_assum ds_vars ds) -/
theorem every_eval_true_dec_assum (ds_var : mlstring) (xs : List (mlstring × Option value)) (s : state) (env : sem_env) (ov : Option value) (ds : List exp) (ds_vars : List mlstring) :
    ¬MEM ds_var ds_vars ∧
        ¬MEM ds_var (FLAT (MAP get_vars_exp ds)) ∧
          EVERY (eval_true { s with locals := xs } env) (MAP2 dec_assum ds_vars ds) →
      EVERY (eval_true { s with locals := (ds_var, ov) :: xs } env) (MAP2 dec_assum ds_vars ds) := by
  hol4 ⟨ds ds_vars⟩ (Induct
  >- (simp_ [MAP2_def])
  \\ qx_gen_tac d
  \\ namedCases ["", "ds_var' ds_vars"]
  >- (simp_ [MAP2_def])
  \\ rpt strip_tac
  \\ gvs [MAP2_def]
  \\ gvs [eval_true_dec_assum_eq]
  \\ (rename1 (eval_exp _ _ _ ds_val))
  \\ qexists_tac (ds_val)
  \\ imp_res_tac not_mem_var_eval_exp_locals
  \\ mp_tac_spec not_mem_var_eval_exp_locals [({ s with locals := xs }), env, (exp.Var ds_var'), ds_val, ds_var, ov] mp_tac
  \\ simp_ [get_vars_exp_def])

/- HOL4: ∀ds ds_vals ds_vars.
    LIST_REL (λe v. eval_exp st1 env e v) ds ds_vals ∧ LENGTH ds_vals = LENGTH ds_vars ∧ DISJOINT (set (FLAT (MAP get_vars_exp ds))) (set ds_vars) ∧
    ALL_DISTINCT ds_vars ⇒
    EVERY (eval_true (st1 with locals := ZIP (ds_vars,MAP SOME ds_vals) ++ st1.locals) env) (MAP2 dec_assum ds_vars ds) -/
theorem IMP_dec_assum_no_abbrev (st1 : state) (env : sem_env) (ds : List exp) (ds_vals : List value) (ds_vars : List mlstring) :
    LIST_REL (fun e v => eval_exp st1 env e v) ds ds_vals ∧
        LENGTH ds_vals = LENGTH ds_vars ∧
          DISJOINT (LIST_TO_SET (FLAT (MAP get_vars_exp ds))) (LIST_TO_SET ds_vars) ∧ ALL_DISTINCT ds_vars →
      EVERY (eval_true { st1 with locals := APPEND (ZIP (ds_vars, MAP some ds_vals)) (state.locals st1) } env)
        (MAP2 dec_assum ds_vars ds) := by
  hol4 ⟨ds ds_vals ds_vars⟩ (Induct
  >- (simp_ [MAP2_def])
  \\ qx_gen_tac d
  \\ namedCases ["", "ds_val ds_vals"]
  >- (simp_ [])
  \\ namedCases ["", "ds_var ds_vars"]
  >- (simp_ [MAP2_def])
  \\ rpt strip_tac
  \\ gvs [MAP2_def]
  \\ last_x_assum (qspecl_then [ds_vals, ds_vars] mp_tac)
  \\ simp_ []
  \\ strip_tac
  \\ conj_tac
  >- (irule eval_exp_eval_true_dec_assum
      \\ gvs []
      \\ mp_tac_spec disjoint_vars_eval_exp_locals [d, (ZIP (ds_vars, MAP some ds_vals)), st1, env, ds_val] mp_tac
      \\ gvs [MAP_ZIP])
  \\ drule_all every_eval_true_dec_assum
  \\ simp_ [])

/- HOL4: LIST_REL (λe v. eval_exp st1 env e v) ds ds_vals ∧ Abbrev (ds1 = ZIP (ds_vars,MAP SOME ds_vals)) ∧ LENGTH ds_vals = LENGTH ds_vars ∧
  DISJOINT (set (FLAT (MAP get_vars_exp ds))) (set ds_vars) ∧ ALL_DISTINCT ds_vars ⇒
  EVERY (eval_true (st1 with locals := ds1 ++ st1.locals) env) (MAP2 dec_assum ds_vars ds) -/
theorem IMP_dec_assum (st1 : state) (env : sem_env) (ds : List exp) (ds_vals : List value) (ds1 : List (mlstring × Option value)) (ds_vars : List mlstring) :
    LIST_REL (fun e v => eval_exp st1 env e v) ds ds_vals ∧
        Abbrev (ds1 = ZIP (ds_vars, MAP some ds_vals)) ∧
          LENGTH ds_vals = LENGTH ds_vars ∧
            DISJOINT (LIST_TO_SET (FLAT (MAP get_vars_exp ds))) (LIST_TO_SET ds_vars) ∧ ALL_DISTINCT ds_vars →
      EVERY (eval_true { st1 with locals := APPEND ds1 (state.locals st1) } env) (MAP2 dec_assum ds_vars ds) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ unabbrev_all_tac
  \\ drule_all IMP_dec_assum_no_abbrev
  \\ simp_ [])

/- HOL4: state_inv st ⇒ state_inv (st with locals := (n,NONE)::st.locals) -/
theorem state_inv_with_locals_cons_none (st : state) (n : mlstring) :
    state_inv st → state_inv { st with locals := (n, none) :: state.locals st } := by
  hol4 ⟨⟩ (gvs [state_inv_def, locals_inv_def]
  \\ rpt strip_tac
  \\ gvs [AllCaseEqs]
  \\ first_x_assum drule
  \\ simp_ [])

/- HOL4: state_inv st ⇒ state_inv (st with locals := DROP n st.locals) -/
theorem state_inv_with_locals_drop (st : state) (n : Nat) :
    state_inv st → state_inv { st with locals := DROP n (state.locals st) } := by
  hol4 ⟨⟩ (simp_ [state_inv_def, locals_inv_def]
  \\ rpt strip_tac
  \\ TRY (irule EVERY_DROP)
  \\ simp_ [])

/- HOL4: locals_inv heap (REVERSE xs) ⇔ locals_inv heap xs -/
theorem locals_inv_reverse {α : Type} [Nonempty α] (heap : List heap_value) (xs : List (α × Option value)) :
    locals_inv heap (REVERSE xs) = locals_inv heap xs := by
  hol4 ⟨⟩ (simp_ [locals_inv_def, EVERY_REVERSE])

/- HOL4: locals_inv heap (xs ++ ys) ⇔ locals_inv heap xs ∧ locals_inv heap ys -/
theorem locals_inv_append {α : Type} [Nonempty α] (heap : List heap_value) (xs : List (α × Option value)) (ys : List (α × Option value)) :
    locals_inv heap (APPEND xs ys) = (locals_inv heap xs ∧ locals_inv heap ys) := by
  hol4 ⟨⟩ (simp_ [locals_inv_def, EVERY_APPEND])

/- HOL4: ∀xs n. LENGTH xs = n ⇒ locals_inv heap (ZIP (xs,REPLICATE n NONE)) -/
theorem locals_inv_zip_none {α : Type} [Nonempty α] (heap : List heap_value) (xs : List α) (n : Nat) :
    LENGTH xs = n → locals_inv heap (ZIP (xs, REPLICATE n none)) := by
  hol4 ⟨xs n⟩ (Induct
  >- (simp_ [locals_inv_def])
  \\ rpt strip_tac
  \\ gvs []
  \\ rewrite_tac [locals_inv_cons]
  \\ simp_ [])

/- HOL4: EVERY (value_inv heap) vs ∧ LENGTH ns = LENGTH vs ⇒ locals_inv heap (ZIP (ns,MAP SOME vs)) -/
theorem locals_inv_zip_some {α : Type} [Nonempty α] (heap : List heap_value) (vs : List value) (ns : List α) :
    EVERY (value_inv heap) vs ∧ LENGTH ns = LENGTH vs → locals_inv heap (ZIP (ns, MAP some vs)) := by
  hol4 ⟨⟩ (simp_ [locals_inv_def, EVERY_MEM]
  \\ rpt strip_tac
  \\ gvs []
  \\ drule MEM_MAP_SND
  \\ simp_ [MAP_ZIP]
  \\ simp_ [MEM_MAP])

/- HOL4: EVERY (λe. can_get_type e) (MAP Var ns) -/
theorem can_get_type_map_var (ns : List mlstring) : EVERY (fun e => can_get_type e) (MAP exp.Var ns) := by
  hol4 ⟨⟩ (simp_ [EVERY_MEM]
  \\ rpt strip_tac
  \\ gvs [MEM_MAP, can_get_type_def])

/- HOL4: ∀v. eval_exp st1 env1 e1 v ∧ eval_exp st2 env2 e2 v ⇒ evaluate_exp_num st1 env1 e1 = evaluate_exp_num st2 env2 e2 -/
theorem IMP_evaluate_exp_num_2 (st1 : state) (env1 : sem_env) (e1 : exp) (st2 : state) (env2 : sem_env) (e2 : exp) (v : value) :
    eval_exp st1 env1 e1 v ∧ eval_exp st2 env2 e2 v → evaluate_exp_num st1 env1 e1 = evaluate_exp_num st2 env2 e2 := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have ((fun v => eval_exp st1 env1 e1 v) = (fun v => eval_exp st2 env2 e2 v)) by_
       (simp_ [FUN_EQ_THM]
        \\ rw_ []
        \\ metis_tac [eval_exp_11])
  \\ simp_ [evaluate_exp_num_def, evaluate_exp_total_def])

/- HOL4: ∀ds_n ds_vals ds_vars.
    ds_n < LENGTH ds_vals ∧ LENGTH ds_vars = LENGTH ds_vals ∧ ALL_DISTINCT ds_vars ⇒
    ALOOKUP (ZIP (ds_vars,MAP SOME ds_vals) ++ rest) ds_vars❲ds_n❳ = SOME (SOME ds_vals❲ds_n❳) -/
theorem alookup_zip_lemma_el {β α : Type} [Nonempty β] [Nonempty α] (rest : List (β × Option α)) (ds_n : Nat) (ds_vals : List α) (ds_vars : List β) :
    ds_n < LENGTH ds_vals ∧ LENGTH ds_vars = LENGTH ds_vals ∧ ALL_DISTINCT ds_vars →
      ALOOKUP (APPEND (ZIP (ds_vars, MAP some ds_vals)) rest) (EL ds_n ds_vars) = some (some (EL ds_n ds_vals)) := by
  hol4 ⟨ds_n ds_vals ds_vars⟩ (Induct_on ds_vals
  >- (simp_ [])
  \\ qx_gen_tac ds_val
  \\ namedCases ["", "ds_n'"]
  \\ simp_ []
  \\ namedCases ["", "ds_var ds_vars'"]
  \\ simp_ []
  \\ rpt strip_tac
  \\ CASE_TAC
  \\ gvs []
  \\ hol_have (ds_n' < LENGTH ds_vars') by_ (gvs [])
  \\ drule EL_MEM
  \\ strip_tac
  \\ gvs [])

/- HOL4: ∀lhss v. MEM (VarLhs v) lhss ⇒ MEM v (FLAT (MAP get_vars_lhs_exp lhss)) -/
theorem mem_varlhs_get_vars (lhss : List lhs_exp) (v : mlstring) :
    MEM (lhs_exp.VarLhs v) lhss → MEM v (FLAT (MAP get_vars_lhs_exp lhss)) := by
  hol4 ⟨lhss v⟩ (Induct
  >- (simp_ [])
  \\ rpt strip_tac
  \\ gvs []
  \\ simp_ [get_vars_lhs_exp_def])

/- HOL4: ∀body v. assigned_in body v ⇒ MEM v (get_vars_stmt body) -/
theorem assign_in_IMP_get_vars_stmt (body : statement) (v : mlstring) :
    assigned_in body v → MEM v (get_vars_stmt body) := by
  hol4 ⟨body v⟩ (recInduct assigned_in_ind
  \\ rpt strip_tac
  \\ gvs [assigned_in_def, get_vars_stmt_def]
  \\ TRY (drule mem_varlhs_get_vars
          \\ simp_ [])
  \\ metis_tac [])

/- HOL4: ∀locals locals'. update_local_aux locals var val = SOME locals' ∧ IS_SOME_SOME (ALOOKUP locals v) ⇒ IS_SOME_SOME (ALOOKUP locals' v) -/
theorem update_local_assigned_inv {β α : Type} [Nonempty β] [Nonempty α] (var : α) (val : β) (v : α) (locals : List (α × Option β)) (locals' : List (α × Option β)) :
    update_local_aux locals var val = some locals' ∧ IS_SOME_SOME (ALOOKUP locals v) → IS_SOME_SOME (ALOOKUP locals' v) := by
  hol4 ⟨locals locals'⟩ (Induct
  >- (simp_ [update_local_aux_def])
  \\ namedCases ["n ov"]
  \\ simp_ [update_local_aux_def]
  \\ Cases_on (n = var)
  \\ gvs []
  >- (Cases_on (n = v)
      \\ gvs [IS_SOME_SOME_def])
  \\ CASE_TAC
  \\ gvs []
  \\ Cases_on (n = v)
  \\ gvs [])

/- HOL4: update_local s var val = SOME s' ∧ IS_SOME_SOME (ALOOKUP s.locals v) ⇒ IS_SOME_SOME (ALOOKUP s'.locals v) -/
theorem update_local_assigned_inv_2 (s : state) (var : mlstring) (val : value) (s' : state) (v : mlstring) :
    update_local s var val = some s' ∧ IS_SOME_SOME (ALOOKUP (state.locals s) v) →
      IS_SOME_SOME (ALOOKUP (state.locals s') v) := by
  hol4 ⟨⟩ (simp_ [update_local_def]
  \\ CASE_TAC
  \\ rpt strip_tac
  \\ gvs []
  \\ drule_all update_local_assigned_inv
  \\ strip_tac
  \\ gvs [])

/- HOL4: assign_value s env lhs rhs = (s',r) ∧ IS_SOME_SOME (ALOOKUP s.locals v) ⇒ IS_SOME_SOME (ALOOKUP s'.locals v) -/
theorem assign_value_assigned_inv (s : state) (env : sem_env) (lhs : lhs_exp) (rhs : value) (s' : state) (r : stmt_result) (v : mlstring) :
    assign_value s env lhs rhs = (s', r) ∧ IS_SOME_SOME (ALOOKUP (state.locals s) v) →
      IS_SOME_SOME (ALOOKUP (state.locals s') v) := by
  hol4 ⟨⟩ (Cases_on lhs
  >~ [(VarLhs)]
  >- (simp_ [assign_value_def]
      \\ CASE_TAC
      \\ strip_tac
      \\ gvs []
      \\ drule_all update_local_assigned_inv_2
      \\ simp_ [])
  >~ [(ArrSelLhs)]
  >- (simp_ [assign_value_def]
      \\ CASE_TAC
      \\ (with_thm evaluate_exp_with_clock dxrule
          \\ disch_then assume_tac)
      \\ gvs []
      \\ reverse CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ CASE_TAC
      \\ (with_thm evaluate_exp_with_clock dxrule
          \\ disch_then assume_tac)
      \\ gvs []
      \\ reverse CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ rpt strip_tac
      \\ gvs [update_array_def, AllCaseEqs]))

/- HOL4: ∀s env lhss rhss. assign_values s env lhss rhss = (s',r) ∧ IS_SOME_SOME (ALOOKUP s.locals v) ⇒ IS_SOME_SOME (ALOOKUP s'.locals v) -/
theorem assign_values_assigned_inv (s' : state) (r : stmt_result) (v : mlstring) (s : state) (env : sem_env) (lhss : List lhs_exp) (rhss : List value) :
    assign_values s env lhss rhss = (s', r) ∧ IS_SOME_SOME (ALOOKUP (state.locals s) v) →
      IS_SOME_SOME (ALOOKUP (state.locals s') v) := by
  hol4 ⟨s env lhss rhss⟩ (recInduct assign_values_ind
  \\ simp_ [assign_values_def]
  \\ rpt strip_tac
  \\ gvs [AllCaseEqs]
  \\ drule assign_value_assigned_inv
  \\ simp_ [])

/- HOL4: ∀s env stmt s' r. evaluate_stmt s env stmt = (s',r) ∧ IS_SOME_SOME (ALOOKUP s.locals v) ⇒ IS_SOME_SOME (ALOOKUP s'.locals v) -/
theorem evaluate_stmt_assigned_inv (v : mlstring) (s : state) (env : sem_env) (stmt : statement) (s' : state) (r : stmt_result) :
    evaluate_stmt s env stmt = (s', r) ∧ IS_SOME_SOME (ALOOKUP (state.locals s) v) →
      IS_SOME_SOME (ALOOKUP (state.locals s') v) := by
  hol4 ⟨s env stmt s' r⟩ (recInduct evaluate_stmt_ind
  \\ rpt strip_tac
  >~ [(Skip)]
  >- (gvs [evaluate_stmt_def])
  >~ [(Assert)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      \\ (with_thm evaluate_exp_with_clock dxrule
          \\ disch_then assume_tac)
      \\ gvs []
      \\ reverse CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ CASE_TAC
      \\ strip_tac
      \\ gvs [])
  >~ [(Then)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      \\ gvs []
      \\ reverse CASE_TAC
      \\ strip_tac
      \\ gvs [])
  >~ [(statement.If tst thn els)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ namedCases_on (evaluate_exp st₀ env tst) ["s₁ r₁"]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ reverse (Cases_on r₁)
      >- (gvs [])
      \\ gvs []
      \\ CASE_TAC
      \\ strip_tac
      \\ gvs []
      \\ first_x_assum drule
      \\ disch_then drule
      \\ simp_ [])
  >~ [(statement.Dec lcl scope)]
  >- (namedCases_on (lcl) ["n ty"]
      \\ gvs [evaluate_stmt_def]
      \\ namedCases_on (evaluate_stmt (declare_local st₀ n) env scope) ["s₁ r₁"]
      \\ gvs []
      \\ hol_have (s₁.locals ≠ []) by_ ((CCONTR_TAC
                                         \\ pop_assum assume_tac)
                                        \\ imp_res_tac evaluate_stmt_locals
                                        \\ gvs [declare_local_def])
      \\ imp_res_tac pop_local_some
      \\ gvs []
      \\ Cases_on (n = v)
      \\ gvs []
      >- (drule evaluate_stmt_declare_local_alookup
          \\ strip_tac
          \\ gvs [])
      \\ gvs [declare_local_def]
      \\ drule evaluate_stmt_locals
      \\ strip_tac
      \\ gvs []
      \\ namedCases_on (s₁.locals) ["", "local' locals"]
      \\ gvs []
      \\ gvs [pop_locals_def, safe_drop_def]
      \\ namedCases_on (local') ["n' ov"]
      \\ gvs [])
  >~ [(Assign)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      \\ (with_thm evaluate_rhs_exps_same_locals dxrule
          \\ disch_then assume_tac)
      \\ reverse CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ strip_tac
      \\ drule assign_values_assigned_inv
      \\ simp_ [])
  >~ [(While)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ CASE_TAC
      \\ rfs []
      \\ (with_thm evaluate_exp_with_clock dxrule
          \\ disch_then assume_tac)
      \\ reverse CASE_TAC
      >- (strip_tac
          \\ gvs [dec_clock_def])
      \\ CASE_TAC
      >- (strip_tac
          \\ gvs [dec_clock_def])
      \\ reverse CASE_TAC
      >- (strip_tac
          \\ gvs [dec_clock_def])
      \\ CASE_TAC
      \\ reverse CASE_TAC
      \\ rfs []
      \\ strip_tac
      \\ gvs [dec_clock_def])
  >~ [(Print)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      \\ (with_thm evaluate_exp_with_clock dxrule
          \\ disch_then assume_tac)
      \\ reverse CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ CASE_TAC
      \\ strip_tac
      \\ gvs [])
  >~ [(MetCall)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ reverse CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ CASE_TAC
      \\ (with_thm evaluate_exp_with_clock dxrule
          \\ disch_then assume_tac)
      \\ reverse CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ rfs []
      \\ CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ CASE_TAC
      >- (strip_tac
          \\ gvs [restore_caller_def])
      \\ CASE_TAC
      \\ gvs []
      \\ CASE_TAC
      >- (strip_tac
          \\ gvs [restore_caller_def])
      \\ reverse CASE_TAC
      >- (strip_tac
          \\ gvs [restore_caller_def])
      \\ CASE_TAC
      >- (strip_tac
          \\ gvs [restore_caller_def])
      \\ CASE_TAC
      \\ strip_tac
      \\ gvs [restore_caller_def]
      \\ drule assign_values_assigned_inv
      \\ simp_ [])
  >~ [(Return)]
  >- (gvs [evaluate_stmt_def]))

/- HOL4: eval_stmt st env stmt st1 res ∧ IS_SOME_SOME (ALOOKUP st.locals v) ⇒ IS_SOME_SOME (ALOOKUP st1.locals v) -/
theorem eval_stmt_assigned_inv (st : state) (env : sem_env) (stmt : statement) (st1 : state) (res : stmt_result) (v : mlstring) :
    eval_stmt st env stmt st1 res ∧ IS_SOME_SOME (ALOOKUP (state.locals st) v) →
      IS_SOME_SOME (ALOOKUP (state.locals st1) v) := by
  hol4 ⟨⟩ (simp_ [eval_stmt_def]
  \\ strip_tac
  \\ drule evaluate_stmt_assigned_inv
  \\ simp_ [])

/- HOL4: eval_true st env (CanEval (Var p_1)) ⇒ IS_SOME_SOME (ALOOKUP st.locals p_1) -/
theorem eval_true_CanEval_Var_IS_SOME_SOME (st : state) (env : sem_env) (p_1 : mlstring) :
    eval_true st env (CanEval (exp.Var p_1)) → IS_SOME_SOME (ALOOKUP (state.locals st) p_1) := by
  hol4 ⟨⟩ (simp_ [eval_true_CanEval_Var, is_initialized_def, IS_SOME_SOME_def])

/- HOL4: EVERY (λv. ∃i. v = SOME (IntV i)) (MAP SND xs) ⇒ locals_inv heap xs -/
theorem locals_inv_intv {α : Type} [Nonempty α] (xs : List (α × Option value)) (heap : List heap_value) :
    EVERY (fun v => ∃ i, v = some (value.IntV i)) (MAP Prod.snd xs) → locals_inv heap xs := by
  hol4 ⟨⟩ (gvs [locals_inv_def, EVERY_MEM, MEM_MAP, PULL_EXISTS, FORALL_PROD]
  \\ rw_ []
  \\ res_tac
  \\ gvs [value_inv_def])

/- HOL4: (∃v. eval_exp st env e v ∧ value_has_type t v) ⇒ eval_stmt st env (Print e t) st Rcont -/
theorem eval_stmt_Print (st : state) (env : sem_env) (e : exp) (t : type) :
    (∃ v, eval_exp st env e v ∧ value_has_type t v) → eval_stmt st env (statement.Print e t) st stmt_result.Rcont := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [eval_stmt_def, evaluate_stmt_def, eval_exp_def]
  \\ (rename1 (evaluate_exp (state.mk ck _ _ _ _ _ _) _ _ = (state.mk ck₁ _ _ _ _ _ _, _)))
  \\ qexistsl_tac [ck, ck₁]
  \\ simp_ [])

/- HOL4: locals_ok xs st.locals ∧ EVERY (eval_true st env) (MAP (CanEval ∘ Var ∘ FST) xs) ⇒ strict_locals_ok xs st.locals -/
theorem locals_ok_IMP_strict_locals_ok (xs : List (mlstring × type)) (st : state) (env : sem_env) :
    locals_ok xs (state.locals st) ∧ EVERY (eval_true st env) (MAP (CanEval ∘ exp.Var ∘ Prod.fst) xs) →
      strict_locals_ok xs (state.locals st) := by
  hol4 ⟨⟩ (simp_ [locals_ok_def, strict_locals_ok_def, EVERY_MEM, MEM_MAP, PULL_EXISTS]
  \\ rpt strip_tac
  >- (last_x_assum drule
      \\ strip_tac
      \\ last_x_assum drule
      \\ strip_tac
      \\ gvs [eval_true_CanEval_Var, is_initialized_def])
  \\ simp_ [])

/- HOL4: DISJOINT (set xs) (set ys) ⇒ ∀x. MEM x xs ⇒ ¬MEM x ys -/
theorem DISJOINT_set_IMP {α : Type} [Nonempty α] (xs : List α) (ys : List α) :
    DISJOINT (LIST_TO_SET xs) (LIST_TO_SET ys) → ∀ (x : α), MEM x xs → ¬MEM x ys := by
  hol4 ⟨⟩ (simp_ [DISJOINT_DEF, INTER_DEF]
  \\ rpt strip_tac
  \\ gvs [EXTENSION]
  \\ metis_tac [])

/- HOL4: locals_ok vs1 xs1 ∧ locals_ok vs2 xs2 ∧ DISJOINT (set (MAP FST vs1)) (set (MAP FST vs2)) ∧ DISJOINT (set (MAP FST xs1)) (set (MAP FST vs2)) ⇒
  locals_ok (vs1 ++ vs2) (xs1 ++ xs2) -/
theorem locals_ok_split (vs1 : List (mlstring × type)) (xs1 : List (mlstring × Option value)) (vs2 : List (mlstring × type)) (xs2 : List (mlstring × Option value)) :
    locals_ok vs1 xs1 ∧
        locals_ok vs2 xs2 ∧
          DISJOINT (LIST_TO_SET (MAP Prod.fst vs1)) (LIST_TO_SET (MAP Prod.fst vs2)) ∧
            DISJOINT (LIST_TO_SET (MAP Prod.fst xs1)) (LIST_TO_SET (MAP Prod.fst vs2)) →
      locals_ok (APPEND vs1 vs2) (APPEND xs1 xs2) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ (with_thm DISJOINT_set_IMP dxrule
      \\ disch_then assume_tac)
  \\ (with_thm DISJOINT_set_IMP dxrule
      \\ disch_then assume_tac)
  \\ hol_have (ALL_DISTINCT (APPEND (MAP Prod.fst vs1) (MAP Prod.fst vs2))) by_ (gvs [locals_ok_def, ALL_DISTINCT_APPEND])
  \\ simp_ [locals_ok_def]
  \\ rpt strip_tac
  >- (simp_ [ALOOKUP_APPEND]
      \\ gvs [locals_ok_def]
      \\ last_x_assum drule
      \\ strip_tac
      \\ simp_ [])
  \\ simp_ [ALOOKUP_APPEND]
  \\ gvs [locals_ok_def]
  \\ last_x_assum drule
  \\ strip_tac
  \\ CASE_TAC
  \\ simp_ []
  \\ (with_thm ALOOKUP_MEM dxrule
      \\ disch_then assume_tac)
  \\ imp_res_tac MEM_MAP_FST
  \\ res_tac)

/- HOL4: strict_locals_ok vs1 xs1 ∧ strict_locals_ok vs2 xs2 ∧ DISJOINT (set (MAP FST vs1)) (set (MAP FST vs2)) ∧ DISJOINT (set (MAP FST xs1)) (set (MAP FST vs2)) ⇒
  strict_locals_ok (vs1 ++ vs2) (xs1 ++ xs2) -/
theorem strict_locals_ok_split (vs1 : List (mlstring × type)) (xs1 : List (mlstring × Option value)) (vs2 : List (mlstring × type)) (xs2 : List (mlstring × Option value)) :
    strict_locals_ok vs1 xs1 ∧
        strict_locals_ok vs2 xs2 ∧
          DISJOINT (LIST_TO_SET (MAP Prod.fst vs1)) (LIST_TO_SET (MAP Prod.fst vs2)) ∧
            DISJOINT (LIST_TO_SET (MAP Prod.fst xs1)) (LIST_TO_SET (MAP Prod.fst vs2)) →
      strict_locals_ok (APPEND vs1 vs2) (APPEND xs1 xs2) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ (with_thm DISJOINT_set_IMP dxrule
      \\ disch_then assume_tac)
  \\ (with_thm DISJOINT_set_IMP dxrule
      \\ disch_then assume_tac)
  \\ hol_have (ALL_DISTINCT (APPEND (MAP Prod.fst vs1) (MAP Prod.fst vs2))) by_ (gvs [strict_locals_ok_def, ALL_DISTINCT_APPEND])
  \\ simp_ [strict_locals_ok_def]
  \\ rpt strip_tac
  >- (simp_ [ALOOKUP_APPEND]
      \\ gvs [strict_locals_ok_def]
      \\ last_x_assum drule
      \\ strip_tac
      \\ simp_ [])
  \\ simp_ [ALOOKUP_APPEND]
  \\ gvs [strict_locals_ok_def]
  \\ last_x_assum drule
  \\ strip_tac
  \\ CASE_TAC
  \\ simp_ []
  \\ (with_thm ALOOKUP_MEM dxrule
      \\ disch_then assume_tac)
  \\ imp_res_tac MEM_MAP_FST
  \\ res_tac)

/- HOL4: ∀ds_vars ds_vals.
    EVERY (λv. ∃i. v = IntV i) ds_vals ∧ LENGTH ds_vars = LENGTH ds_vals ∧ ALL_DISTINCT ds_vars ⇒
    locals_ok (MAP (λv. (v,IntT)) ds_vars) (ZIP (ds_vars,MAP SOME ds_vals)) -/
theorem locals_ok_IntT_MAP_ZIP (ds_vars : List mlstring) (ds_vals : List value) :
    EVERY (fun v => ∃ i, v = value.IntV i) ds_vals ∧ LENGTH ds_vars = LENGTH ds_vals ∧ ALL_DISTINCT ds_vars →
      locals_ok (MAP (fun v => (v, type.IntT)) ds_vars) (ZIP (ds_vars, MAP some ds_vals)) := by
  hol4 ⟨ds_vars ds_vals⟩ (Induct
  >- (simp_ [locals_ok_def])
  \\ qx_gen_tac ds_var
  \\ namedCases ["", "ds_val ds_vals"]
  \\ simp_ []
  \\ strip_tac
  \\ match_mp_tac locals_ok_cons_some
  \\ gvs [all_values_def, MEM_MAP])

/- HOL4: helper -/
theorem mem_filter_hol {α : Type} (P : α → Prop) (l : List α) (x : α) : MEM x (FILTER P l) = (P x ∧ MEM x l) := by
  induction l with
  | nil => simp [FILTER, MEM]
  | cons h t ih => by_cases ph : P h <;> simp_all [FILTER, MEM] <;> grind

/- HOL4: locals_ok locals st.locals ⇒ locals_ok (FILTER p locals) st.locals -/
theorem locals_ok_filter (locals : List (mlstring × type)) (st : state) (p : mlstring × type → Prop) :
    locals_ok locals (state.locals st) → locals_ok (FILTER p locals) (state.locals st) := by
  hol4 ⟨⟩ (simp_ [locals_ok_def, mem_filter_hol, PULL_EXISTS]
  \\ rpt strip_tac
  >- (gvs [mem_filter_hol]
      \\ res_tac
      \\ simp_ [])
  \\ last_x_assum kall_tac
  \\ Induct_on locals
  \\ fs []
  \\ rw_ []
  \\ fs [MEM_MAP, mem_filter_hol])

/- HOL4: ∀xs n v. ALL_DISTINCT (MAP FST xs) ⇒ (ALOOKUP xs n = SOME v ⇔ MEM (n,v) xs) -/
theorem alookup_eq_mem {α β : Type} [Nonempty α] [Nonempty β] (xs : List (α × β)) (n : α) (v : β) :
    ALL_DISTINCT (MAP Prod.fst xs) → (ALOOKUP xs n = some v) = MEM (n, v) xs := by
  hol4 ⟨xs n v⟩ (Induct
  \\ fs [ALOOKUP_def, FORALL_PROD]
  \\ rw_ []
  \\ eq_tac
  \\ rw_ []
  \\ rw_ []
  \\ fs [MEM_MAP, EXISTS_PROD]
  \\ rfs [])

/- HOL4: eval_stmt st1 env body st2 ret ∧ strict_locals_ok ls st1.locals ∧ locals_ok ls st2.locals ⇒
  strict_locals_ok ls st2.locals -/
theorem eval_stmt_strict_locals_ok (st1 : state) (env : sem_env) (body : statement) (st2 : state) (ret : stmt_result) (ls : List (mlstring × type)) :
    eval_stmt st1 env body st2 ret ∧ strict_locals_ok ls (state.locals st1) ∧ locals_ok ls (state.locals st2) →
      strict_locals_ok ls (state.locals st2) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ (drule eval_stmt_assigned_inv
      \\ disch_then assume_tac)
  \\ gvs [locals_ok_def, strict_locals_ok_def]
  \\ rpt strip_tac
  \\ first_x_assum (also drule (plain disch_then assume_tac))
  \\ first_x_assum (also drule (plain disch_then assume_tac))
  \\ gvs [IS_SOME_SOME_def, PULL_EXISTS]
  \\ first_x_assum (also drule (plain disch_then assume_tac))
  \\ gvs [])

/- HOL4: strict_locals_ok (MAP (λv. (v,IntT)) ds_vars) (ZIP (ds_vars,MAP SOME ds_vals)) ∧ EVERY (λv. ∃i. v = IntV i) ds_vals ∧ LENGTH ds_vals = LENGTH ds_vars ⇒
  LIST_REL (λ(n,ty) (m,x). m = n ∧ ∃v. v ∈ all_values ty ∧ x = SOME v) (MAP (λv. (v,IntT)) ds_vars) (ZIP (ds_vars,MAP SOME ds_vals)) -/
theorem strict_locals_ok_IMP_LIST_REL_2 (ds_vars : List mlstring) (ds_vals : List value) :
    strict_locals_ok (MAP (fun v => (v, type.IntT)) ds_vars) (ZIP (ds_vars, MAP some ds_vals)) ∧
        EVERY (fun v => ∃ i, v = value.IntV i) ds_vals ∧ LENGTH ds_vals = LENGTH ds_vars →
      LIST_REL (fun (n, ty) => fun (m, x) => m = n ∧ ∃ v, IN v (all_values ty) ∧ x = some v)
        (MAP (fun v => (v, type.IntT)) ds_vars) (ZIP (ds_vars, MAP some ds_vals)) := by
  hol4 ⟨⟩ (rw_ [strict_locals_ok_def]
  \\ fs [MAP_MAP_o, o_DEF, MEM_MAP, PULL_EXISTS]
  \\ fs [LIST_REL_EL_EQN, EL_MAP, EL_ZIP, EVERY_EL]
  \\ conj_tac
  >- (simp_ [LENGTH_ZIP])
  \\ rpt strip_tac
  \\ first_x_assum drule
  \\ strip_tac
  \\ fs [all_values_def])

/- HOL4: ∀xs. LIST_REL R xs xs ⇔ EVERY (λx. R x x) xs -/
theorem LIST_REL_same {α : Type} [Nonempty α] (R : α → α → Prop) (xs : List α) :
    LIST_REL R xs xs = EVERY (fun x => R x x) xs := by
  hol4 ⟨xs⟩ (Induct
  \\ fs [])

/- HOL4: ∀h m. heap_inv h ⇒ valid_mod h m h -/
theorem valid_mod_refl (h : List heap_value) (m : List Nat) : heap_inv h → valid_mod h m h := by
  hol4 ⟨h m⟩ (simp_ [valid_mod_def])

/- HOL4: heap_inv h1 ∧ valid_mod h1 m h2 ∧ valid_mod h2 m h3 ⇒ valid_mod h1 m h3 -/
theorem valid_mod_trans (h1 : List heap_value) (m : List Nat) (h2 : List heap_value) (h3 : List heap_value) :
    heap_inv h1 ∧ valid_mod h1 m h2 ∧ valid_mod h2 m h3 → valid_mod h1 m h3 := by
  hol4 ⟨⟩ (fs [valid_mod_def]
  \\ metis_tac [])

/- HOL4: ∀mods vs st st2 mod_locs locs ck.
    evaluate_exps (st with clock := ck) env (MAP Var mods) = (st2,Rval vs) ∧ OPT_MMAP get_loc vs = SOME locs ∧ LIST_REL (mod_loc st.locals) mods mod_locs ⇒
    locs = MAP get_loc mod_locs -/
theorem mod_locs_lemma (env : sem_env) (mods : List mlstring) (vs : List value) (st : state) (st2 : state) (mod_locs : List (Nat × Nat × type)) (locs : List Nat) (ck : Nat) :
    evaluate_exps { st with clock := ck } env (MAP exp.Var mods) = (st2, exp_result.Rval vs) ∧
        OPT_MMAP dafny_semanticPrimitives.get_loc vs = some locs ∧ LIST_REL (mod_loc (state.locals st)) mods mod_locs →
      locs = MAP get_loc mod_locs := by
  hol4 ⟨mods vs st st2 mod_locs locs ck⟩ (Induct
  \\ fs [evaluate_exp_def]
  \\ gvs [read_local_def, AllCaseEqs]
  \\ rw_ []
  \\ gvs [OPT_MMAP_def, oneline dafny_semanticPrimitives.get_loc_def, AllCaseEqs]
  \\ namedCases_on (mod_locs) ["", "yy ys"]
  \\ gvs []
  \\ PairCases_on yy
  \\ gvs [mod_loc_def]
  \\ res_tac
  \\ gvs [get_loc_def])

/- HOL4: eval_true st env (ForallHeap (MAP Var mods) b) ∧ LIST_REL (mod_loc st.locals) mods mod_locs ⇒
  ∀h. valid_mod st.heap (MAP get_loc mod_locs) h ⇒ eval_true (st with heap := h) env b -/
theorem eval_true_ForallHeap (st : state) (env : sem_env) (mods : List mlstring) (b : exp) (mod_locs : List (Nat × Nat × type)) :
    eval_true st env (exp.ForallHeap (MAP exp.Var mods) b) ∧ LIST_REL (mod_loc (state.locals st)) mods mod_locs →
      ∀ (h : List heap_value), valid_mod (state.heap st) (MAP get_loc mod_locs) h → eval_true { st with heap := h } env b := by
  hol4 ⟨⟩ (fs [eval_true_def, eval_exp_def, evaluate_exp_def, get_locs_def]
  \\ rw_ []
  \\ fs [eval_forall_def, AllCaseEqs, IN_DEF]
  \\ gvs []
  \\ drule_all mod_locs_lemma
  \\ strip_tac
  \\ gvs []
  \\ first_x_assum drule
  \\ rw_ []
  \\ Cases_on (evaluate_exp { st with clock := ck2, heap := h } env b)
  \\ gvs []
  \\ qexists_tac (ck2)
  \\ fs []
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs [state_component_equality])

/- HOL4: ∀xs ys z f. MEM z (MAP2 f xs ys) ⇒ ∃x y. MEM x xs ∧ MEM y ys ∧ z = f x y -/
theorem MEM_MAP2 {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (xs : List α) (ys : List β) (z : γ) (f : α → β → γ) :
    MEM z (MAP2 f xs ys) → ∃ x y, MEM x xs ∧ MEM y ys ∧ z = f x y := by
  hol4 ⟨xs ys z f⟩ (Induct
  \\ Cases_on ys
  \\ fs [MAP2_def]
  \\ rw_ []
  \\ metis_tac [])

/- HOL4: eval_true st env (SetPrev e) ⇒ eval_true (st with <|locals_prev := st.locals; heap_prev := st.heap|>) env e -/
theorem eval_true_SetPrev (st : state) (env : sem_env) (e : exp) :
    eval_true st env (exp.SetPrev e) →
      eval_true { st with locals_prev := state.locals st, heap_prev := state.heap st } env e := by
  hol4 ⟨⟩ (fs [eval_true_def, eval_exp_def, evaluate_exp_def, set_prev_def, unset_prev_def]
  \\ rw_ []
  \\ gvs [AllCaseEqs, AllCaseEqs]
  \\ qexists_tac (ck1)
  \\ simp_ []
  \\ gvs [state_component_equality]
  \\ imp_res_tac evaluate_exp_with_clock
  \\ fs [])

/- HOL4: eval_exp st env (Prev e) v ⇔ eval_exp (st with <|locals := st.locals_prev; heap := st.heap_prev|>) env e v -/
theorem eval_exp_Prev (st : state) (env : sem_env) (e : exp) (v : value) :
    eval_exp st env (exp.Prev e) v =
      eval_exp { st with locals := state.locals_prev st, heap := state.heap_prev st } env e v := by
  hol4 ⟨⟩ (fs [eval_true_def, eval_exp_def, evaluate_exp_def, use_prev_def, unuse_prev_def]
  \\ rw_ []
  \\ gvs [AllCaseEqs, AllCaseEqs]
  \\ eq_tac
  \\ rw_ []
  \\ qexists_tac (ck1)
  \\ simp_ []
  \\ gvs [state_component_equality]
  \\ imp_res_tac evaluate_exp_with_clock
  \\ fs [])

/- HOL4: eval_exp st env (PrevHeap e) v ⇔ eval_exp (st with heap := st.heap_prev) env e v -/
theorem eval_exp_PrevHeap (st : state) (env : sem_env) (e : exp) (v : value) :
    eval_exp st env (exp.PrevHeap e) v = eval_exp { st with heap := state.heap_prev st } env e v := by
  hol4 ⟨⟩ (fs [eval_true_def, eval_exp_def, evaluate_exp_def, use_prev_heap_def, unuse_prev_heap_def]
  \\ rw_ []
  \\ gvs [AllCaseEqs, AllCaseEqs]
  \\ eq_tac
  \\ rw_ []
  \\ qexists_tac (ck1)
  \\ simp_ []
  \\ gvs [state_component_equality]
  \\ imp_res_tac evaluate_exp_with_clock
  \\ fs [])

/- HOL4: eval_stmt st env stmt₁ st₁ Rcont ∧ eval_stmt st₁ env stmt₂ st₂ res ⇒ eval_stmt st env (Then stmt₁ stmt₂) st₂ res -/
theorem eval_stmt_Then_both (st : state) (env : sem_env) (stmt₁ : statement) (st₁ : state) (stmt₂ : statement) (st₂ : state) (res : stmt_result) :
    eval_stmt st env stmt₁ st₁ stmt_result.Rcont ∧ eval_stmt st₁ env stmt₂ st₂ res →
      eval_stmt st env (statement.Then stmt₁ stmt₂) st₂ res := by
  hol4 ⟨⟩ (rw_ [eval_stmt_def, evaluate_stmt_def, AllCaseEqs]
  \\ fs [DNF_ss]
  \\ disj1_tac
  \\ with_thm evaluate_stmt_add_to_clock dxrule
  \\ disch_then (qspecl_then [ck2] mp_tac)
  \\ with_thm evaluate_stmt_add_to_clock dxrule
  \\ disch_then (qspecl_then [x] mp_tac)
  \\ simp_ []
  \\ rpt strip_tac
  \\ pop_assum irule_at
  \\ qexists_tac (ck1 + x)
  \\ gvs [ADD_COMM])

/- HOL4: ¬MEM n mods ∧ MAP FST ys = n::MAP FST xs ⇒ (LIST_REL (mod_loc (DROP 1 ys)) mods mod_locs ⇔ LIST_REL (mod_loc ys) mods mod_locs) -/
theorem mod_loc_drop_1 {β α : Type} [Nonempty β] [Nonempty α] (n : α) (mods : List α) (ys : List (α × Option value)) (xs : List (α × β)) (mod_locs : List (Nat × Nat × type)) :
    ¬MEM n mods ∧ MAP Prod.fst ys = n :: MAP Prod.fst xs →
      LIST_REL (mod_loc (DROP 1 ys)) mods mod_locs = LIST_REL (mod_loc ys) mods mod_locs := by
  hol4 ⟨⟩ (rw_ [FUN_EQ_THM, oneline mod_loc_def, LIST_REL_EL_EQN]
  \\ Cases_on (LENGTH mods = LENGTH mod_locs)
  \\ simp_ []
  \\ qsuff_tac (∀ n, n < LENGTH mods → ALOOKUP (DROP 1 ys) (EL n mods) = ALOOKUP ys (EL n mods))
  >- metis_tac []
  \\ Cases_on ys
  \\ gvs []
  \\ PairCases_on h'
  \\ gvs []
  \\ rw_ []
  \\ metis_tac [MEM_EL])

/- HOL4: helper, `stmt_wp_sound[Skip]` -/
/-- what `stmt_wp_sound` says about one statement: from a state that meets `reqs` it runs to a state that meets `post`, or `ens` after a return -/
def wp_ok (m : met → Prop) (reqs : List exp) (stmt : statement) (post : List exp) (ens : List exp) (decs : Nat × List exp) (mods : List mlstring) (locals : List (mlstring × type)) : Prop :=
  ∀ (st : state) (env : sem_env) (mod_locs : List (Nat × Nat × type)),
    (∀ (st' : state) (name' : mlstring) (mspec' : met_spec) (body' : statement) (mods' : List mlstring)
          (mod_locs' : List (Nat × Nat × type)),
          LEX LT.lt (SHORTLEX opt_lt) (eval_measure st' env (met_spec.rank mspec', met_spec.decreases mspec'))
                (eval_measure st env (wrap_old decs)) ∧
              IN (met.Method name' mspec' body') m ∧
                state.locals_old st' = state.locals st' ∧
                  state.heap_old st' = state.heap st' ∧
                    state_inv st' ∧
                      dest_Vars (met_spec.mods mspec') = Sum.inr mods' ∧
                        LIST_REL (mod_loc (state.locals st')) mods' mod_locs' ∧
                          conditions_hold st' env (met_spec.reqs mspec') ∧
                            compatible_env env m ∧
                              strict_locals_ok (met_spec.ins mspec') (state.locals st') ∧
                                locals_ok (met_spec.outs mspec') (state.locals st') ∧
                                  ALL_DISTINCT
                                    (APPEND (MAP Prod.fst (met_spec.ins mspec'))
                                      (MAP Prod.fst (met_spec.outs mspec'))) →
            ∃ st'' out_vs,
              eval_stmt st' env body' st'' (stmt_result.Rstop stop.Sret) ∧
                state_inv st'' ∧
                  LIST_REL (mod_loc (state.locals st'')) mods' mod_locs' ∧
                    conditions_hold st'' env
                        (MAP (wrap_Old (LIST_TO_SET (MAP Prod.fst (met_spec.ins mspec')))) (met_spec.ens mspec')) ∧
                      state.locals_old st'' = state.locals_old st' ∧
                        state.heap_old st'' = state.heap_old st' ∧
                          valid_mod (state.heap st') (MAP get_loc mod_locs') (state.heap st'') ∧
                            locals_ok (APPEND (met_spec.ins mspec') (met_spec.outs mspec')) (state.locals st'') ∧
                              LIST_REL (eval_exp st'' env) (MAP (exp.Var ∘ Prod.fst) (met_spec.outs mspec')) out_vs) ∧
        state_inv st ∧
          LIST_REL (mod_loc (state.locals st)) mods mod_locs ∧
            conditions_hold st env reqs ∧ compatible_env env m ∧ locals_ok locals (state.locals st) →
      ∃ st' ret,
        eval_stmt st env stmt st' ret ∧
          state.locals_old st' = state.locals_old st ∧
            state.heap_old st' = state.heap_old st ∧
              valid_mod (state.heap st) (MAP get_loc mod_locs) (state.heap st') ∧
                locals_ok locals (state.locals st') ∧
                  state_inv st' ∧
                    LIST_REL (mod_loc (state.locals st')) mods mod_locs ∧
                      match ret with
                      | .Rcont => conditions_hold st' env post
                      | .Rstop v1 =>
                        match v1 with
                        | .Sret => conditions_hold st' env ens
                        | .Serr _ => False

theorem stmt_wp_sound_Skip (decs : Nat × List exp) (ls : List (mlstring × type)) (m : met → Prop) (ens post : List exp) (mods :
    List mlstring) :
    wp_ok m post statement.Skip post ens decs mods ls := by
  hol4 ⟨⟩ (unfold wp_ok
  \\ rpt strip_tac
  \\ qexists_tac (st)
  \\ qexists_tac (stmt_result.Rcont)
  \\ gvs [eval_stmt_Skip, state_inv_def]
  \\ irule valid_mod_refl
  \\ simp_ [])

/- HOL4: helper, `stmt_wp_sound[Return]` -/
theorem stmt_wp_sound_Return (decs : Nat × List exp) (ls : List (mlstring × type)) (m : met → Prop) (ens post : List exp) (mods :
    List mlstring) :
    wp_ok m ens statement.Return post ens decs mods ls := by
  hol4 ⟨⟩ (unfold wp_ok
  \\ rpt strip_tac
  \\ qexists_tac (st)
  \\ qexists_tac (stmt_result.Rstop stop.Sret)
  \\ gvs [eval_stmt_Return, state_inv_def]
  \\ irule valid_mod_refl
  \\ simp_ [])

/- HOL4: helper, `stmt_wp_sound[Assert]` -/
theorem stmt_wp_sound_Assert (decs : Nat × List exp) (ls : List (mlstring × type)) (m : met → Prop) (ens post : List exp) (e : exp) (mods :
    List mlstring) :
    wp_ok m (e :: post) (statement.Assert e) post ens decs mods ls := by
  hol4 ⟨⟩ (unfold wp_ok
  \\ rpt strip_tac
  \\ qexists_tac (st)
  \\ qexists_tac (stmt_result.Rcont)
  \\ gvs [conditions_hold_cons, eval_stmt_Assert, state_inv_def]
  \\ irule valid_mod_refl
  \\ simp_ [])

/- HOL4: helper, `stmt_wp_sound[Print]` -/
theorem stmt_wp_sound_Print (decs : Nat × List exp) (ls : List (mlstring × type)) (m : met → Prop) (ens post : List exp) (e : exp) (t : type) (mods : List mlstring) :
    get_type ls e = Sum.inr t →
    wp_ok m (CanEval e :: post) (statement.Print e t) post ens decs mods ls := by
  hol4 ⟨⟩ (unfold wp_ok
  \\ rpt strip_tac
  \\ fs [conditions_hold_cons]
  \\ drule eval_true_CanEval
  \\ strip_tac
  \\ drule_all eval_exp_get_type
  \\ strip_tac
  \\ qexists_tac (st)
  \\ qexists_tac (stmt_result.Rcont)
  \\ conj_tac
  >- (irule eval_stmt_Print
      \\ qexists_tac (v)
      \\ conj_tac
      \\ rewrite_tac [value_has_type_eq_all_values])
  \\ gvs [state_inv_def]
  \\ irule valid_mod_refl
  \\ simp_ [])

/- HOL4: helper, `stmt_wp_sound[Then]` -/
theorem stmt_wp_sound_Then (decs : Nat × List exp) (ls : List (mlstring × type)) (m : met → Prop) (s1 s2 : statement) (pre1 pre2 post ens :
    List exp) (mods : List mlstring) :
    stmt_wp m pre1 s1 pre2 ens decs mods ls →
    wp_ok m pre1 s1 pre2 ens decs mods ls →
    stmt_wp m pre2 s2 post ens decs mods ls →
    wp_ok m pre2 s2 post ens decs mods ls →
    wp_ok m pre1 (statement.Then s1 s2) post ens decs mods ls := by
  hol4 ⟨⟩ (unfold wp_ok
  \\ rpt strip_tac
  \\ last_x_assum (qspecl_then [st, env, mod_locs] mp_tac)
  \\ impl_tac
  >- (gvs [])
  \\ strip_tac
  \\ (rename1 (eval_stmt st env stmt₁ st₁ ret₁))
  \\ reverse (namedCases_on (ret₁) ["", "stp"])
  \\ gvs []
  >- (Cases_on stp
      \\ gvs []
      \\ qexists_tac (st₁)
      \\ qexists_tac (stmt_result.Rstop stop.Sret)
      \\ imp_res_tac eval_stmt_Then_ret
      \\ gvs [])
  \\ first_x_assum (qspecl_then [st₁, env, mod_locs] mp_tac)
  \\ imp_res_tac Rcont_eval_measure
  \\ gvs []
  \\ impl_tac
  >- (gvs [])
  \\ strip_tac
  \\ (rename1 (eval_stmt st₁ env stmt₂ st₂ ret₂))
  \\ qexists_tac (st₂)
  \\ qexists_tac (ret₂)
  \\ hol_have (eval_stmt st env (statement.Then stmt₁ stmt₂) st₂ ret₂) by_
       (irule eval_stmt_Then_both
        \\ metis_tac [])
  \\ gvs []
  \\ irule valid_mod_trans
  \\ fs [state_inv_def]
  \\ metis_tac [])

/- HOL4: helper, `stmt_wp_sound[If]` -/
theorem stmt_wp_sound_If (decs : Nat × List exp) (ls : List (mlstring × type)) (m : met → Prop) (s1 s2 : statement) (pre1 pre2 post ens :
    List exp) (g : exp) (mods : List mlstring) :
    stmt_wp m pre1 s1 post ens decs mods ls →
    wp_ok m pre1 s1 post ens decs mods ls →
    stmt_wp m pre2 s2 post ens decs mods ls →
    wp_ok m pre2 s2 post ens decs mods ls →
    wp_ok m [IsBool g, exp.BinOp bin_op.Imp g (conj pre1), exp.BinOp bin_op.Imp (exp.UnOp un_op.Not g) (conj
      pre2)] (statement.If g s1 s2) post ens decs mods ls := by
  hol4 ⟨⟩ (unfold wp_ok
  \\ rpt strip_tac
  \\ drule conditions_hold_imp_case_split
  \\ strip_tac
  >- (last_x_assum (qspecl_then [st, env, mod_locs] mp_tac)
      \\ impl_tac
      >- (gvs [])
      \\ strip_tac
      \\ qexists_tac (st')
      \\ qexists_tac (ret)
      \\ gvs [conditions_hold_def]
      \\ irule eval_stmt_If_thn
      \\ simp_ [])
  \\ qpat_x_assum (∀ _ _ _, _ → ∃ st' ret, eval_stmt _ _ els st' ret ∧ _) (qspecl_then [st, env, mod_locs] mp_tac)
  \\ impl_tac
  >- (gvs [])
  \\ strip_tac
  \\ qexists_tac (st')
  \\ qexists_tac (ret)
  \\ gvs [conditions_hold_def]
  \\ irule eval_stmt_If_els
  \\ simp_ [])

/- HOL4: helper, `stmt_wp_sound[Dec]` -/
theorem stmt_wp_sound_Dec (m : met → Prop) (wp : List exp) (stmt : statement) (post ens : List exp) (decs : Nat × List exp) (n : mlstring)
    (ty : type) (ls : List (mlstring × type)) (mods : List mlstring) :
    stmt_wp m wp stmt post ens decs mods ((n, ty) :: ls) →
    wp_ok m wp stmt post ens decs mods ((n, ty) :: ls) →
    EVERY (fun e => ¬IN n (freevars e)) wp →
    EVERY (fun e => ¬IN n (freevars e)) post →
    EVERY (fun e => ¬IN n (freevars e)) ens →
    ¬MEM n (MAP Prod.fst ls) →
    ¬MEM n mods →
    wp_ok m wp (statement.Dec (n, ty) stmt) post ens decs mods ls := by
  hol4 ⟨⟩ (unfold wp_ok
  \\ rpt strip_tac
  \\ first_x_assum (qspecl_then [({ st with locals := (n, none) :: state.locals st } : state), env, mod_locs] mp_tac)
  \\ impl_tac
  >- (simp_ []
      \\ conj_tac
      >- (simp_ [eval_measure_with_locals_wrap_old]
          \\ rpt strip_tac
          \\ first_x_assum (qspecl_then [st', name', mspec', body', mods', mod_locs'] mp_tac)
          \\ impl_tac
          >- (gvs [IN_DEF])
          \\ strip_tac
          \\ qexists_tac (st'')
          \\ gvs []
          \\ metis_tac [])
      \\ conj_tac
      >- (irule state_inv_with_locals_cons_none
          \\ fs [state_inv_def])
      \\ conj_tac
      >- ((rename1 (stmt_wp _ _ body _ _ _ mds _))
          \\ fs [LIST_REL_EL_EQN]
          \\ rw_ []
          \\ rfs []
          \\ first_x_assum drule
          \\ fs [oneline mod_loc_def]
          \\ rw_ []
          \\ fs []
          \\ hol_have (EL n' mds ≠ n) by_ (strip_tac
                                           \\ fs [MEM_EL]
                                           \\ first_x_assum (qspecl_then [n'] mp_tac)
                                           \\ gvs [])
          \\ namedCases_on (EL n' mod_locs) ["len p"]
          \\ namedCases_on p ["loc t"]
          \\ gvs [ALOOKUP_def])
      \\ conj_tac
      >- (irule conditions_hold_cons_not_free
          \\ gvs [IN_DEF])
      \\ irule locals_ok_cons_none
      \\ fs [locals_ok_def])
  \\ rpt strip_tac
  \\ (rename1 (eval_stmt _ env body st' ret))
  \\ drule eval_stmt_locals
  \\ simp_ []
  \\ strip_tac
  \\ hol_have (pop_locals 1 st' = some { st' with locals := DROP 1 st'.locals }) by_ (hol_have (1 ≤ LENGTH st'.locals) by_ (namedCases_on (st'.locals) ["", "h t"] \\ gvs [])
  \\ simp_ [pop_locals_def, safe_drop_def])
  \\ qexists_tac ({ st' with locals := DROP 1 st'.locals } : state)
  \\ qexists_tac (ret)
  \\ conj_tac
  >- (irule eval_stmt_Dec
      \\ qexists_tac (st')
      \\ simp_ [])
  \\ drule_all locals_ok_cons_drop
  \\ strip_tac
  \\ drule state_inv_with_locals_drop
  \\ disch_then (qspecl_then [1] mp_tac)
  \\ strip_tac
  \\ (rename1 (stmt_wp _ _ body _ _ _ mds _))
  \\ mp_tac_spec mod_loc_drop_1 [n, mds, st'.locals, st.locals, mod_locs] mp_tac
  \\ impl_tac
  >- (gvs [])
  \\ strip_tac
  \\ gvs []
  \\ rpt CASE_TAC
  \\ gvs []
  \\ rpt strip_tac
  \\ drule_all conditions_hold_cons_drop
  \\ gvs [List.drop_one])

/- HOL4: ∀xs ys R1 R2. (∀x y. MEM x xs ∧ R2 x y ⇒ R1 x y) ⇒ LIST_REL R2 xs ys ⇒ LIST_REL R1 xs ys -/
theorem LIST_REL_mono_alt {β α : Type} [Nonempty β] [Nonempty α] (xs : List α) (ys : List β) (R1 : α → β → Prop) (R2 : α → β → Prop) :
    (∀ (x : α) (y : β), MEM x xs ∧ R2 x y → R1 x y) → LIST_REL R2 xs ys → LIST_REL R1 xs ys := by
  hol4 ⟨xs ys R1 R2⟩ (Induct
  \\ Cases_on ys
  \\ fs []
  \\ rw_ []
  \\ fs [DNF_ss]
  \\ res_tac)

/- HOL4: helper, `stmt_wp_sound[Assign]` -/
theorem stmt_wp_sound_Assign (decs : Nat × List exp) (lhs_tys : List type) (ls : List (mlstring × type)) (m : met → Prop) (ret_names : List
    mlstring) (exps : List exp) (l : List (lhs_exp × rhs_exp)) (post ens : List exp) (rhs_tys : List type) (mods :
    List mlstring) :
    MAP Prod.fst l = MAP lhs_exp.VarLhs ret_names ∧ MAP Prod.snd l = MAP rhs_exp.ExpRhs exps ∧ ALL_DISTINCT
      ret_names ∧ EVERY (fun v => ¬MEM v mods) ret_names ∧ LENGTH exps = LENGTH ret_names ∧ SUBSET (LIST_TO_SET
      ret_names) (LIST_TO_SET (MAP Prod.fst ls)) ∧ get_types ls exps = Sum.inr rhs_tys ∧ get_types ls (MAP exp.Var
      ret_names) = Sum.inr lhs_tys ∧ lhs_tys = rhs_tys →
    wp_ok m [exp.Let (ZIP (ret_names, exps)) (conj post)] (statement.Assign l) post ens decs mods ls := by
  hol4 ⟨⟩ (unfold wp_ok
  \\ rpt strip_tac
  \\ irule_at eval_stmt_Assign
  \\ simp_ []
  \\ qpat_x_assum (∀ _ _ _ _ _ _, _) kall_tac
  \\ fs [conditions_hold_def]
  \\ drule eval_true_Let_IMP
  \\ simp_ []
  \\ strip_tac
  \\ qexists_tac (st)
  \\ qexists_tac (vs)
  \\ drule IMP_eval_rhs_exps_MAP_ExpRhs
  \\ strip_tac
  \\ simp_ []
  \\ drule locals_ok_is_some_alookup
  \\ strip_tac
  \\ drule_all subset_every
  \\ strip_tac
  \\ drule IMP_assi_values
  \\ disch_then (qspecl_then [vs, env] mp_tac)
  \\ imp_res_tac LIST_REL_LENGTH
  \\ impl_tac
  >- (simp_ []
      \\ rev_drule get_types_inr_every_can_get_type
      \\ strip_tac
      \\ drule_all list_rel_eval_exp_value_inv
      \\ simp_ []
      \\ fs [state_inv_def])
  \\ strip_tac
  \\ first_x_assum irule_at
  \\ simp_ [eval_true_def, GSYM eval_true_conj_every]
  >- (irule valid_mod_refl
      \\ fs [state_inv_def])
  >- (qpat_x_assum (ALOOKUP _ = ALOOKUP _) mp_tac
      \\ dep_rewrite [alookup_distinct_reverse_append]
      \\ gvs [MAP_ZIP]
      \\ strip_tac
      \\ imp_res_tac ALOOKUP_locals_ok_eq
      \\ simp_ []
      \\ irule locals_ok_append_right
      \\ simp_ []
      >- (fs [locals_ok_def])
      >- (fs [locals_ok_def])
      \\ (qx_gen_tac n
          \\ qx_gen_tac ty)
      \\ strip_tac
      \\ gvs [MAP_ZIP]
      \\ drule_all list_rel_eval_exp_get_types
      \\ strip_tac
      \\ drule_all get_types_var
      \\ strip_tac
      \\ mp_tac_spec lookup_ret_name [vs, rhs_tys, ret_names, n, ls] mp_tac
      \\ impl_tac
      >- (simp_ [])
      \\ strip_tac
      \\ qexists_tac (some val)
      \\ simp_ [ALOOKUP_ZIP_MAP_SOME]
      \\ gvs []
      \\ drule locals_unique_types
      \\ disch_then (qspecl_then [n, ty, lhs_ty] mp_tac)
      \\ simp_ []
      \\ strip_tac
      \\ gvs [])
  >- (fs [state_inv_def])
  >- (qpat_x_assum (LIST_REL (mod_loc st.locals) mods mod_locs) mp_tac
      \\ match_mp_tac LIST_REL_mono_alt
      \\ simp_ [oneline mod_loc_def]
      \\ rw_ []
      \\ simp_ [ALOOKUP_APPEND, AllCaseEqs, DNF_ss]
      \\ disj1_tac
      \\ fs [ALOOKUP_NONE, MAP_REVERSE]
      \\ gvs [MAP_ZIP]
      \\ fs [EVERY_MEM]
      \\ metis_tac [])
  \\ qsuff_tac (eval_exp { st with locals := APPEND (ZIP (ret_names, MAP some vs)) st.locals } env (conj post) (value.BoolV True))
  >- (match_mp_tac EQ_IMPLIES
      \\ match_mp_tac eval_exp_freevars
      \\ rpt strip_tac
      \\ gvs []
      \\ simp_ [ALOOKUP_APPEND]
      \\ dep_rewrite [alookup_distinct_reverse]
      \\ simp_ [MAP_ZIP])
  \\ mp_tac_spec eval_exp_Let_lr [st, env, exps, vs, ret_names, conj post, value.BoolV True] mp_tac
  \\ impl_tac
  >- (simp_ [])
  \\ impl_tac
  >- (fs [eval_true_def])
  \\ match_mp_tac EQ_IMPLIES
  \\ match_mp_tac eval_exp_freevars
  \\ simp_ [ALOOKUP_APPEND]
  \\ rw_ []
  \\ dep_rewrite [alookup_distinct_reverse]
  \\ simp_ [MAP_ZIP])

/- HOL4: ∀xs n. n < LENGTH xs ⇒ MEM xs❲n❳ xs -/
theorem IMP_MEM_EL {α : Type} [Nonempty α] (xs : List α) (n : Nat) :
    n < LENGTH xs → MEM (EL n xs) xs := by
  hol4 ⟨xs n⟩ (Induct
  \\ Cases_on n
  \\ gvs [])

/- HOL4: DISJOINT (set (get_vars_stmt (While guard invs ds mods body))) xs ⇒ DISJOINT (set (FLAT (MAP get_vars_exp ds))) xs -/
theorem disjoint_vars_while_ds (guard : exp) (invs : List exp) (ds : List exp) (mods : List exp) (body : statement) (xs : mlstring → Prop) :
    DISJOINT (LIST_TO_SET (get_vars_stmt (statement.While guard invs ds mods body))) xs →
      DISJOINT (LIST_TO_SET (FLAT (MAP get_vars_exp ds))) xs := by
  hol4 ⟨⟩ (simp_ [get_vars_stmt_def])

/- HOL4: (∀x y. MEM x l1 ∧ MEM y l2 ∧ P x y ⇒ Q x y) ∧ LIST_REL P l1 l2 ⇒ LIST_REL Q l1 l2 -/
theorem EVERY2_MEM_MONO_weak {β α : Type} [Nonempty β] [Nonempty α] (l1 : List α) (l2 : List β) (P : α → β → Prop) (Q : α → β → Prop) :
    (∀ (x : α) (y : β), MEM x l1 ∧ MEM y l2 ∧ P x y → Q x y) ∧ LIST_REL P l1 l2 →
      LIST_REL Q l1 l2 := by
  hol4 ⟨⟩ (strip_tac
  \\ irule EVERY2_MEM_MONO
  \\ drule LIST_REL_LENGTH
  \\ fs [MEM_ZIP, PULL_EXISTS]
  \\ metis_tac [MEM_EL])

/- HOL4: mod_loc l x y ∧ ¬MEM x (MAP FST s) ⇒ mod_loc (s ++ l) x y -/
theorem mod_loc_prepend_outside {α : Type} [Nonempty α] (l : List (α × Option value)) (x : α) (y : Nat × Nat × type) (s : List (α × Option value)) :
    mod_loc l x y ∧ ¬MEM x (MAP Prod.fst s) → mod_loc (APPEND s l) x y := by
  hol4 ⟨⟩ (rw_ [oneline mod_loc_def]
  \\ every_case_tac
  \\ simp_ [ALOOKUP_APPEND, AllCaseEqs, ALOOKUP_NONE])

/- HOL4: valid_mod h1 xs h2 ∧ set xs ⊆ set ys ⇒ valid_mod h1 ys h2 -/
theorem valid_mod_subset (h1 : List heap_value) (xs : List Nat) (h2 : List heap_value) (ys : List Nat) :
    valid_mod h1 xs h2 ∧ SUBSET (LIST_TO_SET xs) (LIST_TO_SET ys) → valid_mod h1 ys h2 := by
  hol4 ⟨⟩ (rw_ [valid_mod_def, SUBSET_DEF]
  \\ metis_tac [])

/- HOL4: eval_exp st env x v ∧ eval_exp st env y v ⇒ eval_true st env (dfy_eq x y) -/
theorem eval_true_dfy_eq (st : state) (env : sem_env) (x : exp) (v : value) (y : exp) :
    eval_exp st env x v ∧ eval_exp st env y v → eval_true st env (exp.BinOp bin_op.Eq x y) := by
  hol4 ⟨⟩ (gvs [eval_true_def, eval_exp_def, evaluate_exp_def, AllCaseEqs, PULL_EXISTS]
  \\ rw_ []
  \\ fs [do_sc_def, PULL_EXISTS, do_bop_def]
  \\ with_thm evaluate_exp_add_to_clock dxrule
  \\ disch_then (qspecl_then [x''''] mp_tac)
  \\ with_thm evaluate_exp_add_to_clock dxrule
  \\ disch_then (qspecl_then [x'] mp_tac)
  \\ fs []
  \\ metis_tac [])

/- HOL4: update_array st1 arr idx rhs = SOME st2 ∧ value_inv st1.heap val ⇒ value_inv st2.heap val -/
theorem update_array_value_inv_pres (st1 : state) (arr : value) (idx : value) (rhs : value) (st2 : state) (val : value) :
    update_array st1 arr idx rhs = some st2 ∧ value_inv (state.heap st1) val → value_inv (state.heap st2) val := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [update_array_def, value_inv_def, AllCaseEqs]
  \\ rpt strip_tac
  \\ gvs []
  \\ simp_ [LLOOKUP_LUPDATE]
  \\ CASE_TAC
  >- (gvs [LLOOKUP_THM])
  \\ reverse CASE_TAC
  >- (gvs [LLOOKUP_THM])
  \\ gvs [])

/- HOL4: mod_loc st.locals arr_v (len,loc,ty) ∧ eval_exp st env e (IntV (&i)) ∧ LLOOKUP st.heap loc = SOME (HArr vals ty) ∧
  LLOOKUP vals i = SOME v ⇒
  eval_exp st env (ArrSel (Var arr_v) e) v -/
theorem eval_exp_ArrSel (st : state) (arr_v : mlstring) (len : Nat) (loc : Nat) (ty : type) (env : sem_env) (e : exp) (i : Nat) (vals : List value) (v : value) :
    mod_loc (state.locals st) arr_v (len, loc, ty) ∧
        eval_exp st env e (value.IntV (int_of_num i)) ∧
          oEL loc (state.heap st) = some (heap_value.HArr vals ty) ∧ oEL i vals = some v →
      eval_exp st env (exp.ArrSel (exp.Var arr_v) e) v := by
  hol4 ⟨⟩ (rw_ [eval_exp_def]
  \\ fs [evaluate_exp_def, read_local_def, mod_loc_def, AllCaseEqs, PULL_EXISTS]
  \\ first_x_assum irule_at
  \\ fs [index_array_def, val_to_num_def, NUM_OF_INT])

/- HOL4: (∀st env e st1 r. no_ticks e ∧ evaluate_exp st env e = (st1,r) ⇒ st = st1 ∧ r ≠ Rerr Rtimeout) ∧
  ∀st env es st1 r. EVERY no_ticks es ∧ evaluate_exps st env es = (st1,r) ⇒ st = st1 ∧ r ≠ Rerr Rtimeout -/
theorem no_ticks_lemma :
    (∀ (st : state) (env : sem_env) (e : exp) (st1 : state) (r : exp_result value),
        no_ticks e ∧ evaluate_exp st env e = (st1, r) → st = st1 ∧ ¬r = exp_result.Rerr error_result.Rtimeout) ∧
      ∀ (st : state) (env : sem_env) (es : List exp) (st1 : state) (r : exp_result (List value)),
        EVERY no_ticks es ∧ evaluate_exps st env es = (st1, r) → st = st1 ∧ ¬r = exp_result.Rerr error_result.Rtimeout := by
  hol4 ⟨⟩ (recInduct evaluate_exp_ind
  \\ rpt conj_tac
  \\ rpt gen_tac
  \\ rw_ [no_ticks_def]
  \\ gvs [evaluate_exp_def, AllCaseEqs]
  \\ gvs [oneline all_values_def, eval_forall_def, AllCaseEqs, push_local_def, use_prev_def, unuse_prev_def, unuse_prev_heap_def, use_prev_heap_def, oneline do_cond_def, use_old_def, unuse_old_def, unuse_old_heap_def, use_old_heap_def, unset_prev_def, set_prev_def]
  \\ simp_ [state_component_equality]
  \\ metis_tac [PAIR])

/- HOL4: no_ticks e ∧ evaluate_exp st env e = (st1,r) ⇒ st1 = st ∧ r ≠ Rerr Rtimeout -/
theorem no_ticks_thm (e : exp) (st : state) (env : sem_env) (st1 : state) (r : exp_result value) :
    no_ticks e ∧ evaluate_exp st env e = (st1, r) → st1 = st ∧ ¬r = exp_result.Rerr error_result.Rtimeout := by
  hol4 ⟨⟩ (metis_tac [no_ticks_lemma])

/- HOL4: no_ticks e ⇒ (eval_exp st env e v ⇔ evaluate_exp st env e = (st,Rval v)) -/
theorem eval_exp_simple_def (e : exp) (st : state) (env : sem_env) (v : value) :
    no_ticks e → eval_exp st env e v = (evaluate_exp st env e = (st, exp_result.Rval v)) := by
  hol4 ⟨⟩ (rw_ []
  \\ gvs [eval_exp_def]
  \\ eq_tac
  \\ rw_ []
  \\ drule_all no_ticks_thm
  \\ strip_tac
  \\ gvs []
  >- (namedCases_on (evaluate_exp ({ st with clock := 0 }) env e) ["q r"]
   \\ mp_tac_spec no_ticks_thm [e, ({ st with clock := 0 }), env, q, r] mp_tac
   \\ simp_ []
   \\ strip_tac
   \\ drule evaluate_exp_add_to_clock
   \\ simp_ []
   \\ disch_then (qspecl_then [ck2] mp_tac)
   \\ gvs []
   \\ strip_tac
   \\ drule evaluate_exp_add_to_clock
   \\ simp_ []
   \\ disch_then (qspecl_then [st.clock] mp_tac)
   \\ simp_ [])
  \\ qexists_tac (st.clock)
  \\ qexists_tac (st.clock)
  \\ fs [])

/- HOL4: (∀i. eval_true (st with locals := (v,SOME (IntV i))::st.locals) env b) ∧ no_ticks b ⇒
  eval_true st env (Forall (v,IntT) b) -/
theorem eval_true_Forall (v : mlstring) (st : state) (env : sem_env) (b : exp) :
    (∀ (i : Int), eval_true { st with locals := (v, some (value.IntV i)) :: state.locals st } env b) ∧ no_ticks b →
      eval_true st env (exp.Forall (v, type.IntT) b) := by
  hol4 ⟨⟩ (Cases_on (no_ticks b)
  \\ simp_ []
  \\ hol_have (no_ticks (Forall (v,IntT) b)) by_ gvs [no_ticks_def]
  \\ imp_res_tac eval_exp_simple_def
  \\ rw_ [eval_true_def, evaluate_exp_def, eval_forall_def, oneline all_values_def]
  \\ fs [PULL_EXISTS, AllCaseEqs, push_local_def]
  \\ Cases_on (evaluate_exp { st with locals := (v, some (value.IntV i)) :: st.locals } env b)
  >- (qexists_tac (i)
      \\ fs [])
  >- (qexists_tac (i)
      \\ fs [])
  \\ CCONTR_TAC
  \\ gvs [])

/- HOL4: eval_exp st env b (BoolV bv) ∧ (bv ⇒ eval_true st env a) ⇒ eval_true st env (imp b a) -/
theorem IMP_eval_true_imp (st : state) (env : sem_env) (b : exp) (bv : Prop) (a : exp) :
    eval_exp st env b (value.BoolV bv) ∧ (bv → eval_true st env a) → eval_true st env (exp.BinOp bin_op.Imp b a) := by
  hol4 ⟨⟩ (rw_ [eval_true_def, eval_exp_def, evaluate_exp_def]
  \\ Cases_on bv
  \\ fs []
  >- (Cases_on (ck2 ≤ ck1')
      >- (qpat_x_assum (evaluate_exp _ _ b = _) assume_tac
          \\ drule evaluate_exp_add_to_clock
          \\ simp_ []
          \\ disch_then (qspecl_then [ck1'-ck2] assume_tac)
          \\ rfs []
          \\ qexists_tac (ck1 + (ck1'-ck2))
          \\ simp_ [do_sc_def, do_bop_def]
          \\ metis_tac [])
      \\ drule evaluate_exp_add_to_clock
      \\ simp_ []
      \\ disch_then (qspecl_then [ck2-ck1'] assume_tac)
      \\ rfs []
      \\ qexists_tac (ck1)
      \\ simp_ [do_sc_def, do_bop_def]
      \\ metis_tac [])
  \\ qexists_tac (ck1)
  \\ simp_ [do_sc_def, do_bop_def]
  \\ metis_tac [])

/- HOL4: eval_exp st env b (BoolV bv) ∧ eval_exp st env (conj bs) (BoolV bvs) ∧ bs ≠ [] ⇒
  eval_exp st env (conj (b::bs)) (BoolV (bv ∧ bvs)) -/
theorem eval_exp_conj_unroll (st : state) (env : sem_env) (b : exp) (bv : Prop) (bs : List exp) (bvs : Prop) :
    eval_exp st env b (value.BoolV bv) ∧ eval_exp st env (conj bs) (value.BoolV bvs) ∧ ¬bs = [] →
      eval_exp st env (conj (b :: bs)) (value.BoolV (bv ∧ bvs)) := by
  hol4 ⟨⟩ (Cases_on bs
  \\ rw_ [conj_def, eval_exp_def, evaluate_exp_def]
  \\ Cases_on (ck2 ≤ ck1')
  >- (last_x_assum assume_tac
      \\ drule evaluate_exp_add_to_clock
      \\ simp_ []
      \\ disch_then (qspecl_then [ck1'-ck2] assume_tac)
      \\ rfs []
      \\ qexists_tac (ck1 + (ck1'-ck2))
      \\ simp_ [do_sc_def, do_bop_def]
      \\ rw_ []
      \\ metis_tac [])
  \\ drule evaluate_exp_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [ck2-ck1'] assume_tac)
  \\ rfs []
  \\ qexists_tac (ck1)
  \\ simp_ [do_sc_def, do_bop_def]
  \\ rw_ []
  \\ metis_tac [])

/- HOL4: eval_exp st env a x ⇒ (eval_exp st env (Let [(n,a)] e) v ⇔ eval_exp (st with locals := (n,SOME x)::st.locals) env e v) -/
theorem eval_exp_Let1 (st : state) (env : sem_env) (a : exp) (x : value) (n : mlstring) (e : exp) (v : value) :
    eval_exp st env a x →
      eval_exp st env (exp.Let [(n, a)] e) v = eval_exp { st with locals := (n, some x) :: state.locals st } env e v := by
  hol4 ⟨⟩ (strip_tac
  \\ mp_tac_spec eval_exp_Let [st, env, [a], [x], [n], e, v] mp_tac
  \\ simp_ [ZIP_def, LIST_REL_def])

/- HOL4: eval_exp st env a x ∧ eval_exp (st with locals := (n,SOME x)::st.locals) env e v ⇒ eval_exp st env (Let [(n,a)] e) v -/
theorem IMP_eval_exp_Let1 (st : state) (env : sem_env) (a : exp) (x : value) (n : mlstring) (e : exp) (v : value) :
    eval_exp st env a x ∧ eval_exp { st with locals := (n, some x) :: state.locals st } env e v →
      eval_exp st env (exp.Let [(n, a)] e) v := by
  hol4 ⟨⟩ (metis_tac [eval_exp_Let1])

/- HOL4: eval_true st env (ForallHeap [] b) ⇒ ∀h. valid_mod st.heap [] h ⇒ eval_true (st with heap := h) env b -/
theorem eval_true_ForallHeap_NIL (st : state) (env : sem_env) (b : exp) :
    eval_true st env (exp.ForallHeap [] b) →
      ∀ (h : List heap_value), valid_mod (state.heap st) [] h → eval_true { st with heap := h } env b := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec eval_true_ForallHeap [st, env, [], b, []] mp_tac
  \\ impl_tac
  >- (simp_ [LIST_REL_def])
  \\ disch_then (qspecl_then [h] mp_tac)
  \\ simp_ [MAP])

/- HOL4: ∀st env b.
    eval_true st env (Forall (x,ty) b) ⇒
    ∀v. v ∈ all_values ty ⇒ eval_true (st with locals := (x,SOME v)::st.locals) env b -/
theorem eval_true_Forall_IMP (x : mlstring) (ty : type) (st : state) (env : sem_env) (b : exp) :
    eval_true st env (exp.Forall (x, ty) b) →
      ∀ (v : value), IN v (all_values ty) → eval_true { st with locals := (x, some v) :: state.locals st } env b := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec eval_true_Foralls [[(x, ty)], st, env, b] mp_tac
  \\ simp_ [Foralls_def]
  \\ disch_then (qspecl_then [[(x, some v)]] mp_tac)
  \\ simp_ []
  \\ disch_then irule
  \\ simp_ [])

/- HOL4: helper -/
theorem LIST_REL_MEM_IMP {α β : Type} [Nonempty α] [Nonempty β] (R : α → β → Prop) (xs : List α) (ys : List β) (x : α) :
    LIST_REL R xs ys → MEM x xs → ∃ y, MEM y ys ∧ R x y := by
  hol4 ⟨xs ys⟩ (Induct
  \\ Cases_on ys
  \\ fs []
  \\ rw_ []
  \\ metis_tac [])

/- HOL4: helper, `stmt_wp_sound[ArrSelLhs]` -/
theorem stmt_wp_sound_ArrSelLhs (b : Prop) (j j' : mlstring) (m : met → Prop) (arr_v : mlstring) (index_e rhs_e : exp) (el_ty : type) (post ens
    : List exp) (decs : Nat × List exp) (mods : List mlstring) (ls : List (mlstring × type)) :
    MEM arr_v mods ∧ ¬j = arr_v ∧ ¬j' = j ∧ ¬j' = arr_v ∧ get_type ls index_e = Sum.inr type.IntT ∧ get_type ls
      (exp.Var arr_v) = Sum.inr (type.ArrT el_ty) ∧ get_type ls rhs_e = Sum.inr el_ty ∧ no_Prev b index_e ∧ no_Prev
      b rhs_e ∧ no_Prev b (conj post) →
    wp_ok m [exp.BinOp bin_op.Le (exp.Lit (dafny_ast.lit.IntL (int_of_num 0))) index_e, exp.BinOp bin_op.Lt
      index_e (exp.ArrLen (exp.Var arr_v)), CanEval rhs_e, CanEval (exp.Var arr_v), exp.SetPrev (exp.ForallHeap
      [exp.Var arr_v] (exp.BinOp bin_op.Imp (conj [exp.BinOp bin_op.Eq (exp.ArrSel (exp.Var arr_v) (exp.Prev
      index_e)) (exp.Prev rhs_e), exp.Let [(j', exp.Prev index_e)] (exp.Forall (j, type.IntT) (exp.BinOp bin_op.Imp
      (conj [exp.UnOp un_op.Not (exp.BinOp bin_op.Eq (exp.Var j) (exp.Var j')), exp.BinOp bin_op.Le (exp.Lit
      (dafny_ast.lit.IntL (int_of_num 0))) (exp.Var j), exp.BinOp bin_op.Lt (exp.Var j) (exp.ArrLen (exp.Var
      arr_v))]) (exp.BinOp bin_op.Eq (exp.ArrSel (exp.Var arr_v) (exp.Var j)) (exp.PrevHeap (exp.ArrSel (exp.Var
      arr_v) (exp.Var j))))))]) (conj post)))] (statement.Assign [(lhs_exp.ArrSelLhs (exp.Var arr_v) index_e,
      rhs_exp.ExpRhs rhs_e)]) post ens decs mods ls := by
  hol4 ⟨⟩ (unfold wp_ok
  \\ rpt strip_tac
  \\ qpat_x_assum (∀ _ _ _ _ _ _, _) kall_tac
  \\ gvs [conditions_hold_def]
  \\ qpat_x_assum (eval_true st env (CanEval (exp.Var arr_v))) assume_tac
  \\ drule eval_true_CanEval
  \\ strip_tac
  \\ rename1 (eval_exp st env (exp.Var arr_v) arr_val)
  \\ qpat_x_assum (eval_true st env (CanEval rhs_e)) assume_tac
  \\ drule eval_true_CanEval
  \\ strip_tac
  \\ rename1 (eval_exp st env rhs_e v)
  \\ drule_all eval_exp_get_type
  \\ strip_tac
  \\ qpat_x_assum (get_type ls (exp.Var arr_v) = Sum.inr (type.ArrT el_ty)) assume_tac
  \\ qpat_x_assum (eval_exp st env (exp.Var arr_v) arr_val) assume_tac
  \\ drule_all eval_exp_get_type
  \\ qpat_x_assum (IN arr_val _) mp_tac
  \\ simp_ [all_values_def, GSPEC, EXISTS_PROD]
  \\ rpt strip_tac
  \\ gvs []
  \\ rename1 (eval_exp st env (exp.Var arr_v) (value.ArrV len loc el_ty))
  \\ hol_have (ALOOKUP st.locals arr_v = some (some (value.ArrV len loc el_ty))) by_
       (qpat_x_assum (eval_exp st env (exp.Var arr_v) _) mp_tac
        \\ simp_ [Once eval_exp_def, evaluate_exp_def]
        \\ simp_ [read_local_def, AllCaseEqs, state_component_equality]
        \\ rpt strip_tac
        \\ gvs [])
  \\ hol_have (value_inv st.heap (value.ArrV len loc el_ty)) by_
       (drule ALOOKUP_MEM
        \\ strip_tac
        \\ fs [state_inv_def, locals_inv_def, EVERY_MEM]
        \\ res_tac
        \\ fs [])
  \\ hol_have (∃ arr, oEL loc st.heap = some (heap_value.HArr arr el_ty) ∧ LENGTH arr = len) by_ (fs [value_inv_def])
  \\ gvs []
  \\ hol_have (mod_loc st.locals arr_v (LENGTH arr, loc, el_ty)) by_ (gvs [mod_loc_def])
  \\ hol_have (∃ i, eval_exp st env index_e (value.IntV (int_of_num i)) ∧ i < LENGTH arr) by_
       (qpat_x_assum (eval_true st env (exp.BinOp bin_op.Le _ _)) assume_tac
        \\ drule eval_true_le_0
        \\ strip_tac
        \\ qexists_tac (n)
        \\ simp_ []
        \\ mp_tac_spec eval_true_lt_IMP [st, env, index_e, int_of_num n, exp.ArrLen (exp.Var arr_v), int_of_num arr.length] mp_tac
        \\ impl_tac
        >- (simp_ []
            \\ simp_ [eval_exp_def, evaluate_exp_def, read_local_def, get_array_len_def]
            \\ simp_ [state_component_equality])
        \\ simp_ [int_of_num])
  \\ qabbrev_tac new_vals = (LUPDATE v i arr)
  \\ qabbrev_tac new_heap = (LUPDATE (heap_value.HArr new_vals el_ty) loc st.heap)
  \\ hol_have (value_inv st.heap v) by_
       (mp_tac_spec eval_exp_value_inv [st, env, rhs_e, v] mp_tac
        \\ impl_tac
        >- (imp_res_tac get_type_inr_can_get_type
            \\ simp_ [])
        \\ simp_ [])
  \\ hol_have (value_has_type el_ty v) by_
       (rewrite_tac [value_has_type_eq_all_values]
        \\ mp_tac_spec eval_exp_get_type [env, ls, rhs_e, el_ty, v, st] mp_tac
        \\ impl_tac
        >- (simp_ [])
        \\ simp_ [])
  \\ hol_have (state_inv { st with heap := new_heap }) by_
    (hol_have (update_array st (value.ArrV (LENGTH arr) loc el_ty) (value.IntV (int_of_num i)) v =
       some { st with heap := new_heap }) by_
       (unabbrev new_heap \\ unabbrev new_vals \\ gvs [update_array_def, val_to_num_def, NUM_OF_INT]
       \\ simp_ [int_of_num] \\ rw_ [] \\ omega
       \\ trace_state)
     \\ drule update_array_value_inv_pres \\ strip_tac
     \\ unabbrev new_heap \\ unabbrev new_vals
     \\ qpat_x_assum (state_inv st) mp_tac
     \\ simp_ [state_inv_def, locals_inv_def, EVERY_MEM]
     \\ strip_tac
     \\ conj_tac
     >- (rpt strip_tac \\ first_x_assum irule \\ res_tac)
     \\ qpat_x_assum (heap_inv st.heap) mp_tac
     \\ simp_ [heap_inv_def, LLOOKUP_LUPDATE] \\ strip_tac
     \\ rpt gen_tac
     \\ rw_ []
     >- (qpat_x_assum (oEL i' _ = some v') mp_tac
       \\ gvs [LLOOKUP_LUPDATE] \\ rw_ [] \\ fs [LLOOKUP] \\ res_tac \\ gvs []
       \\ conj_tac
       >- (qpat_x_assum (∀ x : value, _ → value_inv _ x) irule \\ metis_tac [])
       \\ metis_tac [])
     \\ fs [LLOOKUP] \\ res_tac \\ gvs []
     \\ conj_tac
     >- (qpat_x_assum (∀ x : value, _ → value_inv _ x) irule \\ metis_tac [])
     \\ metis_tac [])
  \\ hol_have (valid_mod st.heap [loc] new_heap) by_
       (unabbrev new_heap
        \\ simp_ [valid_mod_def, LLOOKUP_LUPDATE]
        \\ conj_tac
        >- (rpt strip_tac
            \\ gvs [LLOOKUP])
        \\ conj_tac
        >- (rpt strip_tac
            \\ rw_ []
            \\ unabbrev new_vals
            \\ gvs [oEL_THM, LLOOKUP])
        \\ unabbrev new_heap
        \\ fs [state_inv_def])
  \\ qexists_tac ({ st with heap := new_heap })
  \\ qexists_tac (stmt_result.Rcont)
  \\ simp_ []
  \\ conj_tac
  >- (irule eval_stmt_Assign
      \\ qexists_tac (st)
      \\ qexists_tac ([v])
      \\ simp_ []
      \\ conj_tac
      >- (mp_tac_spec IMP_eval_rhs_exps_MAP_ExpRhs [st, env, [rhs_e], [v]] mp_tac
          \\ simp_ [LIST_REL_def])
      \\ gvs [assi_values_def, assign_values_def, assign_value_def, AllCaseEqs, PULL_EXISTS]
      \\ gvs [evaluate_exp_def, read_local_def, AllCaseEqs, PULL_EXISTS, mod_loc_def]
      \\ gvs [update_array_def, AllCaseEqs, PULL_EXISTS]
      \\ qpat_x_assum (eval_exp st env index_e _) assume_tac
      \\ fs [eval_exp_def]
      \\ pop_assum irule_at
      \\ fs [val_to_num_def, int_of_num]
      \\ simp_ [NUM_OF_INT])
  \\ conj_tac
  >- (irule valid_mod_subset
      \\ qexists_tac ([loc])
      \\ gvs []
      \\ drule_all LIST_REL_MEM_IMP
      \\ gvs [mod_loc_def, EXISTS_PROD]
      \\ gvs [MEM_MAP, PULL_EXISTS]
      \\ rw_ []
      \\ first_x_assum irule_at
      \\ fs [get_loc_def])
  \\ rewrite_tac [GSYM eval_true_conj_every]
  \\ qpat_x_assum (eval_true st env (exp.SetPrev _)) assume_tac
  \\ drule eval_true_SetPrev
  \\ strip_tac
  \\ hol_have (∀ bd, eval_true { st with locals_prev := st.locals, heap_prev := st.heap } env (exp.ForallHeap [exp.Var arr_v] bd) →
      eval_true { st with locals_prev := st.locals, heap_prev := st.heap, heap := new_heap } env bd) by_
    (rpt strip_tac
     \\ mp_tac_spec eval_true_ForallHeap [{ st with locals_prev := st.locals, heap_prev := st.heap }, env, [arr_v], bd, [(arr.length, loc, el_ty)]] mp_tac
     \\ impl_tac >- (simp_ [MAP, LIST_REL_def, mod_loc_def])
     \\ disch_then irule \\ fs [MAP, get_loc_def, valid_mod_def])
  \\ first_x_assum drule
  \\ strip_tac
  \\ rewrite_tac [eval_true_def]
  \\ irule eval_exp_no_Prev_alt
  \\ reverse conj_tac
  >- (metis_tac [])
  \\ qexists_tac (st.locals)
  \\ qexists_tac (st.heap)
  \\ simp_ [GSYM eval_true_def]
  \\ irule eval_true_imp
  \\ first_x_assum irule_at
  \\ simp_ [eval_true_conj_every]
  \\ conj_tac
  >- (irule eval_true_dfy_eq
      \\ simp_ [eval_exp_Prev]
      \\ qexists_tac (v)
      \\ reverse conj_tac
      >- (irule eval_exp_no_Prev_alt
          \\ reverse conj_tac
          >- (metis_tac [])
          \\ qexists_tac (st.locals_prev)
          \\ qexists_tac (st.heap_prev)
          \\ qpat_x_assum (eval_exp _ _ _ v) mp_tac
          \\ match_mp_tac EQ_IMPLIES
          \\ gvs [state_component_equality])
      \\ irule eval_exp_ArrSel
      \\ qexists_tac (LENGTH arr)
      \\ qexists_tac (loc)
      \\ qexists_tac (el_ty)
      \\ conj_tac
      >- (simp_ [])
      \\ qexists_tac (i)
      \\ simp_ [eval_exp_Prev]
      \\ conj_tac
      >- (irule eval_exp_no_Prev_alt
          \\ reverse conj_tac
          >- (metis_tac [])
          \\ qexists_tac (st.locals_prev)
          \\ qexists_tac (st.heap_prev)
          \\ qpat_x_assum (eval_exp _ _ index_e _) mp_tac
          \\ match_mp_tac EQ_IMPLIES
          \\ gvs [state_component_equality])
      \\ qexists_tac (new_vals)
      \\ hol_have (loc < LENGTH st.heap) by_ (fs [oEL_THM])
      \\ unabbrev new_heap
      \\ unabbrev new_vals
      \\ mp_tac_spec LLOOKUP_LUPDATE [st.heap, loc, loc, heap_value.HArr (LUPDATE v i arr) el_ty] mp_tac
      \\ mp_tac_spec LLOOKUP_LUPDATE [arr, i, i, v] mp_tac
      \\ simp_ [LLOOKUP]
      \\ rpt strip_tac
      \\ simp_ [])
  \\ rewrite_tac [eval_true_def]
  \\ irule IMP_eval_exp_Let1
  \\ rewrite_tac [GSYM eval_true_def]
  \\ qexists_tac (value.IntV (int_of_num i))
  \\ conj_tac
  >- (simp_ [eval_exp_Prev]
      \\ irule eval_exp_no_Prev_alt
      \\ reverse conj_tac
      >- (metis_tac [])
      \\ qexists_tac (st.locals_prev)
      \\ qexists_tac (st.heap_prev)
      \\ qpat_x_assum (eval_exp _ _ index_e _) mp_tac
      \\ match_mp_tac EQ_IMPLIES
      \\ gvs [state_component_equality])
  \\ irule eval_true_Forall
  >- (qx_gen_tac jv
      \\ irule IMP_eval_true_imp
      \\ qexists_tac ((jv ≠ int_of_num i) ∧ (0 ≤ jv) ∧ (jv < int_of_num (LENGTH arr)))
      \\ reverse conj_tac
      >- (rpt strip_tac
          \\ irule eval_true_dfy_eq
          \\ hol_have (∃ n : Nat, jv = int_of_num n) by_
               (qexists_tac (jv.toNat)
                \\ simp_ [int_of_num]
                \\ omega)
          \\ gvs []
          \\ hol_have (n < LENGTH arr) by_ (gvs [int_of_num])
          \\ qexists_tac (EL n arr)
          \\ rewrite_tac [eval_exp_PrevHeap]
          \\ simp_ []
          \\ conj_tac
          >- (irule eval_exp_ArrSel
              \\ qexists_tac (LENGTH arr)
              \\ qexists_tac (loc)
              \\ qexists_tac (el_ty)
              \\ conj_tac
              >- (gvs [mod_loc_def])
              \\ qexists_tac (n)
              \\ conj_tac
              >- (simp_ [eval_exp_def, evaluate_exp_def, read_local_def, ALOOKUP_def, state_component_equality])
              \\ qexists_tac (LUPDATE v i arr)
              \\ hol_have (loc < LENGTH st.heap ∧ ¬i = n) by_
                   (gvs [oEL_THM, int_of_num]
                    \\ metis_tac [])
              \\ mp_tac_spec LLOOKUP_LUPDATE [st.heap, loc, loc, heap_value.HArr (LUPDATE v i arr) el_ty] mp_tac
              \\ mp_tac_spec LLOOKUP_LUPDATE [arr, i, n, v] mp_tac
              \\ simp_ [LLOOKUP]
              \\ rpt strip_tac
              \\ gvs [oEL_THM])
          \\ irule eval_exp_ArrSel
          \\ qexists_tac (LENGTH arr)
          \\ qexists_tac (loc)
          \\ qexists_tac (el_ty)
          \\ conj_tac
          >- (gvs [mod_loc_def])
          \\ qexists_tac (n)
          \\ conj_tac
          >- (simp_ [eval_exp_def, evaluate_exp_def, read_local_def, ALOOKUP_def, state_component_equality])
          \\ qexists_tac (arr)
          \\ gvs [oEL_THM])
      \\ hol_have (¬j = j') by_ (metis_tac [])
      \\ irule eval_exp_conj_unroll
      \\ simp_ []
      \\ TRY (irule eval_exp_conj_unroll)
      \\ simp_ [conj_def]
      \\ fs [eval_exp_def, evaluate_exp_def, do_sc_def, read_local_def, do_bop_def, do_uop_def]
      \\ gvs [get_array_len_def, state_component_equality])
  \\ simp_ [no_ticks_def, conj_def])

/- HOL4: eval_exp st env len_e (IntV (&len)) ∧ eval_exp st env el_e el_v ∧
  update_local_aux st.locals arr_v (ArrV len (LENGTH st.heap) el_ty) = SOME new_l ⇒
  eval_stmt st env (Assign [(VarLhs arr_v,ArrAlloc len_e el_e el_ty)])
    (st with <|heap := st.heap ++ [HArr (REPLICATE len el_v) el_ty]; locals := new_l|>) Rcont -/
theorem eval_stmt_ArrAlloc (st : state) (env : sem_env) (len_e : exp) (len : Nat) (el_e : exp) (el_v : value) (arr_v : mlstring) (el_ty : type) (new_l : List (mlstring × Option value)) :
    eval_exp st env len_e (value.IntV (int_of_num len)) ∧
        eval_exp st env el_e el_v ∧
          update_local_aux (state.locals st) arr_v (value.ArrV len (LENGTH (state.heap st)) el_ty) = some new_l →
      eval_stmt st env (statement.Assign [(lhs_exp.VarLhs arr_v, rhs_exp.ArrAlloc len_e el_e el_ty)])
        { st with locals := new_l, heap := APPEND (state.heap st) [heap_value.HArr (REPLICATE len el_v) el_ty] }
        stmt_result.Rcont := by
  hol4 ⟨⟩ (rw_ [eval_exp_def, eval_stmt_def, evaluate_stmt_def, AllCaseEqs, PULL_EXISTS]
  \\ fs [evaluate_rhs_exps_def, AllCaseEqs, PULL_EXISTS]
  \\ gvs [assign_values_def, assign_value_def, AllCaseEqs, PULL_EXISTS, evaluate_rhs_exp_def, alloc_array_def, oneline val_to_num_def, update_local_def]
  \\ with_thm evaluate_exp_add_to_clock dxrule
  \\ disch_then (qspecl_then [ck2] mp_tac)
  \\ with_thm evaluate_exp_add_to_clock dxrule
  \\ disch_then (qspecl_then [ck1'] mp_tac)
  \\ simp_ []
  \\ rpt strip_tac
  \\ qexists_tac (ck1 + ck1')
  \\ qexists_tac (ck2 + ck2')
  \\ hol_have (ck2 + ck1' = ck1' + ck2 ∧ ck2' + ck2 = ck2 + ck2') by_ (simp_ [ADD_COMM])
  \\ gvs [NUM_OF_INT]
  \\ qexists_tac ({ st with clock := ck2 + ck2', heap := APPEND (state.heap st) [heap_value.HArr (REPLICATE len el_v) el_ty] } : state)
  \\ qexists_tac (exp_result.Rval [value.ArrV len (LENGTH (state.heap st)) el_ty])
  \\ conj_tac
  >- (qexists_tac ({ st with clock := ck2 + ck2', heap := APPEND (state.heap st) [heap_value.HArr (REPLICATE len el_v) el_ty] } : state)
   \\ qexists_tac (exp_result.Rval (value.ArrV len (LENGTH (state.heap st)) el_ty))
   \\ simp_ [])
  \\ simp_ [assign_values_def, assign_value_def, update_local_def])

/- HOL4: LLOOKUP (SNOC x xs) n = SOME y ⇔ LLOOKUP xs n = SOME y ∨ n = LENGTH xs ∧ x = y -/
theorem oEL_SNOC {α : Type} [Nonempty α] (n : Nat) (x : α) (xs : List α) (y : α) :
    (oEL n (SNOC x xs) = some y) = (oEL n xs = some y ∨ n = LENGTH xs ∧ x = y) := by
  hol4 ⟨⟩ (gvs [oEL_THM]
  \\ Cases_on (n = LENGTH xs)
  \\ gvs []
  >- simp_ [EL_APPEND2, SNOC_APPEND]
  \\ Cases_on (n < LENGTH xs)
  \\ fs [EL_APPEND1, SNOC_APPEND])

/- HOL4: helper, `stmt_wp_sound[While]` -/
theorem stmt_wp_sound_While (b : Prop) (body_wp : List exp) (m : met → Prop) (guard : exp) (invs ds ms : List exp) (body : statement) (post
    ens : List exp) (decs : Nat × List exp) (ls : List (mlstring × type)) (ds_vars : List mlstring) (ls1 : List
    (mlstring × type)) (loop_cond body_cond : exp) (mods ms_vars : List mlstring) :
    DISJOINT (LIST_TO_SET ds_vars) (LIST_TO_SET (APPEND (APPEND (MAP Prod.fst ls) (FLAT (MAP get_vars_exp ens)))
      (get_vars_stmt (statement.While guard invs ds ms body)))) →
    SUBSET (freevars body_cond) (LIST_TO_SET (APPEND ds_vars (MAP Prod.fst ls))) →
    SUBSET (assigned_in body) (LIST_TO_SET (MAP Prod.fst ls)) →
    INTER (assigned_in body) (LIST_TO_SET mods) = EMPTY →
    INTER (LIST_TO_SET ds_vars) (LIST_TO_SET mods) = EMPTY →
    LENGTH ds_vars = LENGTH ds →
    ALL_DISTINCT ds_vars →
    get_type ls guard = Sum.inr type.BoolT →
    EVERY (fun d => get_type ls d = Sum.inr type.IntT) ds →
    no_Prev b guard →
    EVERY (no_Prev b) post →
    EVERY (no_Prev b) invs →
    EVERY (no_Prev b) ds →
    EVERY (no_Prev b) body_wp →
    EVERY (no_Prev b) (Prod.snd decs) →
    dest_Vars ms = Sum.inr ms_vars →
    SUBSET (LIST_TO_SET ms_vars) (LIST_TO_SET mods) →
    ls1 = FILTER (fun (v, _) => assigned_in body v) ls →
    body_cond = exp.BinOp bin_op.Imp (conj (APPEND (guard :: invs) (MAP2 dec_assum ds_vars ds))) (conj body_wp) →
    loop_cond = exp.ForallHeap (MAP exp.Var ms_vars) (Foralls (APPEND (MAP (fun v => (v, type.IntT)) ds_vars) ls)
      body_cond) →
    stmt_wp m body_wp body (APPEND (APPEND (APPEND invs [CanEval guard]) (MAP CanEval ds)) (decreases_check (0,
      ds) (0, MAP exp.Var ds_vars))) ens decs ms_vars (APPEND (MAP (fun v => (v, type.IntT)) ds_vars) ls) →
    wp_ok m body_wp body (APPEND (APPEND (APPEND invs [CanEval guard]) (MAP CanEval ds)) (decreases_check (0, ds)
      (0, MAP exp.Var ds_vars))) ens decs ms_vars (APPEND (MAP (fun v => (v, type.IntT)) ds_vars) ls) →
    wp_ok m (APPEND (APPEND (APPEND (APPEND invs [CanEval guard]) (MAP CanEval ds)) (MAP (CanEval ∘ exp.Var ∘
      Prod.fst) ls)) [loop_cond, exp.ForallHeap (MAP exp.Var ms_vars) (Foralls ls1 (exp.BinOp bin_op.Imp (conj
      (exp.UnOp un_op.Not guard :: invs)) (conj post)))]) (statement.While guard invs ds ms body) post ens decs mods
      ls := by
  hol4 ⟨⟩ (unfold wp_ok
  \\ rpt strip_tac
  \\ hol_have (∃ while_mod_locs, LIST_REL (mod_loc st.locals) ms_vars while_mod_locs ∧ SUBSET (LIST_TO_SET while_mod_locs) (LIST_TO_SET mod_locs)) by_
       (simp_ [SUBSET_DEF, GSYM EVERY_MEM]
        \\ irule IMP_LIST_REL_EXISTS_EVERY
        \\ fs [EVERY_MEM, SUBSET_DEF]
        \\ rw_ []
        \\ first_x_assum drule
        \\ strip_tac
        \\ drule_all LIST_REL_MEM_IMP
        \\ strip_tac
        \\ qexists_tac (y.1)
        \\ qexists_tac (y.2.1)
        \\ qexists_tac (y.2.2)
        \\ fs [])
  \\ qsuff_tac (∀ stx : state,
       conditions_hold stx env (APPEND (APPEND invs [CanEval guard]) (MAP CanEval ds)) ∧
       state_inv stx ∧
       LIST_REL (mod_loc stx.locals) ms_vars while_mod_locs ∧
       strict_locals_ok ls stx.locals ∧
       stx.locals_old = st.locals_old ∧
       stx.heap_old = st.heap_old ∧
       valid_mod st.heap (MAP get_loc while_mod_locs) stx.heap →
       ∃ st' ret,
         eval_stmt stx env (statement.While guard invs ds ms body) st' ret ∧
         st'.locals_old = stx.locals_old ∧
         st'.heap_old = stx.heap_old ∧
         valid_mod stx.heap (MAP get_loc while_mod_locs) st'.heap ∧
         state_inv st' ∧
         LIST_REL (mod_loc st'.locals) ms_vars while_mod_locs ∧
         locals_ok ls st'.locals ∧
         match ret with
         | stmt_result.Rcont => conditions_hold st' env (exp.UnOp un_op.Not guard :: invs)
         | stmt_result.Rstop stop.Sret => conditions_hold st' env ens
         | stmt_result.Rstop (stop.Serr v3) => False)
  >- (disch_then (qspecl_then [st] mp_tac)
      \\ impl_tac
      >- (gvs [conditions_hold_def]
          \\ drule_all locals_ok_IMP_strict_locals_ok
          \\ fs []
          \\ strip_tac
          \\ irule valid_mod_refl
          \\ fs [state_inv_def])
      \\ strip_tac
      \\ qexists_tac (st')
      \\ qexists_tac (ret)
      \\ simp_ []
      \\ hol_have (LIST_REL (mod_loc st'.locals) mods mod_locs) by_
           (irule EVERY2_MEM_MONO_weak
            \\ qexists_tac (mod_loc st.locals)
            \\ reverse conj_tac
            >- simp_ []
            \\ rw_ []
            \\ namedCases_on (y) ["len r"]
            \\ namedCases_on (r) ["loc ty"]
            \\ gvs [mod_loc]
            \\ drule assigned_in_thm
            \\ strip_tac
            \\ first_x_assum (qspecl_then [x] mp_tac)
            \\ impl_tac
            >- (fs [assigned_in, EXTENSION]
                \\ metis_tac [EL_MEM, IN_DEF])
            \\ simp_ []
            \\ fs [assigned_in_def, EXTENSION]
            \\ metis_tac [EL_MEM, IN_DEF])
      \\ gvs [conditions_hold_def]
      \\ gvs [GSYM conditions_hold_def]
      \\ conj_tac
      >- (irule valid_mod_subset
          \\ qpat_x_assum (valid_mod _ _ _) irule_at
          \\ fs [SUBSET_DEF, MEM_MAP, PULL_EXISTS]
          \\ metis_tac [])
      \\ reverse (Cases_on (ret))
      \\ gvs []
      >- (Cases_on (s)
          \\ gvs [])
      \\ qpat_x_assum (eval_true _ _ (exp.ForallHeap _ (Foralls (APPEND _ _) _))) kall_tac
      \\ drule_all eval_true_ForallHeap
      \\ strip_tac
      \\ pop_assum (qspecl_then [st'.heap] mp_tac)
      \\ impl_tac
      >- simp_ []
      \\ strip_tac
      \\ drule eval_true_Foralls
      \\ qabbrev_tac vs = (FILTER (fun (v, _) => assigned_in body v) ls)
      \\ hol_have (conditions_hold st env (MAP (CanEval ∘ exp.Var ∘ Prod.fst) vs)) by_
           (unabbrev vs
            \\ fs [conditions_hold_def, EVERY_MEM, mem_filter_hol, PULL_EXISTS, MEM_MAP]
            \\ rpt strip_tac
            \\ fs [mem_filter_hol]
            \\ res_tac)
      \\ qabbrev_tac vals = (MAP (fun (v, _) => (v, ALOOKUP st'.locals v)) vs)
      \\ hol_have (EVERY (IS_SOME_SOME ∘ Prod.snd) vals) by_
           (unabbrev vals
            \\ gvs [EVERY_MAP]
            \\ simp_ [LAMBDA_PROD]
            \\ simp_ [EVERY_MEM, FORALL_PROD]
            \\ rw_ []
            \\ irule eval_stmt_assigned_inv
            \\ qexists_tac (st)
            \\ conj_tac
            >- metis_tac []
            \\ fs [conditions_hold_def, EVERY_MEM, MEM_MAP, PULL_EXISTS]
            \\ first_x_assum dxrule
            \\ simp_ []
            \\ strip_tac
            \\ imp_res_tac eval_true_CanEval_Var_IS_SOME_SOME
            \\ simp_ [])
      \\ disch_then (qspecl_then [MAP (fun (v, val) => (v, THE val)) vals] mp_tac)
      \\ impl_tac
      >- (unabbrev vals
          \\ gvs [MAP_MAP_o]
          \\ gvs [LIST_REL_EL_EQN, EL_MAP, EVERY_EL]
          \\ rpt strip_tac
          \\ qabbrev_tac vs = (FILTER (fun (v, _) => assigned_in body v) ls)
          \\ namedCases_on (EL n vs) ["v ty"]
          \\ fs []
          \\ first_x_assum drule
          \\ fs [IS_SOME_SOME_def]
          \\ strip_tac
          \\ fs []
          \\ hol_have (locals_ok vs st'.locals) by_
               (unabbrev vs
                \\ metis_tac [locals_ok_filter])
          \\ pop_mp
          \\ simp_ [locals_ok_def, MEM_EL, PULL_EXISTS, GSYM AND_IMP_INTRO]
          \\ disch_then drule
          \\ simp_ []
          \\ rw_ [])
      \\ strip_tac
      \\ qsuff_tac (eval_true st' env (exp.BinOp bin_op.Imp (conj (exp.UnOp un_op.Not guard :: invs)) (conj post)))
      >- (strip_tac
          \\ drule eval_true_imp
          \\ gvs [eval_true_conj_every, conditions_hold_def])
      \\ drule assigned_in_thm
      \\ simp_ [assigned_in]
      \\ strip_tac
      \\ qabbrev_tac new_locals = (REVERSE (MAP (fun (v, val) => (v, THE val)) vals) ++ st.locals)
      \\ hol_have (ALOOKUP st'.locals = ALOOKUP new_locals) by_
           (simp_ [FUN_EQ_THM]
            \\ qx_gen_tac v
            \\ unabbrev new_locals
            \\ simp_ [ALOOKUP_APPEND]
            \\ reverse (Cases_on (assigned_in body v))
            >- (CASE_TAC
                \\ fs []
                \\ dxrule ALOOKUP_MEM
                \\ unabbrev vals
                \\ unabbrev vs
                \\ simp_ [MEM_MAP, EXISTS_PROD, mem_filter_hol]
                \\ rw_ []
                \\ fs [mem_filter_hol])
            \\ hol_have (MEM v (MAP Prod.fst ls)) by_ (fs [SUBSET_DEF, IN_DEF])
            \\ hol_have (MEM v (MAP Prod.fst vs)) by_
                 (pop_mp
                  \\ unabbrev vs
                  \\ simp_ [MEM_MAP, mem_filter_hol, PULL_EXISTS, EXISTS_PROD]
                  \\ metis_tac [])
            \\ pop_mp
            \\ simp_ [MEM_MAP, PULL_EXISTS, FORALL_PROD]
            \\ rpt strip_tac
            \\ hol_have (ALL_DISTINCT (MAP Prod.fst (REVERSE (MAP (fun (v, val) => (v, THE val)) vals)))) by_
                 (rewrite_tac [MAP_REVERSE, ALL_DISTINCT_REVERSE]
                  \\ unabbrev vals
                  \\ simp_ [MAP_MAP_o, o_DEF, LAMBDA_PROD, FST_pair]
                  \\ hol_have (locals_ok vs st.locals) by_
                       (unabbrev vs
                        \\ metis_tac [locals_ok_filter])
                  \\ fs [locals_ok_def])
            \\ hol_have (ALOOKUP (REVERSE (MAP (fun (v, val) => (v, THE val)) vals)) v = some (THE (ALOOKUP st'.locals v))) by_
                 (dep_rewrite [alookup_eq_mem]
                  \\ conj_tac
                  >- (pop_mp
                      \\ simp_ [MAP_REVERSE, ALL_DISTINCT_REVERSE])
                  \\ unabbrev vals
                  \\ simp_ [MEM_MAP, EXISTS_PROD]
                  \\ metis_tac [])
            \\ simp_ []
            \\ qpat_x_assum (EVERY _ vals) mp_tac
            \\ unabbrev vals
            \\ simp_ [EVERY_MEM, MEM_MAP, EXISTS_PROD, PULL_EXISTS]
            \\ disch_then drule
            \\ simp_ [IS_SOME_SOME_def]
            \\ strip_tac
            \\ simp_ [])
      \\ qpat_x_assum (eval_true _ _ _) mp_tac
      \\ rewrite_tac [eval_true_def]
      \\ drule eval_exp_swap_locals
      \\ disch_then rewrite_with
      \\ strip_tac
      \\ drule eval_exp_no_Prev
      \\ disch_then (qspecl_then [b] mp_tac)
      \\ impl_tac
      >- simp_ [no_Prev_imp, no_Prev_conj, no_Prev_not]
      \\ disch_then (qspecl_then [st'.locals_prev, st'.heap_prev] mp_tac)
      \\ match_mp_tac EQ_IMPLIES
      \\ refine congrFun (congrFun (congrFun ?_ _) _) _
      \\ irule eval_exp_eq_ignore_clock
      \\ gvs [state_component_equality])
  \\ qsuff_tac (∀ (x : Nat × List (Option Nat)) (stx : state),
       x = eval_measure stx env (0, ds) ∧
       conditions_hold stx env (APPEND (APPEND invs [CanEval guard]) (MAP CanEval ds)) ∧
       state_inv stx ∧
       LIST_REL (mod_loc stx.locals) ms_vars while_mod_locs ∧
       strict_locals_ok ls stx.locals ∧
       stx.locals_old = st.locals_old ∧
       stx.heap_old = st.heap_old ∧
       valid_mod st.heap (MAP get_loc while_mod_locs) stx.heap →
       ∃ st' ret,
         eval_stmt stx env (statement.While guard invs ds ms body) st' ret ∧
         st'.locals_old = stx.locals_old ∧
         st'.heap_old = stx.heap_old ∧
         valid_mod stx.heap (MAP get_loc while_mod_locs) st'.heap ∧
         state_inv st' ∧
         LIST_REL (mod_loc st'.locals) ms_vars while_mod_locs ∧
         locals_ok ls st'.locals ∧
         match ret with
         | stmt_result.Rcont => conditions_hold st' env (exp.UnOp un_op.Not guard :: invs)
         | stmt_result.Rstop stop.Sret => conditions_hold st' env ens
         | stmt_result.Rstop (stop.Serr v3) => False)
  >- (rpt strip_tac
      \\ first_x_assum irule
      \\ simp_ [])
  \\ match_mp_tac WF_ind
  \\ qx_gen_tac x
  \\ strip_tac
  \\ qx_gen_tac st1
  \\ strip_tac
  \\ gvs [conditions_hold_def]
  \\ gvs [GSYM conditions_hold_def]
  \\ hol_have (locals_ok ls st1.locals) by_ (imp_res_tac strict_locals_ok_IMP_locals_ok)
  \\ drule_all eval_bool_IMP
  \\ strip_tac
  \\ reverse (Cases_on (guard_b))
  >- (qexists_tac (st1)
      \\ qexists_tac (stmt_result.Rcont)
      \\ simp_ [eval_stmt_While_stop]
      \\ drule eval_exp_bool_not
      \\ strip_tac
      \\ fs [eval_true_def]
      \\ irule valid_mod_refl
      \\ fs [state_inv_def])
  \\ hol_have (∃ ds_vals, LIST_REL (fun e v => eval_exp st1 env e v) ds ds_vals) by_
       (irule MAP_CanEval_IMP
        \\ fs [conditions_hold_def, EVERY_MEM, MEM_MAP, PULL_EXISTS])
  \\ pop_mp
  \\ strip_tac
  \\ qabbrev_tac ds1 = (ZIP (ds_vars, MAP some ds_vals))
  \\ hol_have (MAP Prod.fst ds1 = ds_vars) by_
       (imp_res_tac LIST_REL_LENGTH
        \\ unabbrev ds1
        \\ gvs [MAP_ZIP])
  \\ hol_have (EVERY (fun v => ∃ i, v = value.IntV i) ds_vals) by_
       (qpat_x_assum (EVERY (fun d => get_type ls d = _) ds) assume_tac
        \\ fs [EVERY_EL]
        \\ rpt strip_tac
        \\ fs [LIST_REL_EL_EQN]
        \\ rfs []
        \\ mp_tac_spec eval_exp_get_type [env, ls, EL n ds, type.IntT, EL n ds_vals, st1] mp_tac
        \\ impl_tac
        >- (simp_ []
            \\ metis_tac [])
        \\ simp_ [all_values])
  \\ hol_have (strict_locals_ok (MAP (fun v => (v, type.IntT)) ds_vars) ds1) by_
       (simp_ [strict_locals_ok, MAP_MAP_o, o_DEF]
        \\ simp_ [MEM_MAP, PULL_EXISTS]
        \\ rpt strip_tac
        \\ fs [EVERY_MEM]
        \\ hol_have (ALL_DISTINCT (MAP Prod.fst ds1)) by_ (simp_ [])
        \\ dxrule alookup_eq_mem
        \\ disch_then rewrite_with
        \\ qpat_x_assum (MEM n ds_vars) mp_tac
        \\ simp_ [MEM_EL, PULL_EXISTS]
        \\ rpt strip_tac
        \\ rename1 (EL k _)
        \\ imp_res_tac LIST_REL_LENGTH
        \\ hol_have (k < LENGTH ds_vals) by_ (fs [])
        \\ hol_have (∃ i, EL k ds_vals = value.IntV i) by_
             (first_x_assum irule
              \\ metis_tac [MEM_EL])
        \\ pop_mp
        \\ strip_tac
        \\ qexists_tac (value.IntV i)
        \\ simp_ [all_values]
        \\ unabbrev ds1
        \\ simp_ [MEM_EL]
        \\ qexists_tac (k)
        \\ dep_rewrite [EL_ZIP]
        \\ fs [EL_MAP, LENGTH_ZIP, ZIP])
  \\ qpat_x_assum (∀ _ _ _, _ → ∃ st' ret, eval_stmt _ _ body st' ret ∧ _)
       (qspecl_then [{ st1 with locals := ds1 ++ st1.locals }, env, while_mod_locs] mp_tac)
  \\ hol_have (eval_measure st env (wrap_old decs) = eval_measure st1 env (wrap_old decs)) by_
       (Cases_on (decs)
        \\ fs [eval_measure, wrap_old]
        \\ irule eval_decreases_old_eq_no_Prev
        \\ fs []
        \\ metis_tac [])
  \\ impl_tac
  >- (conj_tac
    >- (rpt strip_tac
      \\ qpat_x_assum (∀ _ _ _ _ _ _, _)
           (qspecl_then [st', name', mspec', body', mods', mod_locs'] mp_tac)
      \\ impl_tac >- (fs [eval_measure_with_locals_wrap_old])
      \\ strip_tac \\ metis_tac [])
    \\ simp_ []
    \\ conj_tac
    >- (fs [state_inv_def, locals_inv_append]
      \\ irule locals_inv_intv
      \\ unabbrev ds1
      \\ imp_res_tac LIST_REL_LENGTH
      \\ mp_tac_spec MAP_ZIP [ds_vars, MAP some ds_vals] mp_tac
      \\ impl_tac >- fs []
      \\ strip_tac \\ gvs [EVERY_MEM, MEM_MAP, PULL_EXISTS])
    \\ conj_tac
    >- (irule EVERY2_MEM_MONO_weak
      \\ qexists_tac (mod_loc st1.locals)
      \\ reverse conj_tac >- simp_ []
      \\ rw_ []
      \\ irule mod_loc_prepend_outside \\ simp_ []
      \\ fs [DISJOINT_DEF, EXTENSION, get_vars_stmt, SUBSET_DEF]
      \\ metis_tac [])
    \\ hol_have (locals_ok (MAP (fun v => (v, type.IntT)) ds_vars) ds1) by_
      (unabbrev ds1 \\ imp_res_tac LIST_REL_LENGTH \\ irule locals_ok_IntT_MAP_ZIP \\ fs [])
    \\ hol_have (locals_ok (APPEND (MAP (fun v => (v, type.IntT)) ds_vars) ls) (ds1 ++ st1.locals)) by_
      (hol_have (DISJOINT (LIST_TO_SET (MAP Prod.fst (MAP (fun v => (v, type.IntT)) ds_vars))) (LIST_TO_SET (MAP Prod.fst ls))) by_
        (simp_ [MAP_MAP_o, o_DEF] \\ fs [IN_DISJOINT] \\ metis_tac [])
      \\ hol_have (DISJOINT (LIST_TO_SET (MAP Prod.fst ds1)) (LIST_TO_SET (MAP Prod.fst ls))) by_
        (simp_ [] \\ fs [IN_DISJOINT] \\ metis_tac [])
      \\ exact locals_ok_split _ _ _ _ ⟨by assumption, by assumption, by assumption, by assumption⟩)
    \\ simp_ []
    \\ qpat_x_assum (eval_true _ _ (exp.ForallHeap _ (Foralls (FILTER _ _) _))) kall_tac
    \\ drule_all eval_true_ForallHeap \\ strip_tac
    \\ pop_assum (qspecl_then [st1.heap] mp_tac) \\ impl_tac >- simp_ []
    \\ strip_tac
    \\ dxrule eval_true_Foralls
    \\ disch_then (qspecl_then [ds1 ++ MAP (fun (v, _) => (v, THE (ALOOKUP st1.locals v))) ls] mp_tac)
    \\ impl_tac
    >- (dep_rewrite [LIST_REL_APPEND_EQ]
      \\ imp_res_tac LIST_REL_LENGTH
      \\ conj_tac >- fs []
      \\ conj_tac
      >- (unabbrev ds1 \\ exact strict_locals_ok_IMP_LIST_REL_2 _ _ ⟨by assumption, by assumption, by simp_all [LENGTH]⟩)
      \\ simp_ [LIST_REL_EL_EQN, EL_MAP]
      \\ rpt strip_tac \\ namedCases_on (EL n ls) ["v ty"]
      \\ hol_have (MEM (v, ty) ls) by_ (metis_tac [MEM_EL])
      \\ qpat_x_assum (strict_locals_ok ls st1.locals) mp_tac
      \\ simp_ [strict_locals_ok]
      \\ rpt strip_tac \\ first_x_assum drule \\ strip_tac
      \\ dep_rewrite [EL_MAP] \\ fs [])
    \\ qabbrev_tac ys = (REVERSE (ds1 ++ MAP (fun (v, _) => (v, THE (ALOOKUP st1.locals v))) ls) ++ st.locals)
    \\ qabbrev_tac zs = (ds1 ++ st1.locals)
    \\ qabbrev_tac bc = (exp.BinOp bin_op.Imp (conj (guard :: (invs ++ MAP2 dec_assum ds_vars ds))) (conj body_wp))
    \\ strip_tac
    \\ hol_have (eval_true { st with locals := zs, heap := st1.heap } env bc) by_
      (mp_tac_spec eval_exp_freevars_lemma [bc, ys, zs, { st with heap := st1.heap }, env, value.BoolV True] mp_tac
      \\ impl_tac
      >- (qx_gen_tac n \\ strip_tac
        \\ hol_have (MEM n ds_vars ∨ MEM n (MAP Prod.fst ls)) by_ (unabbrev bc \\ fs [SUBSET_DEF])
        \\ unabbrev ys \\ unabbrev zs
        \\ hol_have (∀ l : List (mlstring × type), MAP Prod.fst (MAP (fun (v, _) => (v, THE (ALOOKUP st1.locals v))) l) = MAP Prod.fst l) by_
          (Induct \\ fs [])
        \\ Cases_on (MEM n ds_vars)
        >- (hol_have (ALOOKUP (REVERSE (MAP (fun (v, _) => (v, THE (ALOOKUP st1.locals v))) ls)) n = none) by_
              (simp_ [ALOOKUP_NONE, MAP_REVERSE] \\ fs [IN_DISJOINT] \\ metis_tac [])
          \\ hol_have (ALOOKUP (REVERSE ds1) n = ALOOKUP ds1 n) by_ (irule alookup_distinct_reverse \\ simp_ [])
          \\ hol_have (¬ALOOKUP ds1 n = none) by_ (simp_ [ALOOKUP_NONE])
          \\ simp_ [ALOOKUP_APPEND]
          \\ Cases_on (ALOOKUP ds1 n) \\ fs [])
        \\ hol_have (ALOOKUP ds1 n = none) by_ (simp_ [ALOOKUP_NONE])
        \\ hol_have (MEM n (MAP Prod.fst ls)) by_ (metis_tac [])
        \\ hol_have (ALL_DISTINCT (MAP Prod.fst (MAP (fun (v, _) => (v, THE (ALOOKUP st1.locals v))) ls))) by_
          (simp_ [MAP_MAP_o, o_DEF, LAMBDA_PROD, FST_pair] \\ fs [locals_ok])
        \\ hol_have (∃ val, ALOOKUP st1.locals n = some (some val)) by_
          (fs [MEM_MAP, EXISTS_PROD, strict_locals_ok] \\ first_x_assum drule \\ metis_tac [])
        \\ pop_mp \\ strip_tac
        \\ hol_have (ALOOKUP (MAP (fun (v, _) => (v, THE (ALOOKUP st1.locals v))) ls) n = some (some val)) by_
          (dep_rewrite [alookup_eq_mem]
          \\ fs [MEM_MAP, EXISTS_PROD])
        \\ simp_ [ALOOKUP_APPEND]
        \\ dep_rewrite [alookup_distinct_reverse]
        \\ fs [])
      \\ simp_ [] \\ unabbrev ys \\ unabbrev zs
      \\ disch_then irule \\ fs [eval_true_def])
    \\ hol_have (∀ e, no_Prev b e →
          (eval_true { st with locals := zs, heap := st1.heap } env e ↔ eval_true { st1 with locals := zs } env e)) by_
      (rpt strip_tac
      \\ hol_have (eval_exp { st with locals := zs, heap := st1.heap } =
            eval_exp { st1 with locals := zs, locals_prev := st.locals_prev, heap_prev := st.heap_prev }) by_
        (irule eval_exp_eq_ignore_clock \\ fs [state_component_equality])
      \\ simp_ [eval_true_def] \\ eq_tac
      >- (strip_tac \\ irule eval_exp_no_Prev_alt
        \\ conj_tac >- (qexists_tac (st.locals_prev) \\ qexists_tac (st.heap_prev) \\ fs [])
        \\ metis_tac [])
      \\ strip_tac
      \\ mp_tac_spec eval_exp_no_Prev [{ st1 with locals := zs }, env, e, value.BoolV True, b] mp_tac
      \\ impl_tac >- (fs [])
      \\ disch_then (qspecl_then [st.locals_prev, st.heap_prev] mp_tac)
      \\ fs [])
    \\ hol_have (∀ e, MEM e (guard :: (invs ++ MAP2 dec_assum ds_vars ds)) →
          eval_true { st1 with locals := zs } env e ∧ no_Prev b e) by_
      (hol_have (DISJOINT (LIST_TO_SET (FLAT (MAP get_vars_exp ds))) (LIST_TO_SET ds_vars)) by_
        (irule disjoint_vars_while_ds \\ metis_tac [DISJOINT_SYM])
      \\ hol_have (LENGTH ds_vals = LENGTH ds_vars) by_ (imp_res_tac LIST_REL_LENGTH \\ simp_all [LENGTH])
      \\ mp_tac_spec IMP_dec_assum [st1, env, ds, ds_vals, ds1, ds_vars] mp_tac
      \\ impl_tac >- (unabbrev ds1 \\ fs [Abbrev_def])
      \\ strip_tac
      \\ hol_have (∀ e, MEM e (MAP2 dec_assum ds_vars ds) → no_Prev b e) by_
        (rpt strip_tac \\ imp_res_tac MEM_MAP2
        \\ gvs [dec_assum, no_Prev, EVERY_MEM])
      \\ hol_have (∀ e x, e = guard ∨ MEM e invs → MEM x (get_vars_exp e) → ¬MEM x ds_vars) by_
        (rpt strip_tac
        \\ hol_have (MEM x (get_vars_stmt (statement.While guard invs ds ms body))) by_
          (gvs [get_vars_stmt]
          \\ simp_ [MEM_FLAT_FLAT, MEM_MAP] \\ metis_tac [])
        \\ fs [IN_DISJOINT] \\ metis_tac [])
      \\ hol_have (∀ e, e = guard ∨ MEM e invs → eval_true { st1 with locals := zs } env e) by_
        (rpt strip_tac \\ unabbrev zs \\ irule eval_true_drop_unused
        \\ fs [EVERY_MEM, eval_true_def, IN_DISJOINT]
        \\ metis_tac [])
      \\ hol_have (∀ e, MEM e (MAP2 dec_assum ds_vars ds) → eval_true { st1 with locals := zs } env e) by_
        (unabbrev zs \\ fs [EVERY_MEM])
      \\ qx_gen_tac e \\ strip_tac
      \\ hol_have (e = guard ∨ MEM e invs ∨ MEM e (MAP2 dec_assum ds_vars ds)) by_ (pop_mp \\ simp_ [])
      \\ conj_tac >- metis_tac []
      \\ fs [EVERY_MEM] \\ metis_tac [])
    \\ unabbrev bc
    \\ qpat_x_assum (eval_true _ _ (exp.BinOp bin_op.Imp _ _)) mp_tac
    \\ strip_tac \\ dxrule eval_true_imp
    \\ simp_ [eval_true_conj_every]
    \\ impl_tac >- (fs [EVERY_MEM] \\ metis_tac [])
    \\ fs [EVERY_MEM] \\ rpt strip_tac
    \\ metis_tac [])
  \\ simp_ []
  \\ strip_tac
  \\ rename1 (eval_stmt _ _ body st2 _)
  \\ hol_have (DISJOINT (LIST_TO_SET (MAP Prod.fst ls)) (LIST_TO_SET (MAP Prod.fst ds1))) by_
       (fs [IN_DISJOINT]
        \\ metis_tac [])
  \\ hol_have (strict_locals_ok (APPEND (MAP (fun v => (v, type.IntT)) ds_vars) ls) (ds1 ++ st1.locals)) by_
    (hol_have (DISJOINT (LIST_TO_SET (MAP Prod.fst (MAP (fun v => (v, type.IntT)) ds_vars))) (LIST_TO_SET (MAP Prod.fst ls))) by_
      (simp_ [MAP_MAP_o, o_DEF] \\ fs [IN_DISJOINT] \\ metis_tac [])
    \\ hol_have (DISJOINT (LIST_TO_SET (MAP Prod.fst ds1)) (LIST_TO_SET (MAP Prod.fst ls))) by_
      (once_rewrite_tac [DISJOINT_SYM] \\ simp_ [])
    \\ exact strict_locals_ok_split _ _ _ _ ⟨by assumption, by assumption, by assumption, by assumption⟩)
  \\ hol_have (strict_locals_ok (APPEND (MAP (fun v => (v, type.IntT)) ds_vars) ls) st2.locals) by_
    (exact eval_stmt_strict_locals_ok _ _ _ _ _ _ ⟨by assumption, by assumption, by assumption⟩)
  \\ hol_have (strict_locals_ok (APPEND (MAP (fun v => (v, type.IntT)) (MAP Prod.fst ds1)) ls) st2.locals) by_
       (simp_ []
        \\ fs [])
  \\ hol_have (∀ x, MEM x (get_vars_stmt body) → ¬MEM x ds_vars) by_
       (qx_gen_tac x
        \\ strip_tac
        \\ hol_have (MEM x (get_vars_stmt (statement.While guard invs ds ms body))) by_ (simp_ [get_vars_stmt])
        \\ fs [IN_DISJOINT]
        \\ metis_tac [])
  \\ mp_tac_spec eval_stmt_drop_locals [ds1, st1, env, body, st2, ret, ls] mp_tac
  \\ impl_tac
  >- (simp_ [IN_DISJOINT]
      \\ fs [IN_DISJOINT]
      \\ metis_tac [])
  \\ strip_tac
  \\ hol_have (∀ e x, e = guard ∨ MEM e invs ∨ MEM e ds ∨ MEM e ens → MEM x (get_vars_exp e) → ¬MEM x ds_vars) by_
       (qx_gen_tac e
        \\ qx_gen_tac x
        \\ rpt strip_tac
        \\ hol_have (MEM x (get_vars_stmt (statement.While guard invs ds ms body)) ∨ MEM x (FLAT (MAP get_vars_exp ens))) by_
             (gvs [get_vars_stmt]
              \\ simp_ [MEM_FLAT_FLAT, MEM_MAP]
              \\ metis_tac [])
        \\ fs [IN_DISJOINT]
        \\ metis_tac [])
  \\ hol_have (∀ es : List exp, (∀ e x, MEM e es → MEM x (get_vars_exp e) → ¬MEM x ds_vars) →
        EVERY (eval_true st2 env) es → EVERY (eval_true { st2 with locals := rest } env) es) by_
    (rpt strip_tac \\ fs [EVERY_MEM] \\ qx_gen_tac e \\ strip_tac
    \\ hol_have (eval_true { st2 with locals := rest } env e) by_
      (simp_ [eval_true_def] \\ first_x_assum irule \\ fs [eval_true_def, IN_DISJOINT] \\ metis_tac [])
    \\ fs [])
  \\ hol_have (LIST_REL (mod_loc rest) ms_vars while_mod_locs) by_
       (irule EVERY2_MEM_MONO_weak
        \\ qexists_tac (mod_loc st2.locals)
        \\ reverse conj_tac
        >- fs []
        \\ rpt strip_tac
        \\ hol_have (¬MEM x (MAP Prod.fst ds1)) by_
             (hol_have (MEM x mods) by_ (fs [SUBSET_DEF])
              \\ strip_tac
              \\ hol_have (IN x (INTER (LIST_TO_SET (MAP Prod.fst ds1)) (LIST_TO_SET mods))) by_
                   (simp_ [IN_INTER]
                    \\ fs [IN_DEF, LIST_TO_SET])
              \\ gvs [EXTENSION])
        \\ namedCases_on (y) ["len r"]
        \\ namedCases_on (r) ["loc ty"]
        \\ gvs [mod_loc])
  \\ hol_have (locals_ok ls rest) by_ (imp_res_tac strict_locals_ok_IMP_locals_ok)
  \\ reverse (Cases_on (ret))
  \\ fs []
  >- (qexists_tac ({ st2 with locals := rest }) \\ qexists_tac (stmt_result.Rstop s)
    \\ conj_tac
    >- (exact eval_stmt_While_unroll _ _ _ _ _ _ _ _ _ _ _ ⟨by assumption, by assumption, by simp [*]⟩)
    \\ Cases_on (s) \\ fs []
    \\ first_x_assum (qspecl_then [ens] mp_tac)
    \\ impl_tac >- metis_tac []
    \\ impl_tac >- fs []
    \\ simp_ [])
  \\ hol_have (eval_true st2 env (lex_lt (ZIP (ds, MAP exp.Var ds_vars)))) by_ (fs [decreases_check, decrease_lt])
  \\ mp_tac_spec eval_true_lex_lt [st2, env, ds, MAP exp.Var ds_vars] mp_tac
  \\ impl_tac
  >- (simp_ []
      \\ fs [])
  \\ strip_tac
  \\ hol_have (eval_decreases st2 env ds = eval_decreases { st2 with locals := rest } env ds) by_
    (simp_ [eval_decreases] \\ irule MAP_CONG
    \\ simp_ [] \\ rpt strip_tac
    \\ hol_have (∃ ds_vals', LIST_REL (fun e v => eval_exp st2 env e v) ds ds_vals') by_
      (irule MAP_CanEval_IMP \\ fs [conditions_hold_def])
    \\ qpat_x_assum (LIST_REL _ ds ds_vals) kall_tac
    \\ pop_mp \\ strip_tac
    \\ drule_all LIST_REL_MEM_IMP \\ strip_tac
    \\ hol_have (eval_exp { st2 with locals := rest } env x y) by_
      (fs [] \\ first_x_assum irule \\ simp_ [IN_DISJOINT] \\ metis_tac [])
    \\ fs []
    \\ exact IMP_evaluate_exp_num_2 _ _ _ _ _ _ y ⟨by assumption, by assumption⟩)
  \\ hol_have (eval_decreases st2 env (MAP exp.Var ds_vars) = eval_decreases st1 env ds) by_
    (hol_have (∀ n, n < LENGTH ds → evaluate_exp_num st2 env (exp.Var (EL n ds_vars)) = evaluate_exp_num st1 env (EL n ds)) by_
      (rpt strip_tac \\ imp_res_tac LIST_REL_LENGTH
      \\ fs [LIST_REL_EL_EQN]
      \\ hol_have (MEM (EL n ds_vars) ds_vars) by_ (simp_ [MEM_EL] \\ qexists_tac (n) \\ fs [])
      \\ hol_have (¬assigned_in body (EL n ds_vars)) by_ (fs [SUBSET_DEF, IN_DISJOINT] \\ metis_tac [])
      \\ hol_have (eval_exp st2 env (exp.Var (EL n ds_vars)) (EL n ds_vals)) by_
        (irule eval_exp_Var
        \\ mp_tac_spec assigned_in_thm [{ st1 with locals := ds1 ++ st1.locals }, env, body, st2, stmt_result.Rcont] mp_tac
        \\ impl_tac >- fs []
        \\ disch_then (qspecl_then [EL n ds_vars] mp_tac)
        \\ impl_tac >- fs [] \\ simp_ []
        \\ unabbrev ds1 \\ strip_tac
        \\ exact Eq.trans (by assumption) (alookup_zip_lemma_el _ _ _ _ ⟨by assumption, by simp_all [LENGTH], by assumption⟩))
      \\ hol_have (eval_exp st1 env (EL n ds) (EL n ds_vals)) by_ (first_x_assum irule \\ fs [])
      \\ exact IMP_evaluate_exp_num_2 _ _ _ _ _ _ (EL n ds_vals) ⟨by assumption, by assumption⟩)
    \\ simp_ [eval_decreases]
    \\ refine List.ext_getElem (by simp_all [LENGTH]) (fun n h1 h2 => ?_)
    \\ hol_have (n < LENGTH ds_vars) by_ (simp_all [LENGTH])
    \\ hol_have (n < LENGTH ds) by_ (simp_all [LENGTH])
    \\ first_x_assum (qspecl_then [n] mp_tac)
    \\ hol_have (EL n ds_vars = ds_vars[n]) by_ (exact Hol4Facts.EL_getElem _ _ (by assumption))
    \\ hol_have (EL n ds = ds[n]) by_ (exact Hol4Facts.EL_getElem _ _ (by assumption))
    \\ fs [])
  \\ first_x_assum (qspecl_then [0, eval_decreases { st2 with locals := rest } env ds] mp_tac)
  \\ impl_tac
  >- (simp_ [eval_measure, LEX]
      \\ metis_tac [])
  \\ disch_then (qspecl_then [{ st2 with locals := rest }] mp_tac)
  \\ hol_have (valid_mod st.heap (MAP get_loc while_mod_locs) st2.heap) by_
    (exact valid_mod_trans st.heap _ st1.heap st2.heap ⟨by simp_all [state_inv], by assumption, by assumption⟩)
  \\ hol_have (EVERY (eval_true st2 env) (APPEND (APPEND invs [CanEval guard]) (MAP CanEval ds))) by_
       (fs [EVERY_MEM]
        \\ rpt strip_tac
        \\ gvs [])
  \\ hol_have (EVERY (eval_true { st2 with locals := rest } env) (APPEND (APPEND invs [CanEval guard]) (MAP CanEval ds))) by_
    (first_x_assum (qspecl_then [APPEND (APPEND invs [CanEval guard]) (MAP CanEval ds)] mp_tac)
    \\ impl_tac >- (rpt strip_tac
      \\ hol_have (∀ a : exp, MEM x (get_vars_exp (CanEval a)) → MEM x (get_vars_exp a)) by_ (simp_ [CanEval, get_vars_exp])
      \\ gvs [MEM_MAP] \\ metis_tac [])
    \\ impl_tac >- assumption
    \\ fs [])
  \\ impl_tac
  >- (fs [eval_measure, conditions_hold_def])
  \\ strip_tac
  \\ qexists_tac (st')
  \\ qexists_tac (ret)
  \\ conj_tac
  >- (exact eval_stmt_While_unroll _ _ _ _ _ _ _ _ _ _ _ ⟨by assumption, by assumption, by fs []⟩)
  \\ fs []
  \\ (exact valid_mod_trans _ _ st2.heap _ ⟨by simp_all [state_inv], by assumption, by assumption⟩))

/- HOL4: helper, `stmt_wp_sound[ArrAlloc]` -/
theorem stmt_wp_sound_ArrAlloc (b : Prop) (e j : mlstring) (pre2 : List exp) (s2 : statement) (same_type : List mlstring) (m : met → Prop)
    (arr_v : mlstring) (len_e el_e : exp) (el_ty : type) (post ens : List exp) (decs : Nat × List exp) (mods :
    List mlstring) (ls : List (mlstring × type)) :
    ¬MEM arr_v mods →
    ¬e = arr_v →
    ¬j = e →
    ¬j = arr_v →
    get_type ls (exp.Var arr_v) = Sum.inr (type.ArrT el_ty) →
    get_type ls len_e = Sum.inr type.IntT →
    get_type ls el_e = Sum.inr el_ty →
    no_Prev b len_e →
    no_Prev b el_e →
    no_Prev b (conj pre2) →
    same_type = MAP Prod.fst (FILTER (fun (l, ty) => MEM l mods ∧ ty = type.ArrT el_ty) ls) →
    stmt_wp m pre2 s2 post ens decs (arr_v :: mods) ls →
    wp_ok m pre2 s2 post ens decs (arr_v :: mods) ls →
    wp_ok m [exp.BinOp bin_op.Le (exp.Lit (dafny_ast.lit.IntL (int_of_num 0))) len_e, CanEval len_e, CanEval el_e,
      exp.SetPrev (exp.ForallHeap [] (exp.Forall (arr_v, type.ArrT el_ty) (exp.BinOp bin_op.Imp (conj (APPEND (MAP
      (fun v => exp.UnOp un_op.Not (exp.BinOp bin_op.Eq (exp.Var arr_v) (exp.Var v))) same_type) [exp.BinOp
      bin_op.Eq (exp.ArrLen (exp.Var arr_v)) (exp.Prev len_e), exp.Let [(e, exp.Prev el_e)] (exp.Forall (j,
      type.IntT) (exp.BinOp bin_op.Imp (conj [exp.BinOp bin_op.Le (exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
      (exp.Var j), exp.BinOp bin_op.Lt (exp.Var j) (exp.ArrLen (exp.Var arr_v))]) (exp.BinOp bin_op.Eq (exp.ArrSel
      (exp.Var arr_v) (exp.Var j)) (exp.Var e))))])) (conj pre2))))] (statement.Then (statement.Assign
      [(lhs_exp.VarLhs arr_v, rhs_exp.ArrAlloc len_e el_e el_ty)]) s2) post ens decs mods ls := by
  hol4 ⟨⟩ (unfold wp_ok
  \\ rpt strip_tac
  \\ gvs [conditions_hold_def]
  \\ qpat_x_assum (eval_true st env (exp.SetPrev _)) assume_tac
  \\ dxrule eval_true_SetPrev
  \\ strip_tac
  \\ dxrule eval_true_ForallHeap_NIL
  \\ simp_ []
  \\ strip_tac
  \\ qpat_x_assum (eval_true st env (CanEval len_e)) assume_tac
  \\ dxrule eval_true_CanEval
  \\ strip_tac
  \\ drule_all eval_exp_get_type
  \\ strip_tac
  \\ rename1 (eval_exp st env len_e len_val)
  \\ qpat_x_assum (eval_true st env (CanEval el_e)) assume_tac
  \\ dxrule eval_true_CanEval
  \\ strip_tac
  \\ rename1 (eval_exp st env el_e v)
  \\ qpat_x_assum (IN len_val _) mp_tac
  \\ simp_ [all_values_def, GSPEC]
  \\ rpt strip_tac
  \\ gvs []
  \\ hol_have (∃ len : Nat, x = int_of_num len) by_
       (drule eval_true_le_0
        \\ strip_tac
        \\ mp_tac_spec eval_exp_11 [st, env, len_e, value.IntV x, value.IntV (int_of_num n)] mp_tac
        \\ simp_ []
        \\ strip_tac
        \\ qexists_tac (n)
        \\ simp_ [])
  \\ gvs []
  \\ qabbrev_tac new_heap = (APPEND st.heap [heap_value.HArr (REPLICATE len v) el_ty])
  \\ qabbrev_tac arr_loc = (value.ArrV len (LENGTH st.heap) el_ty)
  \\ hol_have (IS_SOME (ALOOKUP st.locals arr_v)) by_
       (qpat_x_assum (get_type ls (exp.Var arr_v) = _) mp_tac
        \\ simp_ [get_type_def, AllCaseEqs]
        \\ strip_tac
        \\ imp_res_tac ALOOKUP_MEM
        \\ qpat_x_assum (locals_ok ls st.locals) mp_tac
        \\ simp_ [locals_ok_def]
        \\ strip_tac
        \\ first_x_assum drule
        \\ strip_tac
        \\ fs [])
  \\ hol_have (∀ v0, value_inv st.heap v0 → value_inv new_heap v0) by_
       (rpt strip_tac
        \\ unabbrev new_heap
        \\ fs [value_inv_def, oEL_THM]
        \\ rpt strip_tac
        \\ res_tac
        \\ gvs []
        \\ simp_ [EL_APPEND1])
  \\ hol_have (locals_inv new_heap st.locals) by_
       (fs [state_inv_def]
        \\ qpat_x_assum (locals_inv st.heap st.locals) mp_tac
        \\ simp_ [locals_inv_def]
        \\ rw_ [EVERY_MEM]
        \\ first_x_assum drule_all
        \\ simp_ []
        \\ strip_tac
        \\ qpat_x_assum (∀ v0 : value, value_inv _ v0 → _) irule
        \\ simp_ [])
  \\ hol_have (value_has_type el_ty v) by_
       (rewrite_tac [value_has_type_eq_all_values]
        \\ mp_tac_spec eval_exp_get_type [env, ls, el_e, el_ty, v, st] mp_tac
        \\ impl_tac
        >- (simp_ [])
        \\ simp_ [])
  \\ hol_have (value_inv st.heap v) by_
       (hol_have (can_get_type el_e) by_ (imp_res_tac get_type_inr_can_get_type)
        \\ drule_all eval_exp_value_inv
        \\ simp_ [])
  \\ hol_have (heap_inv new_heap) by_
       (fs [state_inv_def]
        \\ qpat_x_assum (heap_inv st.heap) mp_tac
        \\ unabbrev new_heap
        \\ simp_ [heap_inv_def]
        \\ rewrite_tac [GSYM SNOC_APPEND, oEL_SNOC]
        \\ rewrite_tac [SNOC_APPEND]
        \\ strip_tac
        \\ rpt gen_tac
        \\ strip_tac
        >- (rpt gen_tac
            \\ strip_tac
            \\ conj_tac
            >- (first_x_assum irule
                \\ res_tac)
            \\ res_tac)
        \\ gvs []
        \\ simp_ [oEL_THM]
        \\ rpt strip_tac
        \\ gvs []
        \\ hol_have (MEM (EL i (REPLICATE len v)) (REPLICATE len v)) by_
             (irule EL_MEM
              \\ simp_ [REPLICATE])
        \\ drule MEM_REPLICATE_IMP
        \\ strip_tac
        \\ gvs [])
  \\ hol_have (value_inv new_heap arr_loc) by_
       (unabbrev new_heap
        \\ unabbrev arr_loc
        \\ simp_ [value_inv_def, oEL_THM, EL_APPEND2])
  \\ qpat_x_assum (∀ v0 : value, value_inv _ v0 → value_inv new_heap v0) kall_tac
  \\ mp_tac_spec is_some_alookup_update_local_aux [new_heap, arr_loc, st.locals, arr_v] mp_tac
  \\ impl_tac
  >- (simp_ [])
  \\ strip_tac
  \\ hol_have (valid_mod st.heap [] new_heap) by_
       (unabbrev new_heap
        \\ simp_ [valid_mod_def, oEL_THM]
        \\ conj_tac
        >- (rpt strip_tac
            >- (decide_tac)
            \\ simp_ [EL_APPEND1])
        \\ rpt strip_tac
        \\ qexists_tac (arr)
        \\ gvs [EL_APPEND1]
        \\ decide_tac)
  \\ first_x_assum drule
  \\ strip_tac
  \\ dxrule eval_true_Forall_IMP
  \\ disch_then (qspecl_then [arr_loc] mp_tac)
  \\ impl_tac
  >- (unabbrev arr_loc
      \\ simp_ [all_values_def, GSPEC])
  \\ simp_ []
  \\ qmatch_goalsub_abbrev_tac (eval_true s3 _ _)
  \\ strip_tac
  \\ hol_have (eval_true s3 env (conj pre2)) by_
    (dxrule eval_true_imp \\ disch_then irule
     \\ rewrite_tac [eval_true_conj_every, EVERY_APPEND, EVERY_DEF]
     \\ conj_tac
     >- (simp_ [EVERY_MEM, MEM_MAP, PULL_EXISTS, FORALL_PROD]
       \\ rpt strip_tac \\ fs [Aux.FILTER_eq, List.mem_filter]
       \\ unabbrev s3
       \\ simp_ [eval_true_def, eval_exp_def, evaluate_exp_def, read_local_def, do_sc_def, AllCaseEqs, PULL_EXISTS]
       \\ simp_ [state_component_equality, do_uop_def, AllCaseEqs, do_bop_def]
       \\ Cases_on (arr_v = x) >- (gvs [])
       \\ simp_ [DNF_ss]
       \\ hol_have (∃ y, MEM y mod_locs ∧ mod_loc st.locals x y) by_
         (irule LIST_REL_MEM_IMP \\ qexists_tac (mods) \\ simp_ [])
       \\ namedCases_on (y) ["n p"] \\ namedCases_on (p) ["l t"] \\ fs [mod_loc_def]
       \\ qpat_x_assum (locals_ok ls st.locals) mp_tac
       \\ simp_ [locals_ok_def] \\ strip_tac
       \\ first_x_assum (qspecl_then [x, type.ArrT el_ty] mp_tac)
       \\ impl_tac >- (gvs [])
       \\ simp_ [all_values_def, GSPEC]
       \\ rpt strip_tac \\ gvs [value_same_type_def]
       \\ mp_tac_spec read_local_value_inv [st, x, value.ArrV n l t] mp_tac
       \\ impl_tac >- (simp_ [read_local_def])
       \\ simp_ [value_inv_def, oEL_THM] \\ strip_tac
       \\ qexists_tac (st.clock) \\ qexists_tac (st.clock)
       \\ qexists_tac ({ st with locals := (arr_v, some (value.ArrV len (LENGTH st.heap) t)) :: st.locals, heap := APPEND st.heap [heap_value.HArr (REPLICATE len v) t], locals_prev := st.locals, heap_prev := st.heap })
       \\ simp_ [] \\ strip_tac \\ gvs [])
     \\ conj_tac
     >- (irule eval_true_dfy_eq
       \\ qexists_tac (value.IntV (int_of_num len))
       \\ conj_tac
       >- (unabbrev s3 \\ unabbrev arr_loc
         \\ simp_ [eval_exp_def, evaluate_exp_def, read_local_def, get_array_len_def, ALOOKUP_def]
         \\ simp_ [state_component_equality])
       \\ unabbrev s3 \\ simp_ [eval_exp_Prev]
       \\ irule eval_exp_no_Prev_alt
       \\ reverse conj_tac >- (metis_tac [])
       \\ qexists_tac (st.locals_prev) \\ qexists_tac (st.heap_prev)
       \\ qpat_x_assum (eval_exp st env len_e _) mp_tac
       \\ match_mp_tac EQ_IMPLIES
       \\ gvs [state_component_equality])
     \\ simp_ []
     \\ rewrite_tac [eval_true_def]
     \\ irule IMP_eval_exp_Let1
     \\ rewrite_tac [GSYM eval_true_def]
     \\ qexists_tac (v)
     \\ conj_tac
     >- (unabbrev s3 \\ simp_ [eval_exp_Prev]
       \\ irule eval_exp_no_Prev_alt
       \\ reverse conj_tac >- (metis_tac [])
       \\ qexists_tac (st.locals_prev) \\ qexists_tac (st.heap_prev)
       \\ qpat_x_assum (eval_exp st env el_e v) mp_tac
       \\ match_mp_tac EQ_IMPLIES
       \\ gvs [state_component_equality])
     \\ irule eval_true_Forall
     >- (qx_gen_tac i
       \\ irule IMP_eval_true_imp
       \\ qexists_tac ((0 ≤ i) ∧ (i < int_of_num len))
       \\ reverse conj_tac
       >- (rpt strip_tac
         \\ irule eval_true_dfy_eq
         \\ hol_have (∃ n : Nat, i = int_of_num n) by_ (qexists_tac (i.toNat) \\ simp_ [int_of_num] \\ omega)
         \\ gvs []
         \\ hol_have (n < len) by_ (gvs [int_of_num])
         \\ qexists_tac (v)
         \\ unabbrev s3
         \\ reverse conj_tac
         >- (fs [eval_exp_def, evaluate_exp_def, do_sc_def, read_local_def, do_bop_def]
           \\ simp_ [state_component_equality])
         \\ irule eval_exp_ArrSel
         \\ qexists_tac (len) \\ qexists_tac (LENGTH st.heap) \\ qexists_tac (el_ty)
         \\ unabbrev new_heap \\ unabbrev arr_loc
         \\ conj_tac >- (gvs [mod_loc_def, ALOOKUP_def])
         \\ qexists_tac (n)
         \\ conj_tac >- (simp_ [eval_exp_def, evaluate_exp_def, read_local_def, ALOOKUP_def, state_component_equality])
         \\ qexists_tac (REPLICATE len v)
         \\ simp_ [oEL_THM, EL_APPEND2]
         \\ hol_have (MEM (EL n (REPLICATE len v)) (REPLICATE len v)) by_ (irule EL_MEM \\ simp_ [REPLICATE])
         \\ drule MEM_REPLICATE_IMP \\ strip_tac \\ gvs [REPLICATE])
       \\ irule eval_exp_conj_unroll \\ simp_ [conj_def]
       \\ unabbrev s3 \\ unabbrev arr_loc
       \\ fs [eval_exp_def, evaluate_exp_def, do_sc_def, read_local_def, do_bop_def, get_array_len_def]
       \\ gvs [state_component_equality])
     \\ simp_ [no_ticks_def, conj_def])
  \\ qpat_x_assum (eval_true _ _ (exp.BinOp bin_op.Imp _ _)) kall_tac
  \\ qabbrev_tac s4 = ({ st with locals := ys, heap := new_heap })
  \\ hol_have (eval_true s4 env (conj pre2)) by_
    (mp_tac_spec eval_exp_no_Prev [s3, env, conj pre2, value.BoolV True, b] mp_tac
     \\ impl_tac >- (fs [eval_true_def])
     \\ disch_then (qspecl_then [st.locals_prev, st.heap_prev] mp_tac)
     \\ unabbrev s3 \\ unabbrev s4 \\ simp_ [eval_true_def]
     \\ mp_tac_spec eval_exp_freevars [conj pre2, (arr_v, some arr_loc) :: st.locals, ys, { st with heap := new_heap }, env, value.BoolV True] mp_tac
     \\ impl_tac >- (simp_ [])
     \\ simp_ [])
  \\ hol_have (eval_measure s4 env (wrap_old decs) = eval_measure st env (wrap_old decs)) by_
       (Cases_on decs
        \\ gvs [eval_measure_def, wrap_old_def]
        \\ irule eval_decreases_old_eq
        \\ unabbrev s4
        \\ simp_ [])
  \\ first_x_assum (qspecl_then [s4, env, (len, LENGTH st.heap, el_ty) :: mod_locs] mp_tac)
  \\ impl_tac
  >- (conj_tac
      >- (metis_tac [])
      \\ conj_tac
      >- (unabbrev s4
          \\ fs [state_inv_def])
      \\ unabbrev s4
      \\ fs [eval_true_conj_every, conditions_hold_def]
      \\ conj_tac
      >- (conj_tac
          >- (unabbrev arr_loc
              \\ gvs [mod_loc_def])
          \\ irule EVERY2_MEM_MONO_weak
          \\ qexists_tac (mod_loc st.locals)
          \\ simp_ [FORALL_PROD]
          \\ rpt strip_tac
          \\ fs [mod_loc_def]
          \\ rw_ []
          \\ gvs [])
      \\ fs [locals_ok_def]
      \\ rpt strip_tac
      \\ Cases_on (arr_v = n)
      >- (qpat_x_assum (get_type ls (exp.Var _) = Sum.inr (type.ArrT _)) mp_tac
          \\ gvs [get_type_def, AllCaseEqs]
          \\ imp_res_tac MEM_ALOOKUP
          \\ unabbrev arr_loc
          \\ gvs [all_values_def, GSPEC])
      \\ simp_ []
      \\ first_x_assum drule
      \\ simp_ [])
  \\ strip_tac
  \\ qexists_tac (st')
  \\ qexists_tac (ret)
  \\ conj_tac
  >- (irule eval_stmt_Then_both
      \\ qexists_tac (s4)
      \\ simp_ []
      \\ unabbrev s4
      \\ unabbrev new_heap
      \\ unabbrev arr_loc
      \\ irule eval_stmt_ArrAlloc
      \\ simp_ [])
  \\ unabbrev s4
  \\ gvs [LIST_REL_def, get_loc_def]
  \\ qpat_x_assum (valid_mod new_heap _ _) mp_tac
  \\ simp_ [valid_mod_def]
  \\ rw_ []
  \\ conj_tac
  >- (rpt strip_tac
      \\ hol_have (loc < LENGTH st.heap) by_ (fs [oEL_THM])
      \\ first_x_assum irule
      \\ fs [oEL_THM, EL_APPEND1]
      \\ TRY decide_tac)
  \\ rpt strip_tac
  \\ first_x_assum irule
  \\ fs [oEL_THM, EL_APPEND1]
  \\ TRY decide_tac)

/- HOL4: ∀xs ys zs ts.
    dest_Vars (MAP SND (FILTER (λ(v,a). MEM v ts) (ZIP (xs,ys)))) = INR zs ∧ MEM p ts ∧ MEM p xs ∧ LENGTH xs = LENGTH ys ⇒
    ∃i v. i < LENGTH xs ∧ ys❲i❳ = Var v ∧ MEM v zs ∧ xs❲i❳ = p -/
theorem dest_Vars_MAP_FILTER_lemma {α : Type} [Nonempty α] (p : α) (xs : List α) (ys : List exp) (zs : List mlstring) (ts : List α) :
    dest_Vars (MAP Prod.snd (FILTER (fun (v, _) => MEM v ts) (ZIP (xs, ys)))) = Sum.inr zs ∧
        MEM p ts ∧ MEM p xs ∧ LENGTH xs = LENGTH ys →
      ∃ i v, i < LENGTH xs ∧ EL i ys = exp.Var v ∧ MEM v zs ∧ EL i xs = p := by
  hol4 ⟨xs ys zs ts⟩ (Induct
  \\ rw_ [quantHeuristics.LIST_LENGTH_COMPARE_SUC]
  \\ gvs [dest_Vars_def, result_mmap_def, oneline bind_def, AllCaseEqs, oneline dest_Var_def]
  >- (qexists_tac (0)
      \\ simp_ [])
  \\ every_case_tac
  \\ gvs [AllCaseEqs, result_mmap_def, oneline bind_def]
  \\ first_x_assum drule
  \\ simp_ []
  \\ rw_ []
  \\ qexists_tac (i+1)
  \\ simp_ [])

/- HOL4: value_inv heap val ⇒ value_inv (SNOC hv heap) val -/
theorem value_inv_pres_snoc (heap : List heap_value) (val : value) (hv : heap_value) :
    value_inv heap val → value_inv (SNOC hv heap) val := by
  hol4 ⟨⟩ (simp_ [value_inv_def]
  \\ rpt strip_tac
  \\ gvs []
  \\ (rename1 (HArr arr _))
  \\ qexists_tac (arr)
  \\ gvs [oEL_EQ_EL, EL_SNOC, EL_APPEND1])

/- HOL4: alloc_array st1 len init t = SOME (st2,arr) ∧ value_inv st1.heap val ⇒ value_inv st2.heap val -/
theorem alloc_array_value_inv_pres (st1 : state) (len : value) (init : value) (t : type) (st2 : state) (arr : value) (val : value) :
    alloc_array st1 len init t = some (st2, arr) ∧ value_inv (state.heap st1) val → value_inv (state.heap st2) val := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [alloc_array_def, AllCaseEqs]
  \\ drule value_inv_pres_snoc
  \\ simp_ [])

/- HOL4: evaluate_rhs_exp st1 env rhs = (st2,r) ∧ value_inv st1.heap val ⇒ value_inv st2.heap val -/
theorem evaluate_rhs_exp_value_inv_pres (st1 : state) (env : sem_env) (rhs : rhs_exp) (st2 : state) (r : exp_result value) (val : value) :
    evaluate_rhs_exp st1 env rhs = (st2, r) ∧ value_inv (state.heap st1) val → value_inv (state.heap st2) val := by
  hol4 ⟨⟩ (Cases_on rhs
  \\ rpt strip_tac
  >~ [(ExpRhs)]
  >- (gvs [evaluate_rhs_exp_def]
      \\ (drule evaluate_exp_with_clock
          \\ disch_then assume_tac)
      \\ gvs [])
  >~ [(ArrAlloc)]
  >- (gvs [evaluate_rhs_exp_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ drule alloc_array_value_inv_pres
      \\ simp_ []))

/- HOL4: update_local st1 m rhs = SOME st2 ⇒ st2.heap = st1.heap -/
theorem update_local_heap_eq (st1 : state) (m : mlstring) (rhs : value) (st2 : state) :
    update_local st1 m rhs = some st2 → state.heap st2 = state.heap st1 := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [update_local_def, AllCaseEqs])

/- HOL4: assign_value st1 env lhs rhs = (st2,r) ∧ value_inv st1.heap val ⇒ value_inv st2.heap val -/
theorem assign_value_value_inv_pres (st1 : state) (env : sem_env) (lhs : lhs_exp) (rhs : value) (st2 : state) (r : stmt_result) (val : value) :
    assign_value st1 env lhs rhs = (st2, r) ∧ value_inv (state.heap st1) val → value_inv (state.heap st2) val := by
  hol4 ⟨⟩ (Cases_on lhs
  \\ rpt strip_tac
  >~ [(VarLhs)]
  >- (gvs [assign_value_def, AllCaseEqs]
      \\ drule update_local_heap_eq
      \\ simp_ [])
  >~ [(ArrSelLhs)]
  >- (gvs [assign_value_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ drule update_array_value_inv_pres
      \\ simp_ []))

/- HOL4: ∀st1 env lhss rhss. assign_values st1 env lhss rhss = (st2,r) ∧ value_inv st1.heap val ⇒ value_inv st2.heap val -/
theorem assign_values_value_inv_pres (st2 : state) (r : stmt_result) (val : value) (st1 : state) (env : sem_env) (lhss : List lhs_exp) (rhss : List value) :
    assign_values st1 env lhss rhss = (st2, r) ∧ value_inv (state.heap st1) val → value_inv (state.heap st2) val := by
  hol4 ⟨st1 env lhss rhss⟩ (recInduct assign_values_ind
  \\ rpt strip_tac
  \\ gvs [assign_values_def, AllCaseEqs]
  \\ drule assign_value_value_inv_pres
  \\ simp_ [])

/- HOL4: ∀rhss st1 env st2 r val. evaluate_rhs_exps st1 env rhss = (st2,r) ∧ value_inv st1.heap val ⇒ value_inv st2.heap val -/
theorem evaluate_rhs_exps_value_inv_pres (rhss : List rhs_exp) (st1 : state) (env : sem_env) (st2 : state) (r : exp_result (List value)) (val : value) :
    evaluate_rhs_exps st1 env rhss = (st2, r) ∧ value_inv (state.heap st1) val → value_inv (state.heap st2) val := by
  hol4 ⟨rhss st1 env st2 r val⟩ (Induct
  >- (simp_ [evaluate_rhs_exps_def])
  \\ rpt strip_tac
  \\ gvs [evaluate_rhs_exps_def, AllCaseEqs]
  \\ drule_all evaluate_rhs_exp_value_inv_pres
  \\ strip_tac
  \\ gvs []
  \\ first_x_assum drule_all
  \\ simp_ [])

/- HOL4: set_up_call st in_ns in_vs outs = SOME st₁ ⇒ st₁.heap = st.heap -/
theorem set_up_call_heap_eq (st : state) (in_ns : List mlstring) (in_vs : List value) (outs : List mlstring) (st₁ : state) :
    set_up_call st in_ns in_vs outs = some st₁ → state.heap st₁ = state.heap st := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [set_up_call_def, AllCaseEqs])

/- HOL4: ∀st1 env body st2 r val. evaluate_stmt st1 env body = (st2,r) ∧ value_inv st1.heap val ⇒ value_inv st2.heap val -/
theorem evaluate_stmt_value_inv_pres (st1 : state) (env : sem_env) (body : statement) (st2 : state) (r : stmt_result) (val : value) :
    evaluate_stmt st1 env body = (st2, r) ∧ value_inv (state.heap st1) val → value_inv (state.heap st2) val := by
  hol4 ⟨st1 env body st2 r val⟩ (recInduct evaluate_stmt_ind
  \\ rpt strip_tac
  >~ [(Skip)]
  >- (gvs [evaluate_stmt_def])
  >~ [(Assert)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [])
  >~ [(Then)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs]
      \\ metis_tac [])
  >~ [(statement.If tst thn els)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ namedCases_on (evaluate_exp st₀ env tst) ["s₁ r₁"]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ reverse (Cases_on r₁)
      >- (strip_tac
          \\ gvs [])
      \\ gvs []
      \\ CASE_TAC
      \\ strip_tac
      \\ gvs []
      \\ first_x_assum drule
      \\ disch_then drule
      \\ simp_ [])
  >~ [(statement.Dec lcl scope)]
  >- (namedCases_on (lcl) ["n ty"]
      \\ gvs [evaluate_stmt_def]
      \\ namedCases_on (evaluate_stmt (declare_local st₀ n) env scope) ["s₁ r₁"]
      \\ gvs [declare_local_def]
      \\ drule evaluate_stmt_locals
      \\ strip_tac
      \\ gvs []
      \\ gvs [pop_locals_def, safe_drop_def]
      \\ namedCases_on (s₁.locals) ["", "local' locals"]
      \\ gvs []
      \\ metis_tac [])
  >~ [(Assign)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs]
      \\ drule_all evaluate_rhs_exps_value_inv_pres
      \\ strip_tac
      \\ TRY (drule_all assign_values_value_inv_pres)
      \\ simp_ [])
  >~ [(While)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ CASE_TAC
      \\ rfs []
      \\ (with_thm evaluate_exp_with_clock dxrule
          \\ disch_then assume_tac)
      \\ reverse CASE_TAC
      >- (strip_tac
          \\ gvs [dec_clock_def])
      \\ CASE_TAC
      >- (strip_tac
          \\ gvs [dec_clock_def])
      \\ reverse CASE_TAC
      >- (strip_tac
          \\ gvs [dec_clock_def])
      \\ CASE_TAC
      \\ reverse CASE_TAC
      \\ rfs []
      \\ strip_tac
      \\ gvs [dec_clock_def])
  >~ [(Print)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [])
  >~ [(statement.MetCall lhss name args)]
  >- (qpat_x_assum (evaluate_stmt _ _ _ = _) mp_tac
      \\ simp_ [evaluate_stmt_def]
      \\ CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ reverse CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ namedCases_on (evaluate_exps st₀ env args) ["s₁ r₁"]
      \\ (with_thm evaluate_exp_with_clock dxrule
          \\ disch_then assume_tac)
      \\ reverse (Cases_on r₁)
      >- (strip_tac
          \\ gvs [])
      \\ gvs []
      \\ CASE_TAC
      >- (strip_tac
          \\ gvs [])
      \\ imp_res_tac set_up_call_heap_eq
      \\ CASE_TAC
      >- (strip_tac
          \\ gvs [restore_caller_def])
      \\ first_x_assum drule
      \\ simp_ []
      \\ strip_tac
      \\ CASE_TAC
      \\ first_x_assum drule
      \\ (rename1 (evaluate_stmt _ _ _ = (s₃, r₃)))
      \\ gvs [dec_clock_def]
      \\ strip_tac
      \\ gvs [AllCaseEqs, restore_caller_def]
      \\ TRY (drule assign_values_value_inv_pres)
      \\ simp_ [])
  >~ [(Return)]
  >- (gvs [evaluate_stmt_def]))

/- HOL4: eval_stmt st1 env body st2 r ∧ value_inv st1.heap val ⇒ value_inv st2.heap val -/
theorem eval_stmt_value_inv_pres (st1 : state) (env : sem_env) (body : statement) (st2 : state) (r : stmt_result) (val : value) :
    eval_stmt st1 env body st2 r ∧ value_inv (state.heap st1) val → value_inv (state.heap st2) val := by
  hol4 ⟨⟩ (simp_ [eval_stmt_def]
  \\ rpt strip_tac
  \\ drule evaluate_stmt_value_inv_pres
  \\ simp_ [])

/- HOL4: ∀y. no_Old F (replace_OldHeap y) ⇒ no_Old T (replace_OldHeap y) -/
theorem no_Old_replace_OldHeap (y : exp) :
    no_Old False (replace_OldHeap y) → no_Old True (replace_OldHeap y) := by
  hol4 ⟨y⟩ (recInduct replace_OldHeap_ind
  \\ rw_ [replace_OldHeap_def, no_Old_def, EVERY_MEM, MEM_MAP]
  >- metis_tac []
  >- (gvs [PULL_EXISTS, FORALL_PROD]
      \\ pairarg_tac
      \\ gvs []
      \\ metis_tac [])
  >- metis_tac [])

/- HOL4: conj (MAP replace_OldHeap xs) = replace_OldHeap (conj xs) -/
theorem conj_replace_OldHeap (xs : List exp) : conj (MAP replace_OldHeap xs) = replace_OldHeap (conj xs) := by
  hol4 ⟨⟩ (Induct_on xs
  \\ fs [replace_OldHeap_def, conj_def]
  \\ Cases_on xs
  \\ fs [replace_OldHeap_def, conj_def])

/- HOL4: (∀x. SND (f x) = SND (g x)) ⇒ eval_forall s f = eval_forall s g -/
theorem IMP_eval_forall_eq {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f : α → β × exp_result value) (g : α → γ × exp_result value) (s : α → Prop) :
    (∀ (x : α), Prod.snd (f x) = Prod.snd (g x)) → eval_forall s f = eval_forall s g := by
  hol4 ⟨⟩ (fs [eval_forall_def, FUN_EQ_THM])

/- HOL4: helper -/
theorem replace_OldHeap_Let (binds : List (mlstring × exp)) (body : exp) :
    replace_OldHeap (exp.Let binds body) = exp.Let (MAP (fun x => (x.1, replace_OldHeap x.2)) binds) (replace_OldHeap body) := by
  rw [replace_OldHeap] <;> rfl

/- HOL4: (∀st env e st' r h hp.
     no_Prev F e ∧ no_Old T e ∧ st.heap = h ∧ st.heap_old = hp ∧ evaluate_exp st env e = (st',r) ⇒
     evaluate_exp (st with heap_prev := hp) env (replace_OldHeap e) = (st' with heap_prev := hp,r)) ∧
  ∀st env es st' r h hp.
    EVERY (no_Prev F) es ∧ EVERY (no_Old T) es ∧ st.heap = h ∧ st.heap_old = hp ∧ evaluate_exps st env es = (st',r) ⇒
    evaluate_exps (st with heap_prev := hp) env (MAP replace_OldHeap es) = (st' with heap_prev := hp,r) -/
theorem evaluate_exp_replace_OldHeap :
    (∀ (st : state) (env : sem_env) (e : exp) (st' : state) (r : exp_result value) (h hp : List heap_value),
        no_Prev False e ∧ no_Old True e ∧ state.heap st = h ∧ state.heap_old st = hp ∧ evaluate_exp st env e = (st', r) →
          evaluate_exp { st with heap_prev := hp } env (replace_OldHeap e) = ({ st' with heap_prev := hp }, r)) ∧
      ∀ (st : state) (env : sem_env) (es : List exp) (st' : state) (r : exp_result (List value)) (h hp : List heap_value),
        EVERY (no_Prev False) es ∧
            EVERY (no_Old True) es ∧ state.heap st = h ∧ state.heap_old st = hp ∧ evaluate_exps st env es = (st', r) →
          evaluate_exps { st with heap_prev := hp } env (MAP replace_OldHeap es) = ({ st' with heap_prev := hp }, r) := by
  hol4 ⟨⟩ (recInduct evaluate_exp_ind
  \\ rpt conj_tac
  \\ rpt gen_tac
  \\ rpt strip_tac
  >~ [(exp.Lit l)]
  >- gvs [evaluate_exp_def, replace_OldHeap_def, state_component_equality]
  >~ [(exp.Var vn)]
  >- gvs [evaluate_exp_def, replace_OldHeap_def, state_component_equality, AllCaseEqs]
  >~ [(exp.Exp_If e1 e2 e3)]
  >- (gvs [evaluate_exp_def, replace_OldHeap_def, AllCaseEqs, no_Prev_def, no_Old_def, oneline do_cond_def]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [])
  >~ [(exp.UnOp uop e)]
  >- gvs [evaluate_exp_def, replace_OldHeap_def, AllCaseEqs, no_Prev_def, no_Old_def]
  >~ [(exp.BinOp _ _ _)]
  >- (gvs [evaluate_exp_def, replace_OldHeap_def, AllCaseEqs, no_Prev_def, no_Old_def]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [])
  >~ [(exp.ArrLen e)]
  >- gvs [evaluate_exp_def, replace_OldHeap_def, AllCaseEqs, no_Prev_def, no_Old_def]
  >~ [(exp.ArrSel _ _)]
  >- (gvs [evaluate_exp_def, replace_OldHeap_def, AllCaseEqs, no_Prev_def, no_Old_def]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [index_array_def])
  >~ [(exp.FunCall name es)]
  >- (gvs [replace_OldHeap_def, no_Prev_def, no_Old_def, evaluate_exp_def]
      \\ gvs [AllCaseEqs]
      \\ gvs [set_up_call_def, restore_caller_def, dec_clock_def, AllCaseEqs])
  >~ [(exp.Forall (vn, vt) e)]
  >- (gvs [replace_OldHeap_def, no_Prev_def, no_Old_def, evaluate_exp_def]
   \\ gvs [AllCaseEqs, AllCaseEqs, push_local_def]
   \\ irule IMP_eval_forall_eq
   \\ fs []
   \\ rw_ []
   \\ Cases_on (evaluate_exp ({ st' with locals := (vn, some x) :: st'.locals } : state) env e)
   \\ fs []
   \\ last_x_assum drule
   \\ strip_tac
   \\ gvs [])
  >~ [(exp.Old e)]
  >- gvs [no_Old_def]
  >~ [(exp.OldHeap e)]
  >- (gvs [replace_OldHeap_def, evaluate_exp_def, AllCaseEqs]
      \\ gvs [no_Prev_def, no_Old_def, use_old_heap_def, use_prev_heap_def]
      \\ simp_ [unuse_prev_heap_def, unuse_old_heap_def])
  >~ [(exp.Prev e)]
  >- gvs [no_Prev_def]
  >~ [(exp.PrevHeap e)]
  >- gvs [no_Prev_def]
  >~ [(exp.SetPrev e)]
  >- gvs [no_Prev_def]
  >~ [(exp.Let vars body)]
  >- (gvs [replace_OldHeap_Let, no_Prev_def, no_Old_def, evaluate_exp_def, UNZIP_MAP]
   \\ simp_ [List.map_map, Function.comp_def]
   \\ Cases_on (ALL_DISTINCT (MAP (fun x => x.fst) vars))
   \\ gvs [List.map_map, Function.comp_def, state_component_equality]
   \\ namedCases_on (evaluate_exps st env (MAP (fun x => x.snd) vars)) ["s₁ r₁"]
   \\ first_x_assum (qspecl_then [s₁, r₁] mp_tac)
   \\ imp_res_tac evaluate_exp_with_clock
   \\ namedCases_on (r₁) ["vs", "err"]
   \\ gvs [state_component_equality]
   \\ strip_tac
   \\ first_x_assum (qspecl_then [s₁] mp_tac)
   \\ impl_tac
   >- (gvs [])
   \\ namedCases_on (evaluate_exp (push_locals s₁ (ZIP (MAP (fun x => x.fst) vars, vs))) env body) ["s₂ r₂"]
   \\ disch_then (qspecl_then [s₂, r₂] mp_tac)
   \\ gvs [push_locals_def, pop_locals_def, AllCaseEqs, state_component_equality]
   \\ strip_tac
   \\ qexists_tac ({ st' with heap_prev := st.heap_old } : state)
   \\ simp_ [])
  >~ [(exp.ForallHeap mods body)]
  >- (gvs [replace_OldHeap_def, no_Prev_def, no_Old_def, evaluate_exp_def]
   \\ namedCases_on (evaluate_exps st env mods) ["s₁ r₁"]
   \\ first_x_assum (qspecl_then [s₁, r₁] mp_tac)
   \\ imp_res_tac evaluate_exp_with_clock
   \\ namedCases_on (r₁) ["vs", "err"]
   \\ gvs [state_component_equality]
   \\ strip_tac
   \\ namedCases_on (dafny_semanticPrimitives.get_locs vs) ["", "locs"]
   \\ gvs [state_component_equality]
   \\ irule IMP_eval_forall_eq
   \\ qx_gen_tac hs
   \\ namedCases_on (evaluate_exp ({ st' with heap := hs } : state) env body) ["s₂ r₂"]
   \\ first_x_assum (qspecl_then [st', hs] mp_tac)
   \\ impl_tac
   >- (simp_ [])
   \\ disch_then (qspecl_then [s₂, r₂] mp_tac)
   \\ gvs [])
  >~ [(evaluate_exps _ _ [])]
  >- gvs [replace_OldHeap_def, evaluate_exp_def, AllCaseEqs]
  >~ [(evaluate_exps _ _ (e :: es))]
  >- (gvs [replace_OldHeap_def, evaluate_exp_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []))

/- HOL4: ∀e. no_Old T e ⇒ no_Old F (replace_OldHeap e) -/
theorem no_Old_IMP_no_Old_replace_OldHeap (e : exp) : no_Old True e → no_Old False (replace_OldHeap e) := by
  hol4 ⟨e⟩ (recInduct replace_OldHeap_ind
  \\ rw_ [replace_OldHeap_def, no_Old_def, EVERY_MEM, MEM_MAP]
  >- metis_tac []
  >- (gvs [PULL_EXISTS, FORALL_PROD]
      \\ pairarg_tac
      \\ gvs []
      \\ metis_tac [])
  >- metis_tac [])

/- HOL4: eval_exp (st with heap_old := st.heap_prev) env e res ∧ no_Prev F e ∧ no_Old T e ⇒
  eval_exp st env (replace_OldHeap e) res -/
theorem IMP_eval_exp_replace_OldHeap (st : state) (env : sem_env) (e : exp) (res : value) :
    eval_exp { st with heap_old := state.heap_prev st } env e res ∧ no_Prev False e ∧ no_Old True e →
      eval_exp st env (replace_OldHeap e) res := by
  hol4 ⟨⟩ (rw_ []
  \\ gvs [eval_exp_def]
  \\ drule evaluate_exp_replace_OldHeap
  \\ fs []
  \\ strip_tac
  \\ qexistsl_tac [ck1, ck2]
  \\ first_x_assum drule
  \\ strip_tac
  \\ drule evaluate_exp_no_old
  \\ disch_then (qspecl_then [st.heap_old, st.locals_old] mp_tac)
  \\ impl_tac
  >- (simp_ [no_Old_IMP_no_Old_replace_OldHeap])
  \\ fs [])

/- HOL4: eval_exp (st with <|heap_old := st.heap_prev; locals_prev := lp; heap_prev := hp|>) env e res ∧ no_Prev F e ∧
  no_Old T e ⇒
  eval_exp st env (replace_OldHeap e) res -/
theorem IMP_eval_exp_replace_OldHeap_lemma (st : state) (lp : List (mlstring × Option value)) (hp : List heap_value) (env : sem_env) (e : exp) (res : value) :
    eval_exp { st with heap_old := state.heap_prev st, locals_prev := lp, heap_prev := hp } env e res ∧
        no_Prev False e ∧ no_Old True e →
      eval_exp st env (replace_OldHeap e) res := by
  hol4 ⟨⟩ (rw_ []
  \\ drule_all eval_exp_no_Prev
  \\ disch_then (qspecl_then [st.locals_prev, st.heap_prev] mp_tac)
  \\ strip_tac
  \\ irule IMP_eval_exp_replace_OldHeap
  \\ simp_ []
  \\ pop_mp
  \\ match_mp_tac EQ_IMPLIES
  \\ rpt AP_THM_TAC
  \\ AP_TERM_TAC
  \\ simp_ [state_component_equality])

/- HOL4: helper -/
theorem LENGTH_LT_SHORTLEX {α : Type} [Nonempty α] (R : α → α → Prop) (l1 : List α) (l2 : List α) :
    LENGTH l1 < LENGTH l2 → SHORTLEX R l1 l2 := by
  hol4 ⟨⟩ (Cases_on l1
  \\ Cases_on l2
  \\ rw_ [SHORTLEX])

/- HOL4: helper -/
theorem ZIP_APPEND {α β : Type} [Nonempty α] [Nonempty β] (a c : List α) (b d : List β) :
    LENGTH a = LENGTH b → ZIP (APPEND a c, APPEND b d) = APPEND (ZIP (a, b)) (ZIP (c, d)) := by
  hol4 ⟨a b⟩ (Induct
  \\ Cases_on b
  \\ fs [ZIP])

/- HOL4: helper, `stmt_wp_sound[MetCall]` -/
theorem stmt_wp_sound_MetCall (b : Prop) (callee_mod_arg_vars callee_mod_params : List mlstring) (decs : Nat × List exp) (ls : List (mlstring
    × type)) (m : met → Prop) (mname : mlstring) (mspec : met_spec) (mbody : statement) (args : List exp) (ret_names
    : List mlstring) (rets : List lhs_exp) (post ens : List exp) (mods : List mlstring) :
    IN (met.Method mname mspec mbody) m ∧ LENGTH (met_spec.ins mspec) = LENGTH args ∧ LENGTH (met_spec.outs mspec)
      = LENGTH rets ∧ ALL_DISTINCT (APPEND (MAP Prod.fst (met_spec.ins mspec)) (MAP Prod.fst (met_spec.outs mspec))
      : List mlstring) ∧ ALL_DISTINCT ret_names ∧ EVERY (fun v => ¬MEM v ret_names) mods ∧ rets = MAP lhs_exp.VarLhs
      ret_names ∧ EVERY (no_Prev b) args ∧ EVERY (fun e => SUBSET (freevars e) (LIST_TO_SET (MAP Prod.fst
      (met_spec.ins mspec))) ∧ no_Old False e ∧ no_Prev b e) (met_spec.reqs mspec) ∧ EVERY (fun e => SUBSET
      (freevars e) (LIST_TO_SET (MAP Prod.fst (met_spec.ins mspec))) ∧ no_Old False e ∧ no_Prev b e)
      (met_spec.decreases mspec) ∧ EVERY (fun e => SUBSET (freevars e) (LIST_TO_SET (APPEND (MAP Prod.fst
      (met_spec.ins mspec)) (MAP Prod.fst (met_spec.outs mspec)))) ∧ no_Old True e ∧ no_Prev False e) (met_spec.ens
      mspec) ∧ EVERY (no_Prev b) post ∧ dest_Vars (met_spec.mods mspec) = Sum.inr callee_mod_params ∧ dest_Vars (MAP
      (Prod.snd : mlstring × exp → exp) (FILTER (fun (v, _) => MEM v callee_mod_params) (ZIP (MAP Prod.fst
      (met_spec.ins mspec), args)))) = Sum.inr callee_mod_arg_vars ∧ SUBSET (LIST_TO_SET callee_mod_arg_vars)
      (LIST_TO_SET mods) ∧ SUBSET (LIST_TO_SET callee_mod_params) (LIST_TO_SET (MAP Prod.fst (met_spec.ins mspec)))
      ∧ SUBSET (LIST_TO_SET ret_names) (LIST_TO_SET (MAP Prod.fst ls)) ∧ get_types ls args = Sum.inr (MAP Prod.snd
      (met_spec.ins mspec)) ∧ get_types ls (MAP exp.Var ret_names) = Sum.inr (MAP Prod.snd (met_spec.outs mspec)) →
    wp_ok m (APPEND (APPEND (exp.Let (ZIP (MAP Prod.fst (met_spec.ins mspec), args)) (conj (met_spec.reqs mspec))
      :: MAP CanEval args) (decreases_check (met_spec.rank mspec, MAP (exp.Let (ZIP (MAP Prod.fst (met_spec.ins
      mspec), args))) (met_spec.decreases mspec)) (wrap_old decs))) [exp.SetPrev (exp.ForallHeap (MAP exp.Var
      callee_mod_arg_vars) (Foralls (ZIP (ret_names, MAP Prod.snd (met_spec.outs mspec))) (exp.BinOp bin_op.Imp
      (exp.Let (ZIP (APPEND (MAP Prod.fst (met_spec.ins mspec)) (MAP Prod.fst (met_spec.outs mspec)), APPEND (MAP
      exp.Prev args) (MAP exp.Var ret_names))) (conj (MAP replace_OldHeap (met_spec.ens mspec)))) (conj post))))])
      (statement.MetCall rets mname args) post ens decs mods ls := by
  hol4 ⟨⟩ (unfold wp_ok
  \\ rpt strip_tac
  \\ rename1 (statement.MetCall rets mname args)
  \\ irule_at eval_stmt_MetCall
  \\ gvs []
  \\ qpat_x_assum (compatible_env env m) (also assume_tac mp_tac)
  \\ rewrite_tac [compatible_env_def]
  \\ strip_tac
  \\ pop_assum drule
  \\ strip_tac
  \\ gvs []
  \\ gvs [conditions_hold_def]
  \\ qpat_x_assum (EVERY (eval_true st env) (MAP CanEval args)) assume_tac
  \\ drule EVERY_eval_true_CanEval
  \\ strip_tac
  \\ first_x_assum (also assume_tac irule_at)
  \\ gvs [set_up_call_def]
  \\ simp_ [safe_zip_def]
  \\ imp_res_tac LIST_REL_LENGTH
  \\ gvs []
  \\ rewrite_tac [GSYM List.reverse_append]
  \\ qpat_abbrev_tac new_l = (REVERSE _)
  \\ qabbrev_tac st1 = ({ st with locals := new_l, locals_old := new_l, locals_prev := new_l, heap_old := st.heap, heap_prev := st.heap })
  \\ hol_have (∃ callee_mod_arg_vars_locs, LIST_REL (mod_loc st.locals) callee_mod_arg_vars callee_mod_arg_vars_locs ∧ SUBSET (LIST_TO_SET callee_mod_arg_vars_locs) (LIST_TO_SET mod_locs)) by_
       (simp_ [SUBSET_DEF, GSYM EVERY_MEM]
        \\ irule IMP_LIST_REL_EXISTS_EVERY
        \\ fs [EVERY_MEM, SUBSET_DEF]
        \\ rw_ []
        \\ strip_tac
        \\ mp_tac_spec LIST_REL_MEM_IMP [(mod_loc st.locals), mods, mod_locs, e] mp_tac
        \\ fs [EXISTS_PROD]
        \\ metis_tac [])
  \\ hol_have (∃ callee_mod_locs, LIST_REL (mod_loc st1.locals) callee_mod_params callee_mod_locs ∧ SUBSET (LIST_TO_SET callee_mod_locs) (LIST_TO_SET callee_mod_arg_vars_locs)) by_
       (simp_ [SUBSET_DEF, GSYM EVERY_MEM]
        \\ irule IMP_LIST_REL_EXISTS_EVERY
        \\ simp_ [EVERY_MEM]
        \\ unabbrev st1
        \\ simp_ []
        \\ rpt gen_tac
        \\ rename1 (MEM p _ → _)
        \\ strip_tac
        \\ hol_have (MEM p (MAP Prod.fst mspec.ins)) by_ (fs [SUBSET_DEF])
        \\ drule dest_Vars_MAP_FILTER_lemma
        \\ simp_ []
        \\ disch_then drule_all
        \\ strip_tac
        \\ rename1 (EL i args = exp.Var v)
        \\ hol_have (∃ z, mod_loc st.locals v z ∧ MEM z callee_mod_arg_vars_locs) by_
             (imp_res_tac LIST_REL_MEM_IMP
              \\ first_x_assum irule_at
              \\ fs [])
        \\ simp_ [oneline mod_loc_def]
        \\ unabbrev new_l
        \\ dep_rewrite [alookup_distinct_reverse]
        \\ conj_tac
        >- simp_ [MAP_ZIP]
        \\ simp_ [ALOOKUP_APPEND, AllCaseEqs, DNF_ss]
        \\ hol_have (ALL_DISTINCT (MAP Prod.fst (ZIP (MAP Prod.fst mspec.ins, MAP some in_vs)))) by_ (fs [MAP_ZIP, ALL_DISTINCT_APPEND])
        \\ drule alookup_eq_mem
        \\ simp_ [MEM_ZIP, PULL_EXISTS, EXISTS_PROD, DNF_ss]
        \\ strip_tac
        \\ disj2_tac
        \\ namedCases_on z ["a c"]
        \\ namedCases_on c ["c d"]
        \\ qexists_tac a
        \\ qexists_tac c
        \\ qexists_tac d
        \\ fs [MEM]
        \\ qexists_tac i
        \\ simp_ [EL_MAP]
        \\ qpat_x_assum (LIST_REL (eval_exp st env) args in_vs) mp_tac
        \\ simp_ [LIST_REL_EL_EQN]
        \\ strip_tac
        \\ first_x_assum (qspecl_then [i] mp_tac)
        \\ rw_ [eval_exp_def, evaluate_exp_def, read_local_def, AllCaseEqs]
        \\ gvs [mod_loc_def])
  \\ hol_have (∀ n, MEM n (MAP Prod.fst mspec.ins) → ∃ v, ALOOKUP new_l n = some (some v) ∧ ALOOKUP (ZIP (MAP Prod.fst mspec.ins, in_vs)) n = some v) by_
       (rpt strip_tac
        \\ hol_have (∃ v, ALOOKUP (ZIP (MAP Prod.fst mspec.ins, in_vs)) n = some v) by_
             (Cases_on (ALOOKUP (ZIP (MAP Prod.fst mspec.ins, in_vs)) n)
              \\ gvs [ALOOKUP_NONE, MAP_ZIP])
        \\ qexists_tac v
        \\ unabbrev new_l
        \\ dep_rewrite [alookup_distinct_reverse]
        \\ simp_ [MAP_ZIP]
        \\ mp_tac_spec ALOOKUP_MAP_SOME [n, v, (MAP Prod.fst mspec.ins), in_vs] mp_tac
        \\ gvs [ALOOKUP_APPEND])
  \\ first_x_assum (qspecl_then [st1, mname, mspec, mbody, callee_mod_params, callee_mod_locs] mp_tac)
  \\ impl_tac
  >- (reverse conj_tac
      >- (conj_tac >- (fs [])
          \\ conj_tac >- (unabbrev st1 \\ simp_ [])
          \\ conj_tac >- (unabbrev st1 \\ simp_ [])
          \\ conj_tac
          >- (imp_res_tac get_types_inr_every_can_get_type
              \\ mp_tac_spec list_rel_eval_exp_value_inv [st, env, args, in_vs] mp_tac
              \\ simp_ [] \\ strip_tac
              \\ unabbrev st1 \\ unabbrev new_l
              \\ gvs [state_inv_def]
              \\ rewrite_tac [locals_inv_reverse, locals_inv_append]
              \\ simp_ [locals_inv_zip_none]
              \\ irule locals_inv_zip_some \\ simp_ [])
          \\ conj_tac >- (fs [])
          \\ conj_tac >- (fs [])
          \\ conj_tac
          >- (rewrite_tac [GSYM eval_true_conj_every]
              \\ qpat_x_assum (eval_true st env (exp.Let _ (conj mspec.reqs))) mp_tac
              \\ rewrite_tac [eval_true_def]
              \\ strip_tac
              \\ irule eval_exp_no_old_IMP
              \\ conj_tac >- (simp_ [no_Old_conj, EVERY_MEM] \\ rw_ [] \\ fs [EVERY_MEM])
              \\ qexists_tac (st.heap_old) \\ qexists_tac (st.locals_old)
              \\ mp_tac_spec eval_exp_Let_equiv [st, env, args, in_vs, (MAP Prod.fst mspec.ins), (conj mspec.reqs), new_l, (value.BoolV True)] mp_tac
              \\ impl_tac
              >- (simp_ []
                  \\ conj_tac >- (fs [ALL_DISTINCT_APPEND])
                  \\ rpt strip_tac
                  \\ drule IN_freevars_conj \\ strip_tac
                  \\ first_x_assum irule
                  \\ fs [EVERY_MEM, SUBSET_DEF]
                  \\ metis_tac [])
              \\ strip_tac \\ fs []
              \\ qpat_x_assum (eval_exp st env (exp.Let _ _) _) kall_tac
              \\ drule eval_exp_no_Prev
              \\ disch_then (qspecl_then [b] mp_tac)
              \\ impl_tac >- (fs [no_Prev_conj, EVERY_MEM])
              \\ disch_then (qspecl_then [new_l, st.heap] mp_tac)
              \\ match_mp_tac EQ_IMPLIES
              \\ rpt AP_THM_TAC \\ AP_TERM_TAC
              \\ unabbrev st1 \\ simp_ [state_component_equality])
          \\ conj_tac
          >- (unabbrev st1
              \\ mp_tac_spec strict_locals_ok_swap [mspec.ins, new_l, (ZIP (MAP Prod.fst mspec.ins, MAP some in_vs))] mp_tac
              \\ impl_tac
              >- (rpt strip_tac
                  \\ drule MEM_MAP_FST \\ strip_tac
                  \\ first_x_assum drule \\ strip_tac
                  \\ mp_tac_spec ALOOKUP_MAP_SOME [n, v, (MAP Prod.fst mspec.ins), in_vs] mp_tac
                  \\ gvs [])
              \\ strip_tac \\ simp_ []
              \\ simp_ [strict_locals_ok_zip_some]
              \\ conj_tac >- (fs [ALL_DISTINCT_APPEND])
              \\ drule_all list_rel_eval_exp_get_types \\ simp_ [])
          \\ conj_tac
          >- (unabbrev st1 \\ unabbrev new_l
              \\ simp_ [locals_ok_def]
              \\ reverse conj_tac
              >- (gvs [ALL_DISTINCT_APPEND])
              \\ rpt strip_tac
              \\ rewrite_tac [GSYM List.reverse_append]
              \\ dep_rewrite [alookup_distinct_reverse] \\ simp_ [MAP_ZIP]
              \\ dep_rewrite [ALOOKUP_append_distinct] \\ simp_ [MAP_ZIP]
              \\ drule MEM_MAP_FST \\ strip_tac
              \\ dep_rewrite [MEM_MAP_FST_ALOOKUP] \\ simp_ [MAP_ZIP]
              \\ dep_rewrite [ALOOKUP_ZIP_REPLICATE] \\ simp_ [])
          \\ simp_ [])
      \\ PairCases_on decs \\ simp_ [wrap_old_def]
      \\ qpat_x_assum (EVERY _ (decreases_check _ _)) mp_tac
      \\ simp_ [decreases_check_def, wrap_old_def, decrease_lt_def]
      \\ reverse (Cases_on (mspec.rank = decs0)) \\ simp_ []
      >- (Cases_on (mspec.rank < decs0)
          \\ simp_ [LEX, eval_measure_def]
          \\ simp_ [eval_true_def, eval_exp_def, evaluate_exp_def])
      \\ simp_ [LEX, eval_measure_def]
      \\ strip_tac
      \\ reverse (Cases_on (mspec.decreases.length = decs1.length))
      >- (Cases_on (mspec.decreases.length < decs1.length)
          >- (irule LENGTH_LT_SHORTLEX \\ fs [eval_decreases_def])
          \\ fs [eval_true_def, eval_exp_def, evaluate_exp_def])
      \\ mp_tac_spec eval_true_lex_lt [st, env, (MAP (exp.Let (ZIP (MAP Prod.fst mspec.ins, args))) mspec.decreases), (MAP exp.Old decs1)] mp_tac
      \\ impl_tac >- (fs [])
      \\ hol_have (∀ e v, MEM e mspec.decreases → eval_exp st env (exp.Let (ZIP (MAP Prod.fst mspec.ins, args)) e) v = eval_exp st1 env e v) by_
        (rpt strip_tac
         \\ mp_tac_spec eval_exp_Let_equiv [st, env, args, in_vs, (MAP Prod.fst mspec.ins), e, new_l, v] mp_tac
         \\ impl_tac
         >- (simp_ []
             \\ conj_tac >- (fs [ALL_DISTINCT_APPEND])
             \\ rpt strip_tac
             \\ first_x_assum irule
             \\ fs [EVERY_MEM, SUBSET_DEF]
             \\ metis_tac [])
         \\ hol_have (no_Old False e ∧ no_Prev b e) by_ (fs [EVERY_MEM])
         \\ mp_tac_spec eval_exp_no_old [e, { st with locals := new_l }, env, v, st.heap, new_l] mp_tac
         \\ mp_tac_spec eval_exp_no_Prev_eq [b, e, { st with locals := new_l, locals_old := new_l, heap_old := st.heap }, env, v, new_l, st.heap] mp_tac
         \\ unabbrev st1 \\ simp_ [] \\ metis_tac [])
      \\ strip_tac
      \\ simp_ [eval_decreases_def, MAP_MAP_o]
      \\ hol_have (MAP (evaluate_exp_num st1 env) mspec.decreases = MAP (evaluate_exp_num st env ∘ exp.Let (ZIP (MAP Prod.fst mspec.ins, args))) mspec.decreases) by_
        (simp_ [MAP_EQ_f] \\ rw_ [] \\ simp_ [evaluate_exp_num_def, evaluate_exp_total_def] \\ fs [])
      \\ fs [eval_decreases_def, MAP_MAP_o])
  \\ strip_tac
  \\ qexists_tac (st'')
  \\ conj_tac
  >- (fs [])
  \\ fs [GSYM MAP_MAP_o]
  \\ drule LIST_REL_eval_exp_MAP_Var
  \\ strip_tac
  \\ qexists_tac (x)
  \\ conj_tac
  >- (fs [])
  \\ imp_res_tac LIST_REL_LENGTH
  \\ conj_tac
  >- (fs [])
  \\ gvs []
  \\ qabbrev_tac st3 = (restore_caller st'' st)
  \\ hol_have (locals_ok (mspec.outs) st''.locals) by_ (fs [locals_ok_append_left])
  \\ mp_tac_spec locals_ok_list_rel_all_values [mspec.outs, x, st'', env] mp_tac
  \\ impl_tac
  >- (fs [])
  \\ strip_tac
  \\ hol_have (valid_mod st.heap (MAP get_loc callee_mod_locs) st''.heap) by_
       (unabbrev st1
        \\ fs [])
  \\ qpat_x_assum (eval_true st env (exp.SetPrev _)) mp_tac
  \\ strip_tac
  \\ drule eval_true_SetPrev
  \\ strip_tac
  \\ drule eval_true_ForallHeap
  \\ simp_ []
  \\ hol_have (valid_mod st.heap (MAP get_loc callee_mod_arg_vars_locs) st''.heap) by_
       (fs [valid_mod_def, MEM_MAP, SUBSET_DEF]
        \\ metis_tac [])
  \\ disch_then drule
  \\ disch_then drule
  \\ strip_tac
  \\ drule eval_true_Foralls_distinct
  \\ simp_ [MAP_ZIP]
  \\ strip_tac
  \\ hol_have (EVERY (fun n => IS_SOME (ALOOKUP st3.locals n)) ret_names) by_
       (unabbrev st3
        \\ simp_ [restore_caller_def]
        \\ mp_tac_spec locals_ok_is_some_alookup [ls, st.locals] mp_tac
        \\ simp_ []
        \\ strip_tac
        \\ mp_tac_spec subset_every [ret_names, (MAP Prod.fst ls), (fun n => IS_SOME (ALOOKUP st.locals n))] mp_tac
        \\ fs [])
  \\ mp_tac_spec IMP_assi_values_distinct [env, ret_names, x, st3] mp_tac
  \\ impl_tac
  >- (fs []
      \\ unabbrev st3
      \\ simp_ [restore_caller_def]
      \\ conj_tac
      >- (fs [state_inv_def]
          \\ qpat_x_assum (locals_inv st.heap st.locals) mp_tac
          \\ qpat_x_assum (valid_mod st.heap _ st''.heap) mp_tac
          \\ simp_ [locals_inv_def, EVERY_MEM, FORALL_PROD]
          \\ rw_ []
          \\ first_x_assum drule
          \\ strip_tac
          \\ fs []
          \\ drule eval_stmt_value_inv_pres
          \\ fs [])
      \\ mp_tac_spec list_rel_eval_exp_value_inv [st'', env, (MAP exp.Var (MAP Prod.fst mspec.outs)), x] mp_tac
      \\ fs [can_get_type_map_var])
  \\ strip_tac
  \\ qexists_tac ({ st3 with locals := l })
  \\ conj_tac
  >- (fs [])
  \\ conj_tac
  >- (unabbrev st3
      \\ fs [restore_caller_def])
  \\ conj_tac
  >- (unabbrev st3
      \\ fs [restore_caller_def])
  \\ conj_tac
  >- (unabbrev st3
      \\ fs [restore_caller_def]
      \\ irule valid_mod_subset
      \\ qpat_x_assum (valid_mod _ _ _) irule_at
      \\ fs [SUBSET_DEF, MEM_MAP, PULL_EXISTS]
      \\ metis_tac [])
  \\ conj_tac
  >- (gvs []
      \\ mp_tac_spec ALOOKUP_locals_ok_eq [l, (APPEND (ZIP (ret_names, MAP some x)) st.locals), ls] mp_tac
      \\ impl_tac
      >- (fs [restore_caller_def])
      \\ disch_then rewrite_with
      \\ irule locals_ok_append_right
      >- (fs [locals_ok_def])
      >- (fs [locals_ok_def])
      \\ simp_ [MAP_ZIP]
      \\ rpt strip_tac
      \\ mp_tac_spec get_types_var [ls, ret_names, (MAP Prod.snd mspec.outs)] mp_tac
      \\ impl_tac
      >- (fs [])
      \\ strip_tac
      \\ mp_tac_spec lookup_ret_name [x, (MAP Prod.snd mspec.outs), ret_names, n, ls] mp_tac
      \\ impl_tac
      >- (fs [])
      \\ strip_tac
      \\ qexists_tac (some val)
      \\ mp_tac_spec ALOOKUP_ZIP_MAP_SOME [n, val, ret_names, x] mp_tac
      \\ impl_tac
      >- (fs [])
      \\ mp_tac_spec locals_unique_types [ls, st.locals, n, ty, lhs_ty] mp_tac
      \\ impl_tac
      >- (fs [])
      \\ rpt strip_tac
      \\ gvs [])
  \\ rewrite_tac [GSYM eval_true_conj_every]
  \\ conj_tac
  >- (unabbrev st3
      \\ gvs [restore_caller_def, state_inv_def])
  \\ conj_tac
  >- (simp_ []
      \\ unabbrev st3
      \\ simp_ [restore_caller_def]
      \\ qpat_x_assum (EVERY (fun v => ¬MEM v ret_names) mods) assume_tac
      \\ qpat_x_assum (LIST_REL (mod_loc st.locals) mods mod_locs) mp_tac
      \\ match_mp_tac LIST_REL_mono_alt
      \\ simp_ [oneline mod_loc_def]
      \\ rpt strip_tac
      \\ simp_ [ALOOKUP_APPEND, AllCaseEqs, DNF_ss]
      \\ disj1_tac
      \\ simp_ [ALOOKUP_NONE]
      \\ simp_ [MAP_ZIP]
      \\ fs [EVERY_MEM, restore_caller_def])
  \\ rewrite_tac [eval_true_def]
  \\ mp_tac_spec eval_exp_swap_locals_alt [l, (APPEND (ZIP (ret_names, MAP some x)) st3.locals), st3, env, (conj post), (value.BoolV True)] mp_tac
  \\ impl_tac
  >- (fs [])
  \\ strip_tac
  \\ fs []
  \\ first_x_assum (qspecl_then [(ZIP (ret_names, MAP some x))] mp_tac)
  \\ impl_tac
  >- (qpat_x_assum (LIST_REL _ x (MAP Prod.snd mspec.outs)) mp_tac
      \\ simp_ [LIST_REL_EL_EQN]
      \\ rpt strip_tac
      \\ gvs [LENGTH_ZIP, EL_ZIP, EL_MAP])
  \\ strip_tac
  \\ drule eval_true_imp
  \\ hol_have (st3.locals = st.locals) by_
       (unabbrev st3
        \\ fs [restore_caller_def])
  \\ strip_tac
  \\ qabbrev_tac st5 = ({ st with locals := APPEND (ZIP (ret_names, MAP some x)) st.locals, heap := st''.heap, locals_prev := st.locals, heap_prev := st.heap })
  \\ hol_have (eval_true st5 env (exp.Let (ZIP (APPEND (MAP Prod.fst mspec.ins) (MAP Prod.fst mspec.outs), APPEND (MAP exp.Prev args) (MAP exp.Var ret_names))) (conj (MAP replace_OldHeap mspec.ens)))) by_
    (hol_have (LIST_REL (eval_exp st5 env) (APPEND (MAP exp.Prev args) (MAP exp.Var ret_names)) (APPEND in_vs x)) by_
       (simp_ [LIST_REL_APPEND_EQ]
          \\ reverse conj_tac
          >- (irule IMP_LIST_REL_eval_exp_MAP_Var \\ unabbrev st5 \\ simp_ [])
          \\ simp_ [LIST_REL_EL_EQN, EL_MAP] \\ rpt strip_tac
          \\ hol_have (eval_exp st env (EL n args) (EL n in_vs)) by_ (metis_tac [LIST_REL_EL_EQN])
          \\ hol_have (no_Prev b (EL n args)) by_ (metis_tac [EVERY_EL])
          \\ unabbrev st5
          \\ simp_ [EL_MAP, eval_exp_Prev]
          \\ mp_tac_spec eval_exp_no_Prev [st, env, (EL n args), (EL n in_vs), b] mp_tac
          \\ impl_tac >- (fs [EVERY_EL])
          \\ disch_then (qspecl_then [st.locals, st.heap] mp_tac)
          \\ strip_tac \\ fs [])
     \\ mp_tac_spec eval_exp_Let [st5, env, (APPEND (MAP exp.Prev args) (MAP exp.Var ret_names)), (APPEND in_vs x), (APPEND (MAP Prod.fst mspec.ins) (MAP Prod.fst mspec.outs)), (conj (MAP replace_OldHeap mspec.ens)), (value.BoolV True)] mp_tac
     \\ impl_tac >- (fs [])
     \\ strip_tac \\ fs [eval_true_def]
     \\ qpat_x_assum (EVERY (eval_true st'' env) _) mp_tac
     \\ rewrite_tac [GSYM eval_true_conj_every, conj_MAP_wrap_Old, eval_true_def]
     \\ strip_tac
     \\ mp_tac_spec eval_exp_wrap_Old_IMP [st'', env, (MAP Prod.fst mspec.ins), (conj mspec.ens), (value.BoolV True), in_vs] mp_tac
     \\ impl_tac
     >- (simp_ [no_Prev_conj]
         \\ conj_tac
         >- (simp_ [LIST_REL_EL_EQN, EL_MAP] \\ rpt strip_tac
             \\ hol_have (MEM (EL n (MAP Prod.fst mspec.ins)) (MAP Prod.fst mspec.ins)) by_ (irule IMP_MEM_EL \\ fs [])
             \\ res_tac
             \\ mp_tac_spec ALOOKUP_ALL_DISTINCT_EL [(ZIP (MAP Prod.fst mspec.ins, in_vs)), n] mp_tac
             \\ fs [LENGTH_ZIP, MAP_ZIP, EL_ZIP, ALL_DISTINCT_APPEND]
             \\ strip_tac
             \\ simp_ [EL_MAP, eval_exp_def, evaluate_exp_def, use_old_def, unuse_old_def, read_local_def, AllCaseEqs, state_component_equality]
             \\ qexists_tac (st''.clock) \\ qexists_tac (st''.clock) \\ qexists_tac ({ st'' with locals := st''.locals_old, heap := st''.heap_old })
             \\ fs [EL_MAP]
            )
         \\ fs [no_Prev_conj, EVERY_MEM])
     \\ strip_tac
     \\ qabbrev_tac l2 = (APPEND (REVERSE (ZIP (APPEND (MAP Prod.fst mspec.ins) (MAP Prod.fst mspec.outs), APPEND (MAP some in_vs) (MAP some x)))) st5.locals)
     \\ hol_have (eval_exp { st'' with locals := l2 } env (conj mspec.ens) (value.BoolV True)) by_
       (mp_tac_spec eval_exp_freevars [(conj mspec.ens), (APPEND (ZIP (MAP Prod.fst mspec.ins, MAP some in_vs)) st''.locals), l2, st'', env, (value.BoolV True)] mp_tac
        \\ impl_tac
        >- (simp_ [freevars_conj] \\ rpt strip_tac
            \\ qpat_x_assum (EVERY _ mspec.ens) mp_tac
            \\ simp_ [EVERY_MEM]
            \\ disch_then drule
            \\ simp_ [SUBSET_DEF]
            \\ strip_tac
            \\ unabbrev l2 \\ unabbrev st5
            \\ simp_ [ALOOKUP_APPEND]
            \\ dep_rewrite [alookup_distinct_reverse]
            \\ simp_ [ZIP_APPEND, ALOOKUP_APPEND, MAP_ZIP]
            \\ Cases_on (ALOOKUP (ZIP (MAP Prod.fst mspec.ins, MAP some in_vs)) n) \\ fs [ALOOKUP_NONE, MAP_ZIP]
            \\ mp_tac_spec read_out_lemma [(MAP Prod.fst mspec.outs), x, n, st''] mp_tac
            \\ impl_tac >- (fs [ALL_DISTINCT_APPEND])
            \\ strip_tac \\ fs []
           )
        \\ strip_tac \\ fs [])
     \\ rewrite_tac [conj_replace_OldHeap]
     \\ mp_tac_spec eval_exp_no_old_IMP [(replace_OldHeap (conj mspec.ens)), { st5 with locals := l2 }, env, (value.BoolV True), st''.heap_old, st''.locals_old] mp_tac
     \\ impl_tac
     >- (conj_tac
         >- (irule no_Old_IMP_no_Old_replace_OldHeap \\ fs [no_Old_conj, EVERY_MEM])
         \\ mp_tac_spec IMP_eval_exp_replace_OldHeap_lemma [{ st5 with locals := l2, locals_old := st''.locals_old, heap_old := st''.heap_old }, st''.locals_prev, st''.heap_prev, env, (conj mspec.ens), (value.BoolV True)] mp_tac
         \\ impl_tac
         >- (simp_ [no_Old_conj, no_Prev_conj]
             \\ reverse conj_tac >- (fs [EVERY_MEM])
             \\ mp_tac_spec eval_exp_swap_state [{ st'' with locals := l2 }, env, (conj mspec.ens), (value.BoolV True), { st5 with locals := l2, locals_old := st''.locals_old, heap_old := st5.heap_prev, locals_prev := st''.locals_prev, heap_prev := st''.heap_prev }] mp_tac
             \\ impl_tac
             >- (conj_tac >- (fs [])
                 \\ unabbrev st5 \\ fs [state_component_equality]
                )
             \\ fs []
            )
         \\ fs []
        )
     \\ fs []
    )
  \\ first_x_assum drule
  \\ rewrite_tac [eval_true_def]
  \\ strip_tac
  \\ mp_tac_spec eval_exp_no_Prev_alt [{ st3 with locals := APPEND (ZIP (ret_names, MAP some x)) st3.locals }, env, (conj post), (value.BoolV True), b, st.locals, st.heap] mp_tac
  \\ impl_tac
  >- (reverse conj_tac
      >- (fs [no_Prev_conj])
      \\ mp_tac_spec eval_exp_swap_state [st5, env, (conj post), (value.BoolV True), { st3 with locals := APPEND (ZIP (ret_names, MAP some x)) st3.locals, locals_prev := st.locals, heap_prev := st.heap }] mp_tac
      \\ impl_tac
      >- (conj_tac >- (fs [])
          \\ unabbrev st5 \\ unabbrev st3 \\ simp_ [state_component_equality, restore_caller_def])
      \\ strip_tac \\ fs [])
  \\ strip_tac
  \\ fs [])

/- HOL4: ∀m reqs stmt post ens decs mods locals.
    stmt_wp m reqs stmt post ens decs mods locals ⇒
    ∀st env mod_locs.
      (∀st' name' mspec' body' mods' mod_locs'.
         ($< LEX SHORTLEX opt_lt) (eval_measure st' env (mspec'.rank,mspec'.decreases))
           (eval_measure st env (wrap_old decs)) ∧ Method name' mspec' body' ∈ m ∧ st'.locals_old = st'.locals ∧
         st'.heap_old = st'.heap ∧ state_inv st' ∧ dest_Vars mspec'.mods = INR mods' ∧
         LIST_REL (mod_loc st'.locals) mods' mod_locs' ∧ conditions_hold st' env mspec'.reqs ∧ compatible_env env m ∧
         strict_locals_ok mspec'.ins st'.locals ∧ locals_ok mspec'.outs st'.locals ∧
         ALL_DISTINCT (MAP FST mspec'.ins ++ MAP FST mspec'.outs) ⇒
         ∃st'' out_vs.
           eval_stmt st' env body' st'' (Rstop Sret) ∧ state_inv st'' ∧ LIST_REL (mod_loc st''.locals) mods' mod_locs' ∧
           conditions_hold st'' env (MAP (wrap_Old (set (MAP FST mspec'.ins))) mspec'.ens) ∧
           st''.locals_old = st'.locals_old ∧ st''.heap_old = st'.heap_old ∧
           valid_mod st'.heap (MAP get_loc mod_locs') st''.heap ∧ locals_ok (mspec'.ins ++ mspec'.outs) st''.locals ∧
           LIST_REL (eval_exp st'' env) (MAP (Var ∘ FST) mspec'.outs) out_vs) ∧ state_inv st ∧
      LIST_REL (mod_loc st.locals) mods mod_locs ∧ conditions_hold st env reqs ∧ compatible_env env m ∧
      locals_ok locals st.locals ⇒
      ∃st' ret.
        eval_stmt st env stmt st' ret ∧ st'.locals_old = st.locals_old ∧ st'.heap_old = st.heap_old ∧
        valid_mod st.heap (MAP get_loc mod_locs) st'.heap ∧ locals_ok locals st'.locals ∧ state_inv st' ∧
        LIST_REL (mod_loc st'.locals) mods mod_locs ∧
        case ret of
          Rcont => conditions_hold st' env post
        | Rstop Sret => conditions_hold st' env ens
        | Rstop (Serr v3) => F -/
theorem stmt_wp_sound (m : met → Prop) (reqs : List exp) (stmt : statement) (post : List exp) (ens : List exp) (decs : Nat × List exp) (mods : List mlstring) (locals : List (mlstring × type)) :
    stmt_wp m reqs stmt post ens decs mods locals →
      ∀ (st : state) (env : sem_env) (mod_locs : List (Nat × Nat × type)),
        (∀ (st' : state) (name' : mlstring) (mspec' : met_spec) (body' : statement) (mods' : List mlstring)
              (mod_locs' : List (Nat × Nat × type)),
              LEX LT.lt (SHORTLEX opt_lt) (eval_measure st' env (met_spec.rank mspec', met_spec.decreases mspec'))
                    (eval_measure st env (wrap_old decs)) ∧
                  IN (met.Method name' mspec' body') m ∧
                    state.locals_old st' = state.locals st' ∧
                      state.heap_old st' = state.heap st' ∧
                        state_inv st' ∧
                          dest_Vars (met_spec.mods mspec') = Sum.inr mods' ∧
                            LIST_REL (mod_loc (state.locals st')) mods' mod_locs' ∧
                              conditions_hold st' env (met_spec.reqs mspec') ∧
                                compatible_env env m ∧
                                  strict_locals_ok (met_spec.ins mspec') (state.locals st') ∧
                                    locals_ok (met_spec.outs mspec') (state.locals st') ∧
                                      ALL_DISTINCT
                                        (APPEND (MAP Prod.fst (met_spec.ins mspec'))
                                          (MAP Prod.fst (met_spec.outs mspec'))) →
                ∃ st'' out_vs,
                  eval_stmt st' env body' st'' (stmt_result.Rstop stop.Sret) ∧
                    state_inv st'' ∧
                      LIST_REL (mod_loc (state.locals st'')) mods' mod_locs' ∧
                        conditions_hold st'' env
                            (MAP (wrap_Old (LIST_TO_SET (MAP Prod.fst (met_spec.ins mspec')))) (met_spec.ens mspec')) ∧
                          state.locals_old st'' = state.locals_old st' ∧
                            state.heap_old st'' = state.heap_old st' ∧
                              valid_mod (state.heap st') (MAP get_loc mod_locs') (state.heap st'') ∧
                                locals_ok (APPEND (met_spec.ins mspec') (met_spec.outs mspec')) (state.locals st'') ∧
                                  LIST_REL (eval_exp st'' env) (MAP (exp.Var ∘ Prod.fst) (met_spec.outs mspec')) out_vs) ∧
            state_inv st ∧
              LIST_REL (mod_loc (state.locals st)) mods mod_locs ∧
                conditions_hold st env reqs ∧ compatible_env env m ∧ locals_ok locals (state.locals st) →
          ∃ st' ret,
            eval_stmt st env stmt st' ret ∧
              state.locals_old st' = state.locals_old st ∧
                state.heap_old st' = state.heap_old st ∧
                  valid_mod (state.heap st) (MAP get_loc mod_locs) (state.heap st') ∧
                    locals_ok locals (state.locals st') ∧
                      state_inv st' ∧
                        LIST_REL (mod_loc (state.locals st')) mods mod_locs ∧
                          match ret with
                          | .Rcont => conditions_hold st' env post
                          | .Rstop v1 =>
                            match v1 with
                            | .Sret => conditions_hold st' env ens
                            | .Serr _ => False := by
  hol4 ⟨⟩ (intro h
  \\ change (wp_ok m reqs stmt post ens decs mods locals)
  \\ induction h
  >- (match_mp_tac stmt_wp_sound_Skip
      \\ metis_tac [])
  >- (match_mp_tac stmt_wp_sound_Assert
      \\ metis_tac [])
  >- (match_mp_tac stmt_wp_sound_Print
      \\ metis_tac [])
  >- (match_mp_tac stmt_wp_sound_Return
      \\ metis_tac [])
  >- (match_mp_tac stmt_wp_sound_Then
      \\ metis_tac [])
  >- (match_mp_tac stmt_wp_sound_If
      \\ metis_tac [])
  >- (match_mp_tac stmt_wp_sound_Dec
      \\ metis_tac [])
  >- (match_mp_tac stmt_wp_sound_Assign
      \\ metis_tac [])
  >- (match_mp_tac stmt_wp_sound_ArrSelLhs
      \\ metis_tac [])
  >- (match_mp_tac stmt_wp_sound_ArrAlloc
      \\ metis_tac [])
  >- (match_mp_tac stmt_wp_sound_While
      \\ metis_tac [])
  >- (match_mp_tac stmt_wp_sound_MetCall
      \\ metis_tac []))

/- HOL4: st.locals_old = st.locals ∧ st.heap_old = st.heap ⇒ evaluate_exp_total st env (Old e) = evaluate_exp_total st env e -/
theorem evaluate_exp_total_old (st : state) (env : sem_env) (e : exp) :
    state.locals_old st = state.locals st ∧ state.heap_old st = state.heap st →
      evaluate_exp_total st env (exp.Old e) = evaluate_exp_total st env e := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ [evaluate_exp_total_def, eval_exp_old_eq_not_old])

/- HOL4: ∀es st env. st.locals_old = st.locals ∧ st.heap_old = st.heap ⇒ eval_decreases st env (MAP Old es) = eval_decreases st env es -/
theorem eval_decreases_map_old (es : List exp) (st : state) (env : sem_env) :
    state.locals_old st = state.locals st ∧ state.heap_old st = state.heap st →
      eval_decreases st env (MAP exp.Old es) = eval_decreases st env es := by
  hol4 ⟨es st env⟩ (Induct
  \\ gvs []
  \\ simp_ [eval_decreases_def, evaluate_exp_total_old, evaluate_exp_num_def, MAP_MAP_o, MAP_EQ_f])

/- HOL4: st.locals_old = st.locals ∧ st.heap_old = st.heap ⇒ eval_measure st env (wrap_old decs) = eval_measure st env decs -/
theorem eval_measure_wrap_old (st : state) (env : sem_env) (decs : Nat × List exp) :
    state.locals_old st = state.locals st ∧ state.heap_old st = state.heap st →
      eval_measure st env (wrap_old decs) = eval_measure st env decs := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ namedCases_on (decs) ["rank es"]
  \\ simp_ [wrap_old_def, eval_measure_def, eval_decreases_map_old])

/- HOL4: eval_true st env (CanEval (dfy_eq (Var n) e)) ⇒ eval_true st env (CanEval (Var n)) -/
theorem caneval_dfy_eq_lhs_imp (st : state) (env : sem_env) (n : mlstring) (e : exp) :
    eval_true st env (CanEval (exp.BinOp bin_op.Eq (exp.Var n) e)) → eval_true st env (CanEval (exp.Var n)) := by
  hol4 ⟨⟩ (simp_ [eval_true_def, eval_exp_def, CanEval_def]
  \\ rpt strip_tac
  \\ gvs [evaluate_exp_def, do_sc_def, do_bop_def, AllCaseEqs]
  \\ simp_ [state_component_equality])

/- HOL4: ∀m. proved_methods m ⇒
      ∀x st name mspec body env mods mod_locs.
        x = eval_measure st env (mspec.rank,mspec.decreases) ∧ Method name mspec body ∈ m ∧ st.locals_old = st.locals ∧ st.heap_old = st.heap ∧ state_inv st ∧
        dest_Vars mspec.mods = INR mods ∧ LIST_REL (mod_loc st.locals) mods mod_locs ∧ conditions_hold st env mspec.reqs ∧ compatible_env env m ∧
        strict_locals_ok mspec.ins st.locals ∧ locals_ok mspec.outs st.locals ∧ ALL_DISTINCT (MAP FST mspec.ins ++ MAP FST mspec.outs) ⇒
        ∃st' out_vs.
          eval_stmt st env body st' (Rstop Sret) ∧ st'.locals_old = st.locals_old ∧ st'.heap_old = st.heap_old ∧
          valid_mod st.heap (MAP get_loc mod_locs) st'.heap ∧ locals_ok (mspec.ins ++ mspec.outs) st'.locals ∧ state_inv st' ∧
          LIST_REL (mod_loc st'.locals) mods mod_locs ∧ conditions_hold st' env (MAP (wrap_Old (set (MAP FST mspec.ins))) mspec.ens) ∧
          LIST_REL (eval_exp st' env) (MAP (Var ∘ FST) mspec.outs) out_vs -/
theorem methods_lemma (m : met → Prop) :
    proved_methods m →
      ∀ (x : Nat × List (Option Nat)) (st : state) (name : mlstring) (mspec : met_spec) (body : statement) (env : sem_env)
        (mods : List mlstring) (mod_locs : List (Nat × Nat × type)),
        x = eval_measure st env (met_spec.rank mspec, met_spec.decreases mspec) ∧
            IN (met.Method name mspec body) m ∧
              state.locals_old st = state.locals st ∧
                state.heap_old st = state.heap st ∧
                  state_inv st ∧
                    dest_Vars (met_spec.mods mspec) = Sum.inr mods ∧
                      LIST_REL (mod_loc (state.locals st)) mods mod_locs ∧
                        conditions_hold st env (met_spec.reqs mspec) ∧
                          compatible_env env m ∧
                            strict_locals_ok (met_spec.ins mspec) (state.locals st) ∧
                              locals_ok (met_spec.outs mspec) (state.locals st) ∧
                                ALL_DISTINCT
                                  (APPEND (MAP Prod.fst (met_spec.ins mspec)) (MAP Prod.fst (met_spec.outs mspec))) →
          ∃ st' out_vs,
            eval_stmt st env body st' (stmt_result.Rstop stop.Sret) ∧
              state.locals_old st' = state.locals_old st ∧
                state.heap_old st' = state.heap_old st ∧
                  valid_mod (state.heap st) (MAP get_loc mod_locs) (state.heap st') ∧
                    locals_ok (APPEND (met_spec.ins mspec) (met_spec.outs mspec)) (state.locals st') ∧
                      state_inv st' ∧
                        LIST_REL (mod_loc (state.locals st')) mods mod_locs ∧
                          conditions_hold st' env
                              (MAP (wrap_Old (LIST_TO_SET (MAP Prod.fst (met_spec.ins mspec)))) (met_spec.ens mspec)) ∧
                            LIST_REL (eval_exp st' env) (MAP (exp.Var ∘ Prod.fst) (met_spec.outs mspec)) out_vs := by
  hol4 ⟨⟩ (strip_tac
  \\ match_mp_tac WF_ind
  \\ qx_gen_tac x
  \\ strip_tac
  \\ rpt gen_tac
  \\ strip_tac
  \\ gvs []
  \\ qpat_x_assum (proved_methods _) mp_tac
  \\ simp_ [proved_methods_def]
  \\ disch_then (qspecl_then [name, mspec, body] mp_tac)
  \\ gvs [IN]
  \\ strip_tac
  \\ drule stmt_wp_sound
  \\ disch_then (qspecl_then [st, env, mod_locs] mp_tac)
  \\ gvs []
  \\ impl_tac
  >- (hol_have (ALL_DISTINCT (MAP Prod.fst mspec.ins)) by_ (gvs [ALL_DISTINCT_APPEND])
      \\ drule_all forall_imp_conditions_hold
      \\ strip_tac
      \\ gvs []
      \\ imp_res_tac strict_locals_ok_IMP_locals_ok
      \\ simp_ [locals_ok_append_left]
      \\ qx_gen_tac st'
      \\ qx_gen_tac name'
      \\ qx_gen_tac mspec'
      \\ qx_gen_tac body'
      \\ qx_gen_tac mods'
      \\ qx_gen_tac mod_locs'
      \\ strip_tac
      \\ gvs [eval_measure_wrap_old, compatible_env_def]
      \\ first_x_assum (qspecl_then [Prod.fst (eval_measure st' env (mspec'.rank, mspec'.decreases)), Prod.snd (eval_measure st' env (mspec'.rank, mspec'.decreases))] mp_tac)
      \\ impl_tac
      >- (gvs [])
      \\ disch_then (qspecl_then [st', name', mspec', body', env, mods', mod_locs'] mp_tac)
      \\ impl_tac
      >- (gvs [IN])
      \\ strip_tac
      \\ gvs [locals_ok_append_left]
      \\ first_x_assum irule_at
      \\ first_x_assum irule_at)
  \\ gvs [False_thm]
  \\ strip_tac
  \\ every_case_tac
  \\ gvs []
  \\ qexists_tac (st')
  \\ fs [conditions_hold_def, EVERY_APPEND, GSYM MAP_MAP_o]
  \\ drule EVERY_eval_true_CanEval
  \\ simp_ [])

/- HOL4: ∀m. proved_methods m ⇒
      ∀st name mspec body env mods mod_locs.
        Method name mspec body ∈ m ∧ st.locals_old = st.locals ∧ st.heap_old = st.heap ∧ state_inv st ∧
        dest_Vars mspec.mods = INR mods ∧ LIST_REL (mod_loc st.locals) mods mod_locs ∧
        conditions_hold st env mspec.reqs ∧ compatible_env env m ∧ strict_locals_ok mspec.ins st.locals ∧
        locals_ok mspec.outs st.locals ∧ ALL_DISTINCT (MAP FST mspec.ins ++ MAP FST mspec.outs) ⇒
        ∃st' out_vs.
          eval_stmt st env body st' (Rstop Sret) ∧ st'.locals_old = st.locals ∧ st'.heap_old = st.heap ∧
          valid_mod st.heap (MAP get_loc mod_locs) st'.heap ∧ locals_ok (mspec.ins ++ mspec.outs) st'.locals ∧
          state_inv st' ∧ LIST_REL (mod_loc st'.locals) mods mod_locs ∧
          conditions_hold st' env (MAP (wrap_Old (set (MAP FST mspec.ins))) mspec.ens) ∧
          LIST_REL (eval_exp st' env) (MAP (Var ∘ FST) mspec.outs) out_vs -/
theorem methods_correct (m : met → Prop) :
    proved_methods m →
      ∀ (st : state) (name : mlstring) (mspec : met_spec) (body : statement) (env : sem_env) (mods : List mlstring)
        (mod_locs : List (Nat × Nat × type)),
        IN (met.Method name mspec body) m ∧
            state.locals_old st = state.locals st ∧
              state.heap_old st = state.heap st ∧
                state_inv st ∧
                  dest_Vars (met_spec.mods mspec) = Sum.inr mods ∧
                    LIST_REL (mod_loc (state.locals st)) mods mod_locs ∧
                      conditions_hold st env (met_spec.reqs mspec) ∧
                        compatible_env env m ∧
                          strict_locals_ok (met_spec.ins mspec) (state.locals st) ∧
                            locals_ok (met_spec.outs mspec) (state.locals st) ∧
                              ALL_DISTINCT
                                (APPEND (MAP Prod.fst (met_spec.ins mspec)) (MAP Prod.fst (met_spec.outs mspec))) →
          ∃ st' out_vs,
            eval_stmt st env body st' (stmt_result.Rstop stop.Sret) ∧
              state.locals_old st' = state.locals st ∧
                state.heap_old st' = state.heap st ∧
                  valid_mod (state.heap st) (MAP get_loc mod_locs) (state.heap st') ∧
                    locals_ok (APPEND (met_spec.ins mspec) (met_spec.outs mspec)) (state.locals st') ∧
                      state_inv st' ∧
                        LIST_REL (mod_loc (state.locals st')) mods mod_locs ∧
                          conditions_hold st' env
                              (MAP (wrap_Old (LIST_TO_SET (MAP Prod.fst (met_spec.ins mspec)))) (met_spec.ens mspec)) ∧
                            LIST_REL (eval_exp st' env) (MAP (exp.Var ∘ Prod.fst) (met_spec.outs mspec)) out_vs := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule methods_lemma
  \\ disch_then (qspecl_then [eval_measure st env (mspec.rank, mspec.decreases), st, name, mspec, body, env, mods, mod_locs] mp_tac)
  \\ gvs [])

end dafny_wp_calc
