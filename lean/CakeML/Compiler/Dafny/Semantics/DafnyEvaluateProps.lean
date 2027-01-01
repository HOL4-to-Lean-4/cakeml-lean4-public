import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.DafnyMisc
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.Semantics.DafnyProps
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluate
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Basis.Pure.Mlstring
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors dafny_misc dafny_semanticPrimitives dafnyProps dafny_evaluate alist mlstring dafny_ast misc toto mllist alignment arithmetic blast bitstring bag byte combin container list pred_set finite_map rich_list llist option pair sorting relation comparison bit sptree words set_sep indexedLists string machine_ieee integer_word address path res_quan lprefix_lub mergesort
hol4_simps mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def dafny_ast.member_name_def dafny_ast.get_param_names_def mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def dafnyProps.with_same_locals dafnyProps.with_same_clock dafnyProps.declare_local_clock dafnyProps.restore_caller_clock dafny_semanticPrimitives.value_same_type_def dafny_semanticPrimitives.value_has_type_def dafny_semanticPrimitives.lit_to_val_def
set_option hol4.v2 true

namespace dafny_evaluateProps
set_option autoImplicit false
open HOL
open dafny_ast (exp lhs_exp program rhs_exp statement)
open dafny_evaluate (assign_value assign_values evaluate_exp evaluate_exps evaluate_program evaluate_rhs_exp evaluate_rhs_exps evaluate_stmt)
open dafny_semanticPrimitives (error_result exp_result has_main heap_value sem_env state stmt_result stop update_local update_local_aux value)
open mlstring (mlstring)

/- HOL4: ∀es s env s' vs. evaluate_exps s env es = (s',Rval vs) ⇒ LENGTH vs = LENGTH es -/
theorem evaluate_exps_len_eq (es : List exp) (s : state) (env : sem_env) (s' : state) (vs : List value) :
    evaluate_exps s env es = (s', exp_result.Rval vs) → LENGTH vs = LENGTH es := by
  hol4 ⟨es s env s' vs⟩ (Induct
  \\ simp_ [evaluate_exp_def]
  \\ rpt strip_tac
  \\ gvs [AllCaseEqs]
  \\ res_tac)

/- HOL4: ∀s env es s' vs. evaluate_rhs_exps s env es = (s',Rval vs) ⇒ LENGTH vs = LENGTH es -/
theorem evaluate_rhs_exps_len_eq (s : state) (env : sem_env) (es : List rhs_exp) (s' : state) (vs : List value) :
    evaluate_rhs_exps s env es = (s', exp_result.Rval vs) → LENGTH vs = LENGTH es := by
  hol4 ⟨s env es s' vs⟩ (Induct_on es
  \\ rpt strip_tac
  \\ gvs [evaluate_rhs_exps_def, AllCaseEqs]
  \\ res_tac)

/- HOL4: helper -/
theorem UNZIP_MAP {α β : Type} (L : List (α × β)) : UNZIP L = (MAP Prod.fst L, MAP Prod.snd L) := by
  hol4 ⟨⟩ (Induct_on L
  \\ gvs [UNZIP])

/- HOL4: (∀s env e s' r. evaluate_exp s env e = (s',r) ⇒ ∃ck. s' = s with clock := ck) ∧
  ∀s env es s' r. evaluate_exps s env es = (s',r) ⇒ ∃ck. s' = s with clock := ck -/
theorem evaluate_exp_with_clock :
    (∀ (s : state) (env : sem_env) (e : exp) (s' : state) (r : exp_result value),
        evaluate_exp s env e = (s', r) → ∃ ck, s' = { s with clock := ck }) ∧
      ∀ (s : state) (env : sem_env) (es : List exp) (s' : state) (r : exp_result (List value)),
        evaluate_exps s env es = (s', r) → ∃ ck, s' = { s with clock := ck } := by
  hol4 ⟨⟩ (recInduct evaluate_exp_ind
  \\ rpt strip_tac
  >~ [(Let vars body)]
  >- (gvs [evaluate_exp_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [AllCaseEqs]
      \\ simp_ [state_component_equality]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ imp_res_tac evaluate_exps_len_eq
      \\ gvs [UNZIP_MAP]
      \\ gvs [pop_locals_def, safe_drop_def, push_locals_len]
      \\ gvs [push_locals_def])
  \\ gvs [evaluate_exp_def, unuse_old_def, use_old_def, restore_caller_def, unuse_prev_def, use_prev_def, unset_prev_def, set_prev_def, unuse_prev_heap_def, use_prev_heap_def, unuse_old_heap_def, use_old_heap_def, set_up_call_def, dec_clock_def, AllCaseEqs]
  \\ simp_ [state_component_equality])

/- HOL4: (∀s env e s' r. evaluate_exp s env e = (s',r) ⇒ MAP FST s'.locals = MAP FST s.locals) ∧
  ∀s env es s' r. evaluate_exps s env es = (s',r) ⇒ MAP FST s'.locals = MAP FST s.locals -/
theorem evaluate_exp_locals :
    (∀ (s : state) (env : sem_env) (e : exp) (s' : state) (r : exp_result value),
        evaluate_exp s env e = (s', r) → MAP Prod.fst (state.locals s') = MAP Prod.fst (state.locals s)) ∧
      ∀ (s : state) (env : sem_env) (es : List exp) (s' : state) (r : exp_result (List value)),
        evaluate_exps s env es = (s', r) → MAP Prod.fst (state.locals s') = MAP Prod.fst (state.locals s) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs [])

/- HOL4: ∀s env e. evaluate_rhs_exp s env e = (s',r) ⇒ MAP FST s'.locals = MAP FST s.locals -/
theorem evaluate_rhs_exp_locals (s' : state) (r : exp_result value) (s : state) (env : sem_env) (e : rhs_exp) :
    evaluate_rhs_exp s env e = (s', r) → MAP Prod.fst (state.locals s') = MAP Prod.fst (state.locals s) := by
  hol4 ⟨s env e⟩ (Cases_on e
  \\ rpt strip_tac
  \\ gvs [evaluate_rhs_exp_def, alloc_array_def, AllCaseEqs]
  \\ imp_res_tac evaluate_exp_locals
  \\ gvs [])

/- HOL4: ∀s env es s' r. evaluate_rhs_exps s env es = (s',r) ⇒ MAP FST s'.locals = MAP FST s.locals -/
theorem evaluate_rhs_exps_locals (s : state) (env : sem_env) (es : List rhs_exp) (s' : state) (r : exp_result (List value)) :
    evaluate_rhs_exps s env es = (s', r) → MAP Prod.fst (state.locals s') = MAP Prod.fst (state.locals s) := by
  hol4 ⟨s env es s' r⟩ (Induct_on es
  \\ rpt strip_tac
  \\ gvs [evaluate_rhs_exps_def, AllCaseEqs]
  \\ imp_res_tac evaluate_rhs_exp_locals
  \\ gvs []
  \\ res_tac
  \\ gvs [])

/- HOL4: ∀locals var val locals'. update_local_aux locals var val = SOME locals' ⇒ MAP FST locals = MAP FST locals' -/
theorem update_local_aux_locals {α β : Type} [Nonempty α] [Nonempty β] (locals : List (α × Option β)) (var : α) (val : β) (locals' : List (α × Option β)) :
    update_local_aux locals var val = some locals' → MAP Prod.fst locals = MAP Prod.fst locals' := by
  hol4 ⟨locals var val locals'⟩ (Induct_on locals
  \\ rpt strip_tac
  \\ gvs [update_local_aux_def]
  \\ PairCases_on h
  \\ gvs [update_local_aux_def, AllCaseEqs]
  \\ res_tac)

/- HOL4: ∀s var val s'. update_local s var val = SOME s' ⇒ MAP FST s'.locals = MAP FST s.locals -/
theorem update_local_locals (s : state) (var : mlstring) (val : value) (s' : state) :
    update_local s var val = some s' → MAP Prod.fst (state.locals s') = MAP Prod.fst (state.locals s) := by
  hol4 ⟨s var val s'⟩ (rpt strip_tac
  \\ gvs [update_local_def, AllCaseEqs]
  \\ imp_res_tac update_local_aux_locals
  \\ gvs [])

/- HOL4: ∀s env lhs rhs s' r. assign_value s env lhs rhs = (s',r) ⇒ MAP FST s'.locals = MAP FST s.locals -/
theorem assign_value_locals (s : state) (env : sem_env) (lhs : lhs_exp) (rhs : value) (s' : state) (r : stmt_result) :
    assign_value s env lhs rhs = (s', r) → MAP Prod.fst (state.locals s') = MAP Prod.fst (state.locals s) := by
  hol4 ⟨s env lhs rhs s' r⟩ (Cases_on lhs
  \\ rpt strip_tac
  \\ gvs [assign_value_def, update_array_def, AllCaseEqs]
  \\ imp_res_tac evaluate_exp_locals
  \\ imp_res_tac update_local_locals
  \\ gvs [])

/- HOL4: ∀s env lhss vals s' r. assign_values s env lhss vals = (s',r) ⇒ MAP FST s'.locals = MAP FST s.locals -/
theorem assign_values_locals (s : state) (env : sem_env) (lhss : List lhs_exp) (vals : List value) (s' : state) (r : stmt_result) :
    assign_values s env lhss vals = (s', r) → MAP Prod.fst (state.locals s') = MAP Prod.fst (state.locals s) := by
  hol4 ⟨s env lhss vals s' r⟩ (Induct_on lhss
  \\ Cases_on vals
  \\ rpt strip_tac
  \\ gvs [assign_values_def, AllCaseEqs]
  \\ imp_res_tac assign_value_locals
  \\ gvs []
  \\ res_tac
  \\ gvs [])

/- HOL4: xs = x::xs' ⇒ 1 ≤ LENGTH xs -/
theorem CONS_LENGTH {α : Type} [Nonempty α] (xs : List α) (x : α) (xs' : List α) :
    xs = x :: xs' → 1 ≤ LENGTH xs := by
  hol4 ⟨⟩ (gvs [])

/- HOL4: ∀s env stmt s' r. evaluate_stmt s env stmt = (s',r) ⇒ MAP FST s'.locals = MAP FST s.locals -/
theorem evaluate_stmt_locals (s : state) (env : sem_env) (stmt : statement) (s' : state) (r : stmt_result) :
    evaluate_stmt s env stmt = (s', r) → MAP Prod.fst (state.locals s') = MAP Prod.fst (state.locals s) := by
  hol4 ⟨s env stmt s' r⟩ (recInduct evaluate_stmt_ind
  \\ rpt strip_tac
  >~ [(Dec _ _)]
  >- (gvs [evaluate_stmt_def, declare_local_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [pop_locals_def, safe_drop_def, AllCaseEqs])
  \\ gvs [evaluate_stmt_def, dec_clock_def, restore_caller_def, set_up_call_def, AllCaseEqs]
  \\ imp_res_tac evaluate_exp_locals
  \\ imp_res_tac assign_values_locals
  \\ imp_res_tac evaluate_rhs_exps_locals
  \\ gvs [])

/- HOL4: helper -/
theorem eval_forall_eq_timeout {α β γ : Type} (dom : α → Prop) (f : α → β × exp_result value) (g : α → γ × exp_result value) :
    dafny_semanticPrimitives.eval_forall dom f ≠ exp_result.Rerr error_result.Rtimeout →
      (∀ v, dom v → (f v).2 ≠ exp_result.Rerr error_result.Rtimeout → (g v).2 = (f v).2) →
        dafny_semanticPrimitives.eval_forall dom g = dafny_semanticPrimitives.eval_forall dom f := by
  intro h H
  by_cases hf : ∃ v, IN v dom ∧ (f v).2 = exp_result.Rerr error_result.Rfail
  · obtain ⟨v, hv, e⟩ := hf
    have eg : (g v).2 = exp_result.Rerr error_result.Rfail := (H v hv (by simp [e])).trans e
    unfold dafny_semanticPrimitives.eval_forall; rw [if_pos ⟨v, hv, eg⟩, if_pos ⟨v, hv, e⟩]
  · have eq : ∀ v, IN v dom → (g v).2 = (f v).2 := fun v hv => H v hv fun t => h (by
      unfold dafny_semanticPrimitives.eval_forall; rw [if_neg hf, if_pos ⟨v, hv, t⟩])
    have e1 : ∀ t, (∃ v, IN v dom ∧ (g v).2 = t) = (∃ v, IN v dom ∧ (f v).2 = t) := fun t =>
      propext (exists_congr fun v => and_congr_right fun hv => by rw [eq v hv])
    have e2 : ∀ t, (∀ v, IN v dom → (g v).2 = t) = (∀ v, IN v dom → (f v).2 = t) := fun t =>
      propext (forall_congr' fun v => imp_congr_right fun hv => by rw [eq v hv])
    unfold dafny_semanticPrimitives.eval_forall
    simp only [e1, e2]

/- HOL4: (∀s env e s' r extra.
     evaluate_exp s env e = (s',r) ∧ r ≠ Rerr Rtimeout ⇒
     evaluate_exp (s with clock := s.clock + extra) env e = (s' with clock := s'.clock + extra,r)) ∧
  ∀s env es s' r extra.
    evaluate_exps s env es = (s',r) ∧ r ≠ Rerr Rtimeout ⇒
    evaluate_exps (s with clock := s.clock + extra) env es = (s' with clock := s'.clock + extra,r) -/
theorem evaluate_exp_add_to_clock :
    (∀ (s : state) (env : sem_env) (e : exp) (s' : state) (r : exp_result value) (extra : Nat),
        evaluate_exp s env e = (s', r) ∧ ¬r = exp_result.Rerr error_result.Rtimeout →
          evaluate_exp { s with clock := state.clock s + extra } env e =
            ({ s' with clock := state.clock s' + extra }, r)) ∧
      ∀ (s : state) (env : sem_env) (es : List exp) (s' : state) (r : exp_result (List value)) (extra : Nat),
        evaluate_exps s env es = (s', r) ∧ ¬r = exp_result.Rerr error_result.Rtimeout →
          evaluate_exps { s with clock := state.clock s + extra } env es =
            ({ s' with clock := state.clock s' + extra }, r) := by
  hol4 ⟨⟩ (recInduct evaluate_exp_ind
  \\ rpt strip_tac
  >~ [(ForallHeap _ _)]
  >- (gvs [evaluate_exp_def]
   \\ namedCases_on (evaluate_exps st env mods) ["s₁ r₁"]
   \\ gvs []
   \\ hol_have (r₁ ≠ exp_result.Rerr error_result.Rtimeout) by_ ((CCONTR_TAC \\ pop_assum assume_tac)
    \\ gvs [])
   \\ first_x_assum (qspecl_then [extra] assume_tac)
   \\ namedCases_on (r₁) ["vs", "err"]
   \\ gvs []
   \\ CASE_TAC
   \\ gvs []
   \\ irule eval_forall_eq_timeout
   \\ gvs []
   \\ (qx_gen_tac hs \\ rpt strip_tac)
   \\ namedCases_on (evaluate_exp ({ s₁ with heap := hs }) env body) ["s₂ r₂"]
   \\ first_x_assum drule
   \\ gvs []
   \\ disch_then (qspecl_then [extra] mp_tac)
   \\ gvs [])
  >~ [(Forall (_, _) _)]
  >- (gvs [evaluate_exp_def]
      \\ irule eval_forall_eq_timeout
      \\ gvs []
      \\ (qx_gen_tac v
          \\ rpt strip_tac)
      \\ namedCases_on (evaluate_exp (push_local s' vn v) env e) ["s₂ r₂"]
      \\ first_x_assum drule
      \\ gvs []
      \\ disch_then (qspecl_then [extra] mp_tac)
      \\ gvs [push_local_def])
  >~ [(Let _ _)]
  >- (gvs [evaluate_exp_def]
      \\ pairarg_tac
      \\ gvs []
      \\ CASE_TAC
      \\ gvs []
      \\ namedCases_on (evaluate_exps st env rhss) ["s₁ r₁"]
      \\ gvs []
      \\ hol_have (r₁ ≠ exp_result.Rerr error_result.Rtimeout) by_
           ((CCONTR_TAC
             \\ pop_assum assume_tac)
            \\ gvs [])
      \\ namedCases_on (r₁) ["vs", "err"]
      \\ gvs []
      \\ first_x_assum (qspecl_then [extra] assume_tac)
      \\ namedCases_on (evaluate_exp (push_locals s₁ (ZIP (names, vs))) env body) ["s₃ r₂"]
      \\ gvs []
      \\ imp_res_tac evaluate_exps_len_eq
      \\ gvs [UNZIP_MAP]
      \\ hol_have (LENGTH vars ≤ LENGTH s₃.locals) by_
           (imp_res_tac evaluate_exp_with_clock
            \\ gvs [push_locals_def, LENGTH_ZIP])
      \\ gvs [pop_locals_def, safe_drop_def, push_locals_def]
      \\ gvs [LENGTH_ZIP]
      \\ simp_ [])
  >~ [(FunCall _ _)]
  >- (gvs [evaluate_exp_def, set_up_call_def, restore_caller_def, dec_clock_def, AllCaseEqs]
      \\ hol_have (st₁.clock ≠ 0 → st₁.clock + extra - 1 = st₁.clock - 1 + extra) by_ (decide_tac)
      \\ gvs [])
  >~ [(exp.Old _)]
  >- (gvs [evaluate_exp_def, use_old_def, unuse_old_def, AllCaseEqs])
  >~ [(OldHeap _)]
  >- (gvs [evaluate_exp_def, use_old_heap_def, unuse_old_heap_def, AllCaseEqs])
  >~ [(exp.Prev _)]
  >- (gvs [evaluate_exp_def, use_prev_def, unuse_prev_def, AllCaseEqs])
  >~ [(PrevHeap _)]
  >- (gvs [evaluate_exp_def, use_prev_heap_def, unuse_prev_heap_def, AllCaseEqs])
  >~ [(SetPrev _)]
  >- (gvs [evaluate_exp_def, set_prev_def, unset_prev_def, AllCaseEqs])
  >~ [(ArrSel _ _)]
  >- (gvs [evaluate_exp_def, index_array_def, AllCaseEqs])
  \\ gvs [evaluate_exp_def, AllCaseEqs])

/- HOL4: ∀s env lhs val s' r extra.
    assign_value s env lhs val = (s',r) ∧ r ≠ Rstop (Serr Rtimeout) ⇒
    assign_value (s with clock := s.clock + extra) env lhs val = (s' with clock := s'.clock + extra,r) -/
theorem assign_value_add_to_clock (s : state) (env : sem_env) (lhs : lhs_exp) (val : value) (s' : state) (r : stmt_result) (extra : Nat) :
    assign_value s env lhs val = (s', r) ∧ ¬r = stmt_result.Rstop (stop.Serr error_result.Rtimeout) →
      assign_value { s with clock := state.clock s + extra } env lhs val =
        ({ s' with clock := state.clock s' + extra }, r) := by
  hol4 ⟨s env lhs val s' r extra⟩ (Cases_on lhs
  \\ rpt strip_tac
  >~ [(VarLhs)]
  >- (gvs [assign_value_def, AllCaseEqs]
      >- (drule update_local_none_with_clock
          \\ simp_ [])
      \\ imp_res_tac update_local_some_clock_eq
      \\ drule update_local_some_with_clock
      \\ gvs [])
  >~ [(ArrSelLhs _ _)]
  >- (gvs [assign_value_def]
   \\ namedCases_on (evaluate_exp s env e) ["s₁ r₁"]
   \\ gvs []
   \\ drule evaluate_exp_with_clock
   \\ disch_then (choose ck assume_tac)
   \\ gvs []
   \\ hol_have (r₁ ≠ exp_result.Rerr error_result.Rtimeout) by_ (gvs [AllCaseEqs])
   \\ drule evaluate_exp_add_to_clock
   \\ simp_ []
   \\ disch_then (qspecl_then [extra] assume_tac)
   \\ simp_ []
   \\ namedCases_on (r₁) ["arr_v", "err"]
   \\ gvs []
   \\ namedCases_on (evaluate_exp ({ s with clock := ck' }) env e') ["s₂ r₂"]
   \\ gvs []
   \\ drule evaluate_exp_with_clock
   \\ disch_then (choose ck₁ assume_tac)
   \\ gvs []
   \\ hol_have (r₂ ≠ exp_result.Rerr error_result.Rtimeout) by_ (gvs [AllCaseEqs])
   \\ drule evaluate_exp_add_to_clock
   \\ simp_ []
   \\ disch_then (qspecl_then [extra] assume_tac)
   \\ simp_ []
   \\ namedCases_on (r₂) ["idx_v", "err"]
   \\ gvs []
   \\ gvs [AllCaseEqs]
   >- (drule update_array_none_with_clock
    \\ simp_ [])
   \\ imp_res_tac update_array_some_clock_eq
   \\ drule update_array_some_with_clock
   \\ gvs []))

/- HOL4: ∀s env lhss vals s' r extra.
    assign_values s env lhss vals = (s',r) ∧ r ≠ Rstop (Serr Rtimeout) ⇒
    assign_values (s with clock := s.clock + extra) env lhss vals = (s' with clock := s'.clock + extra,r) -/
theorem assign_values_add_to_clock (s : state) (env : sem_env) (lhss : List lhs_exp) (vals : List value) (s' : state) (r : stmt_result) (extra : Nat) :
    assign_values s env lhss vals = (s', r) ∧ ¬r = stmt_result.Rstop (stop.Serr error_result.Rtimeout) →
      assign_values { s with clock := state.clock s + extra } env lhss vals =
        ({ s' with clock := state.clock s' + extra }, r) := by
  hol4 ⟨s env lhss vals s' r extra⟩ (Induct_on lhss
  \\ Cases_on vals
  \\ rpt strip_tac
  \\ gvs [assign_values_def, AllCaseEqs]
  \\ imp_res_tac assign_value_add_to_clock
  \\ gvs [])

/- HOL4: ∀s env e s' r extra.
    evaluate_rhs_exp s env e = (s',r) ∧ r ≠ Rerr Rtimeout ⇒
    evaluate_rhs_exp (s with clock := s.clock + extra) env e = (s' with clock := s'.clock + extra,r) -/
theorem evaluate_rhs_exp_add_to_clock (s : state) (env : sem_env) (e : rhs_exp) (s' : state) (r : exp_result value) (extra : Nat) :
    evaluate_rhs_exp s env e = (s', r) ∧ ¬r = exp_result.Rerr error_result.Rtimeout →
      evaluate_rhs_exp { s with clock := state.clock s + extra } env e = ({ s' with clock := state.clock s' + extra }, r) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ namedCases_on (e) ["e₀", "e₁ e₂ t₁"]
  >~ [(ExpRhs _)]
  >- (gvs [evaluate_rhs_exp_def]
      \\ imp_res_tac evaluate_exp_add_to_clock
      \\ gvs [])
  >~ [(ArrAlloc _ _ _)]
  >- (gvs [evaluate_rhs_exp_def]
   \\ namedCases_on (evaluate_exp s env e₁) ["s₁ r₁"]
   \\ gvs []
   \\ drule evaluate_exp_with_clock
   \\ disch_then (choose ck assume_tac)
   \\ gvs []
   \\ hol_have (r₁ ≠ exp_result.Rerr error_result.Rtimeout) by_ (gvs [AllCaseEqs])
   \\ drule evaluate_exp_add_to_clock
   \\ simp_ []
   \\ disch_then (qspecl_then [extra] assume_tac)
   \\ simp_ []
   \\ namedCases_on (r₁) ["len_v", "err"]
   \\ gvs []
   \\ namedCases_on (evaluate_exp ({ s with clock := ck' }) env e₂) ["s₂ r₂"]
   \\ gvs []
   \\ drule evaluate_exp_with_clock
   \\ disch_then (choose ck₁ assume_tac)
   \\ gvs []
   \\ hol_have (r₂ ≠ exp_result.Rerr error_result.Rtimeout) by_ (gvs [AllCaseEqs])
   \\ drule evaluate_exp_add_to_clock
   \\ simp_ []
   \\ disch_then (qspecl_then [extra] assume_tac)
   \\ simp_ []
   \\ namedCases_on (r₂) ["init_v", "err"]
   \\ gvs []
   \\ gvs [AllCaseEqs]
   >- (drule alloc_array_none_with_clock
    \\ simp_ [])
   \\ imp_res_tac alloc_array_some_clock_eq
   \\ drule alloc_array_some_with_clock
   \\ simp_ []))

/- HOL4: ∀s env es s' r extra.
    evaluate_rhs_exps s env es = (s',r) ∧ r ≠ Rerr Rtimeout ⇒
    evaluate_rhs_exps (s with clock := s.clock + extra) env es = (s' with clock := s'.clock + extra,r) -/
theorem evaluate_rhs_exps_add_to_clock (s : state) (env : sem_env) (es : List rhs_exp) (s' : state) (r : exp_result (List value)) (extra : Nat) :
    evaluate_rhs_exps s env es = (s', r) ∧ ¬r = exp_result.Rerr error_result.Rtimeout →
      evaluate_rhs_exps { s with clock := state.clock s + extra } env es =
        ({ s' with clock := state.clock s' + extra }, r) := by
  hol4 ⟨s env es s' r extra⟩ (Induct_on es
  \\ gvs [evaluate_rhs_exps_def]
  \\ (qx_gen_tac e
      \\ qx_gen_tac s
      \\ qx_gen_tac env
      \\ qx_gen_tac s'
      \\ qx_gen_tac r
      \\ qx_gen_tac extra)
  \\ rpt strip_tac
  \\ namedCases_on (evaluate_rhs_exp s env e) ["s₁ r₁"]
  \\ gvs []
  \\ hol_have (r₁ ≠ exp_result.Rerr error_result.Rtimeout) by_ (gvs [AllCaseEqs])
  \\ drule evaluate_rhs_exp_add_to_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [extra] assume_tac)
  \\ Cases_on (r₁)
  \\ gvs []
  \\ namedCases_on (evaluate_rhs_exps s₁ env es) ["s₂ r₂"]
  \\ gvs []
  \\ hol_have (r₂ ≠ exp_result.Rerr error_result.Rtimeout) by_ (gvs [AllCaseEqs])
  \\ first_x_assum drule
  \\ simp_ []
  \\ Cases_on (r₂)
  \\ gvs [])

/- HOL4: ∀s env stmt s' r extra.
    evaluate_stmt s env stmt = (s',r) ∧ r ≠ Rstop (Serr Rtimeout) ⇒
    evaluate_stmt (s with clock := s.clock + extra) env stmt = (s' with clock := s'.clock + extra,r) -/
theorem evaluate_stmt_add_to_clock (s : state) (env : sem_env) (stmt : statement) (s' : state) (r : stmt_result) (extra : Nat) :
    evaluate_stmt s env stmt = (s', r) ∧ ¬r = stmt_result.Rstop (stop.Serr error_result.Rtimeout) →
      evaluate_stmt { s with clock := state.clock s + extra } env stmt = ({ s' with clock := state.clock s' + extra }, r) := by
  hol4 ⟨s env stmt s' r extra⟩ (recInduct evaluate_stmt_ind
  \\ rpt strip_tac
  >~ [(Skip)]
  >- (gvs [evaluate_stmt_def])
  >~ [(Assert e)]
  >- (gvs [evaluate_stmt_def]
      \\ namedCases_on (evaluate_exp st₀ env e) ["s₁ r₁"]
      \\ gvs []
      \\ hol_have (r₁ ≠ exp_result.Rerr error_result.Rtimeout) by_
           ((CCONTR_TAC
             \\ pop_assum assume_tac)
            \\ gvs [])
      \\ drule evaluate_exp_add_to_clock
      \\ simp_ []
      \\ disch_then (qspecl_then [extra] assume_tac)
      \\ gvs [AllCaseEqs])
  >~ [(Then stmt₁ stmt₂)]
  >- (gvs [evaluate_stmt_def]
      \\ namedCases_on (evaluate_stmt st₀ env stmt₁) ["s₁ r₁"]
      \\ gvs []
      \\ hol_have (r₁ ≠ stmt_result.Rstop (stop.Serr error_result.Rtimeout)) by_
           ((CCONTR_TAC
             \\ pop_assum assume_tac)
            \\ gvs [])
      \\ first_x_assum (qspecl_then [extra] assume_tac)
      \\ Cases_on (r₁)
      \\ gvs [])
  >~ [(If tst thn els)]
  >- (gvs [evaluate_stmt_def]
      \\ namedCases_on (evaluate_exp st₀ env tst) ["s₂ r₁"]
      \\ gvs []
      \\ hol_have (r₁ ≠ exp_result.Rerr error_result.Rtimeout) by_
           (Cases_on (r₁)
            \\ gvs [])
      \\ drule evaluate_exp_add_to_clock
      \\ simp_ []
      \\ disch_then (qspecl_then [extra] assume_tac)
      \\ namedCases_on (r₁) ["tst_v", "err"]
      \\ gvs []
      \\ gvs [AllCaseEqs])
  >~ [(Dec _ _)]
  >- (gvs [evaluate_stmt_def]
      \\ namedCases_on (evaluate_stmt (dafny_semanticPrimitives.declare_local st₀ «local».fst) env scope) ["s₂ r₁"]
      \\ gvs []
      \\ hol_have (s₂.locals ≠ []) by_ ((CCONTR_TAC
                                         \\ pop_assum assume_tac)
                                        \\ imp_res_tac evaluate_stmt_locals
                                        \\ gvs [declare_local_def])
      \\ imp_res_tac pop_local_some
      \\ gvs []
      \\ first_x_assum (qspecl_then [extra] assume_tac)
      \\ gvs [declare_local_with_clock]
      \\ imp_res_tac pop_locals_some_clock
      \\ simp_ [state_component_equality]
      \\ imp_res_tac pop_locals_clock_eq
      \\ simp_ [])
  >~ [(Assign ass)]
  >- (gvs [evaluate_stmt_def]
      \\ namedCases_on (evaluate_rhs_exps st₀ env (MAP Prod.snd ass)) ["s₁ r₁"]
      \\ gvs []
      \\ hol_have (r₁ ≠ exp_result.Rerr error_result.Rtimeout) by_
           (Cases_on (r₁)
            \\ gvs [])
      \\ drule evaluate_rhs_exps_add_to_clock
      \\ simp_ []
      \\ disch_then (qspecl_then [extra] assume_tac)
      \\ simp_ []
      \\ namedCases_on (r₁) ["vals", "err"]
      \\ gvs []
      \\ drule assign_values_add_to_clock
      \\ simp_ [])
  >~ [(While _ _ _ _ _)]
  >- (gvs [evaluate_stmt_def]
   \\ Cases_on (st₀.clock = 0)
   \\ gvs []
   \\ gvs [dec_clock_def]
   \\ hol_have (st₀.clock + extra - 1 = st₀.clock - 1 + extra) by_ (decide_tac)
   \\ gvs []
   \\ namedCases_on (evaluate_exp ({ st₀ with clock := st₀.clock - 1 }) env guard) ["s₂ r₁"]
   \\ gvs []
   \\ drule evaluate_exp_with_clock
   \\ disch_then (choose ck assume_tac)
   \\ gvs []
   \\ hol_have (r₁ ≠ exp_result.Rerr error_result.Rtimeout) by_ (Cases_on (r₁)
    \\ gvs [])
   \\ drule evaluate_exp_add_to_clock
   \\ simp_ []
   \\ disch_then (qspecl_then [extra] assume_tac)
   \\ namedCases_on (r₁) ["grd_v", "err"]
   \\ gvs []
   \\ CASE_TAC
   \\ gvs []
   \\ CASE_TAC
   \\ gvs []
   \\ namedCases_on (evaluate_stmt ({ st₀ with clock := ck' }) env body) ["s₃ r₂"]
   \\ gvs []
   \\ hol_have (r₂ ≠ stmt_result.Rstop (stop.Serr error_result.Rtimeout)) by_ (Cases_on (r₂)
    \\ gvs [])
   \\ fs []
   \\ Cases_on (r₂)
   \\ gvs [])
  >~ [(Print e t)]
  >- (gvs [evaluate_stmt_def]
      \\ namedCases_on (evaluate_exp st₀ env e) ["s₁ r₁"]
      \\ gvs []
      \\ drule evaluate_exp_with_clock
      \\ disch_then (choose ck assume_tac)
      \\ gvs []
      \\ hol_have (r₁ ≠ exp_result.Rerr error_result.Rtimeout) by_
           (Cases_on (r₁)
            \\ gvs [])
      \\ drule evaluate_exp_add_to_clock
      \\ simp_ []
      \\ disch_then (qspecl_then [extra] assume_tac)
      \\ gvs []
      \\ namedCases_on (r₁) ["v", "err"]
      \\ gvs []
      \\ CASE_TAC
      \\ gvs [])
  >~ [(MetCall lhss name args)]
  >- (gvs [evaluate_stmt_def]
   \\ namedCases_on (get_member name env.prog) ["", "mem₁"]
   \\ gvs []
   \\ namedCases_on (mem₁) ["name₁ ins req ens reads decrs outs mods body", "name₁ ins res_t req reads decrs body"]
   \\ gvs []
   \\ namedCases_on (evaluate_exps st₀ env args) ["s₁ r₁"]
   \\ gvs []
   \\ drule evaluate_exp_with_clock
   \\ disch_then (choose ck assume_tac)
   \\ gvs []
   \\ hol_have (r₁ ≠ exp_result.Rerr error_result.Rtimeout) by_ (Cases_on (r₁)
    \\ gvs [])
   \\ drule evaluate_exp_add_to_clock
   \\ simp_ []
   \\ disch_then (qspecl_then [extra] assume_tac)
   \\ gvs []
   \\ namedCases_on (r₁) ["in_vs", "err"]
   \\ gvs []
   \\ namedCases_on (set_up_call ({ st₀ with clock := ck' }) (MAP Prod.fst ins) in_vs (MAP Prod.fst outs)) ["", "s₂"]
   \\ gvs []
   >- (drule set_up_call_none_with_clock
    \\ simp_ [])
   \\ drule set_up_call_clock_eq
   \\ strip_tac
   \\ gvs []
   \\ drule set_up_call_some_with_clock
   \\ disch_then (qspecl_then [s₂.clock + extra] assume_tac)
   \\ gvs []
   \\ Cases_on (s₂.clock = 0)
   \\ gvs []
   \\ gvs [dec_clock_def]
   \\ hol_have (s₂.clock + extra - 1 = s₂.clock - 1 + extra) by_ (decide_tac)
   \\ gvs []
   \\ namedCases_on (evaluate_stmt ({ s₂ with clock := s₂.clock - 1 }) env body) ["s₃ r₃"]
   \\ gvs []
   \\ hol_have (r₃ ≠ stmt_result.Rstop (stop.Serr error_result.Rtimeout)) by_ (gvs [AllCaseEqs])
   \\ fs []
   \\ namedCases_on (r₃) ["", "stp"]
   \\ gvs []
   \\ gvs [restore_caller_cur_with_clock, restore_caller_prev_with_clock]
   \\ reverse (Cases_on stp)
   \\ gvs []
   \\ namedCases_on (OPT_MMAP (read_local s₃.locals) (MAP Prod.fst outs)) ["", "out_vs"]
   \\ gvs []
   \\ CASE_TAC
   \\ gvs [dafny_semanticPrimitives.restore_caller]
   \\ TRY (drule assign_values_add_to_clock)
   \\ simp_ [])
  >~ [(Return)]
  >- (gvs [evaluate_stmt_def]))

/- HOL4: assign_value st env lhs v = (st',r) ⇒
  st'.locals_old = st.locals_old ∧ st'.heap_old = st.heap_old ∧ st'.locals_prev = st.locals_prev ∧
  st'.heap_prev = st.heap_prev -/
theorem assign_value_const (st : state) (env : sem_env) (lhs : lhs_exp) (v : value) (st' : state) (r : stmt_result) :
    assign_value st env lhs v = (st', r) →
      state.locals_old st' = state.locals_old st ∧
        state.heap_old st' = state.heap_old st ∧
          state.locals_prev st' = state.locals_prev st ∧ state.heap_prev st' = state.heap_prev st := by
  hol4 ⟨⟩ (strip_tac
  \\ Cases_on lhs
  \\ gvs [assign_value_def, update_local_def, update_array_def, AllCaseEqs]
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs [])

/- HOL4: ∀lhss vs st env st'.
    assign_values st env lhss vs = (st',r) ⇒
    st'.locals_old = st.locals_old ∧ st'.heap_old = st.heap_old ∧ st'.locals_prev = st.locals_prev ∧
    st'.heap_prev = st.heap_prev -/
theorem assign_values_const (r : stmt_result) (lhss : List lhs_exp) (vs : List value) (st : state) (env : sem_env) (st' : state) :
    assign_values st env lhss vs = (st', r) →
      state.locals_old st' = state.locals_old st ∧
        state.heap_old st' = state.heap_old st ∧
          state.locals_prev st' = state.locals_prev st ∧ state.heap_prev st' = state.heap_prev st := by
  hol4 ⟨lhss vs st env st'⟩ (Induct
  \\ namedCases_on (vs) ["", "v vs₁"]
  \\ simp_ [assign_values_def]
  \\ rpt gen_tac
  \\ strip_tac
  \\ gvs [AllCaseEqs]
  \\ imp_res_tac assign_value_const
  \\ res_tac
  \\ gvs [])

/- HOL4: evaluate_rhs_exp st env rhs = (st',r) ⇒
  st'.locals_old = st.locals_old ∧ st'.heap_old = st.heap_old ∧ st'.locals_prev = st.locals_prev ∧
  st'.heap_prev = st.heap_prev -/
theorem evaluate_rhs_exp_const (st : state) (env : sem_env) (rhs : rhs_exp) (st' : state) (r : exp_result value) :
    evaluate_rhs_exp st env rhs = (st', r) →
      state.locals_old st' = state.locals_old st ∧
        state.heap_old st' = state.heap_old st ∧
          state.locals_prev st' = state.locals_prev st ∧ state.heap_prev st' = state.heap_prev st := by
  hol4 ⟨⟩ (strip_tac
  \\ Cases_on rhs
  \\ gvs [evaluate_rhs_exp_def, alloc_array_def, AllCaseEqs]
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs [])

/- HOL4: ∀rhss st st' env r.
    evaluate_rhs_exps st env rhss = (st',r) ⇒
    st'.locals_old = st.locals_old ∧ st'.heap_old = st.heap_old ∧ st'.locals_prev = st.locals_prev ∧
    st'.heap_prev = st.heap_prev -/
theorem evaluate_rhs_exps_const (rhss : List rhs_exp) (st : state) (st' : state) (env : sem_env) (r : exp_result (List value)) :
    evaluate_rhs_exps st env rhss = (st', r) →
      state.locals_old st' = state.locals_old st ∧
        state.heap_old st' = state.heap_old st ∧
          state.locals_prev st' = state.locals_prev st ∧ state.heap_prev st' = state.heap_prev st := by
  hol4 ⟨rhss st st' env r⟩ (Induct
  \\ gvs [evaluate_rhs_exps_def]
  \\ rpt gen_tac
  \\ strip_tac
  \\ gvs [AllCaseEqs]
  \\ res_tac
  \\ imp_res_tac evaluate_rhs_exp_const
  \\ gvs [])

/- HOL4: ∀st env stmt st' r.
    evaluate_stmt st env stmt = (st',r) ⇒
    st'.locals_old = st.locals_old ∧ st'.heap_old = st.heap_old ∧ st'.locals_prev = st.locals_prev ∧
    st'.heap_prev = st.heap_prev -/
theorem evaluate_stmt_const (st : state) (env : sem_env) (stmt : statement) (st' : state) (r : stmt_result) :
    evaluate_stmt st env stmt = (st', r) →
      state.locals_old st' = state.locals_old st ∧
        state.heap_old st' = state.heap_old st ∧
          state.locals_prev st' = state.locals_prev st ∧ state.heap_prev st' = state.heap_prev st := by
  hol4 ⟨st env stmt st' r⟩ (recInduct evaluate_stmt_ind
  \\ rpt conj_tac
  \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  >~ [(Skip)]
  >- (gvs [evaluate_stmt_def])
  >~ [(Assert e)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [])
  >~ [(Then stmt₁ stmt₂)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs]
      \\ res_tac
      \\ gvs [])
  >~ [(If _ _ _)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ gvs [oneline do_cond_def, AllCaseEqs]
      \\ res_tac
      \\ gvs [])
  >~ [(Dec _ _)]
  >- (gvs [evaluate_stmt_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [pop_locals_def, safe_drop_def, declare_local_def, AllCaseEqs]
      \\ TRY (first_x_assum drule)
      \\ gvs [])
  >~ [(Assign ass)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs]
      \\ imp_res_tac evaluate_rhs_exps_const
      \\ imp_res_tac assign_values_const
      \\ gvs [])
  >~ [(While _ _ _ _ _)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [dec_clock_def])
  >~ [(Print e t)]
  >- (gvs [evaluate_stmt_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs [])
  >~ [(MetCall lhss name args)]
  >- (fs [evaluate_stmt_def, AllCaseEqs]
      \\ imp_res_tac evaluate_exp_with_clock
      \\ gvs []
      \\ imp_res_tac assign_values_const
      \\ gvs []
      \\ gvs [restore_caller_def])
  >~ [(Return)]
  >- (gvs [evaluate_stmt_def]))

/- HOL4: evaluate_exp st₁ env (Old e) = (st₁',Rval v) ∧ st₁.locals_old = st.locals_old ∧ st₁.heap_old = st.heap_old ∧
  st₁.locals_prev = st.locals_prev ∧ st₁.heap_prev = st.heap_prev ⇒
  ∃ck st'. evaluate_exp (st with clock := ck) env (Old e) = (st',Rval v) -/
theorem evaluate_exp_old_Rval_eq (st₁ : state) (env : sem_env) (e : exp) (st₁' : state) (v : value) (st : state) :
    evaluate_exp st₁ env (exp.Old e) = (st₁', exp_result.Rval v) ∧
        state.locals_old st₁ = state.locals_old st ∧
          state.heap_old st₁ = state.heap_old st ∧
            state.locals_prev st₁ = state.locals_prev st ∧ state.heap_prev st₁ = state.heap_prev st →
      ∃ ck st', evaluate_exp { st with clock := ck } env (exp.Old e) = (st', exp_result.Rval v) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [evaluate_exp_def, AllCaseEqs]
  \\ qexists_tac (st₁.clock)
  \\ hol_have (dafny_semanticPrimitives.use_old st₁ =
      dafny_semanticPrimitives.use_old { st with clock := st₁.clock }) by_ (gvs [dafny_semanticPrimitives.use_old, state_component_equality])
  \\ gvs [])

/- HOL4: evaluate_program dfy_ck prog = (s,Rcont) ⇒ has_main prog -/
theorem evaluate_program_rcont_has_main (dfy_ck : Nat) (prog : program) (s : state) :
    evaluate_program dfy_ck prog = (s, stmt_result.Rcont) → has_main prog := by
  hol4 ⟨⟩ (strip_tac
  \\ namedCases_on (prog) ["members"]
  \\ gvs [evaluate_program_def, evaluate_stmt_def, AllCaseEqs]
  \\ simp_ [has_main_def]
  \\ fs [mk_env_def]
  \\ (drule evaluate_exps_len_eq
      \\ disch_then assume_tac)
  \\ gvs []
  \\ gvs [set_up_call_def, safe_zip_def, AllCaseEqs]
  \\ imp_res_tac OPT_MMAP_LENGTH
  \\ gvs [])

end dafny_evaluateProps
