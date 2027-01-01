import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluateDefs
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.Semantics.DafnyProps
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Basis.Pure.Mlstring
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors dafny_semanticPrimitives dafnyProps alist mlstring dafny_ast misc toto mllist alignment arithmetic blast bitstring bag byte combin container list pred_set finite_map rich_list llist option pair sorting relation comparison bit sptree words set_sep indexedLists string machine_ieee integer_word address path res_quan lprefix_lub mergesort
hol4_simps mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def dafny_ast.member_name_def dafny_ast.get_param_names_def mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def dafnyProps.with_same_locals dafnyProps.with_same_clock dafnyProps.declare_local_clock dafnyProps.restore_caller_clock dafny_semanticPrimitives.value_same_type_def dafny_semanticPrimitives.value_has_type_def dafny_semanticPrimitives.lit_to_val_def
set_option hol4.v2 true

namespace dafny_evaluate
set_option autoImplicit false
open HOL
open dafny_ast (bin_op exp lhs_exp member_decl program rhs_exp statement type un_op)
open dafny_semanticPrimitives (all_values declare_local do_bop do_cond do_sc do_uop error_result eval_forall exp_result get_array_len get_locs get_member heap_value index_array lit_to_val pop_locals push_local push_locals read_local restore_caller sc_res sem_env set_prev set_up_call state stmt_result stop unset_prev unuse_old unuse_old_heap unuse_prev unuse_prev_heap use_old use_old_heap use_prev use_prev_heap valid_mod value value_has_type)
open mlstring (mlstring)

/- HOL4: fix_clock st₀ x = (st₁,res) ⇒ st₁.clock ≤ st₀.clock -/
theorem fix_clock_IMP {α : Type} [Nonempty α] (st₀ : state) (x : state × α) (st₁ : state) (res : α) :
    fix_clock st₀ x = (st₁, res) → state.clock st₁ ≤ state.clock st₀ := by
  hol4 ⟨⟩ (Cases_on x
  \\ rw_ [fix_clock_def]
  \\ gvs [])

/- HOL4: (∀st₀ env e st₁ r. evaluate_exp st₀ env e = (st₁,r) ⇒ st₁.clock ≤ st₀.clock) ∧
  ∀st₀ env es st₁ r. evaluate_exps st₀ env es = (st₁,r) ⇒ st₁.clock ≤ st₀.clock -/
theorem evaluate_exp_clock :
    (∀ (st₀ : state) (env : sem_env) (e : exp) (st₁ : state) (r : exp_result value),
        evaluate_exp st₀ env e = (st₁, r) → state.clock st₁ ≤ state.clock st₀) ∧
      ∀ (st₀ : state) (env : sem_env) (es : List exp) (st₁ : state) (r : exp_result (List value)),
        evaluate_exps st₀ env es = (st₁, r) → state.clock st₁ ≤ state.clock st₀ := by
  hol4 ⟨⟩ (conj_tac
  \\ rpt strip_tac
  >- (imp_res_tac Aux.exp_clock)
  \\ imp_res_tac Aux.exps_clock)

/- HOL4: fix_clock st (evaluate_exp st env exp) = evaluate_exp st env exp ∧
  fix_clock st (evaluate_exps st env exps) = evaluate_exps st env exps -/
theorem fix_clock_evaluate_exp (st : state) (env : sem_env) (exp : dafny_ast.exp) (exps : List dafny_ast.exp) :
    fix_clock st (evaluate_exp st env exp) = evaluate_exp st env exp ∧
      fix_clock st (evaluate_exps st env exps) = evaluate_exps st env exps := by
  hol4 ⟨⟩ (Cases_on (evaluate_exp st env exp)
  \\ Cases_on (evaluate_exps st env exps)
  \\ imp_res_tac evaluate_exp_clock
  \\ gvs [fix_clock_def, state_component_equality])

/- HOL4: (∀st l env. evaluate_exp st env (Lit l) = (st,Rval (lit_to_val l))) ∧
  (∀st name env.
     evaluate_exp st env (Var name) = case read_local st.locals name of NONE => (st,Rerr Rfail) | SOME v => (st,Rval v)) ∧
  (∀tst thn st₀ env els.
     evaluate_exp st₀ env (If tst thn els) =
     case evaluate_exp st₀ env tst of
       (st₁,Rval v) => (case do_cond v thn els of NONE => (st₁,Rerr Rfail) | SOME branch => evaluate_exp st₁ env branch)
     | (st₁,Rerr err) => (st₁,Rerr err)) ∧
  (∀uop st₀ env e.
     evaluate_exp st₀ env (UnOp uop e) =
     case evaluate_exp st₀ env e of
       (st₁,Rval v) => (case do_uop uop v of NONE => (st₁,Rerr Rfail) | SOME res => (st₁,Rval res))
     | (st₁,Rerr err) => (st₁,Rerr err)) ∧
  (∀st₀ e₁ e₀ env bop.
     evaluate_exp st₀ env (BinOp bop e₀ e₁) =
     case evaluate_exp st₀ env e₀ of
       (st₁,Rval v₀) =>
         (case do_sc bop v₀ of
            Done v => (st₁,Rval v)
          | Continue =>
            (case evaluate_exp st₁ env e₁ of
               (st₂,Rval v₁) => (case do_bop bop v₀ v₁ of NONE => (st₂,Rerr Rfail) | SOME res => (st₂,Rval res))
             | (st₂,Rerr err) => (st₂,Rerr err))
          | Abort => (st₁,Rerr Rfail))
     | (st₁,Rerr err) => (st₁,Rerr err)) ∧
  (∀st₀ env e.
     evaluate_exp st₀ env (ArrLen e) =
     case evaluate_exp st₀ env e of
       (st₁,Rval v) => (case get_array_len v of NONE => (st₁,Rerr Rfail) | SOME len => (st₁,Rval (IntV (&len))))
     | (st₁,Rerr err) => (st₁,Rerr err)) ∧
  (∀st₀ idx env arr.
     evaluate_exp st₀ env (ArrSel arr idx) =
     case evaluate_exp st₀ env arr of
       (st₁,Rval arr') =>
         (case evaluate_exp st₁ env idx of
            (st₂,Rval idx) => (case index_array st₂ arr' idx of NONE => (st₂,Rerr Rfail) | SOME v => (st₂,Rval v))
          | (st₂,Rerr err) => (st₂,Rerr err))
     | (st₁,Rerr err) => (st₁,Rerr err)) ∧
  (∀st₀ name env args.
     evaluate_exp st₀ env (FunCall name args) =
     case get_member name env.prog of
       NONE => (st₀,Rerr Rfail)
     | SOME (Method v1 v4 v5 v6 v7 v8 v9 v10 v11) => (st₀,Rerr Rfail)
     | SOME (Function v12 ins v14 v15 v16 v17 body) =>
       (let
          in_names = MAP FST ins
        in
          case evaluate_exps st₀ env args of
            (st₁,Rval in_vs) =>
              (case set_up_call st₁ in_names in_vs [] of
                 NONE => (st₁,Rerr Rfail)
               | SOME st₂ =>
                 if st₂.clock = 0 then (restore_caller st₂ st₁,Rerr Rtimeout)
                 else
                   case evaluate_exp (dec_clock st₂) env body of
                     (st₃,Rval v) => (restore_caller st₃ st₁,Rval v)
                   | (st₃,Rerr err) => (restore_caller st₃ st₁,Rerr err))
          | (st₁,Rerr err) => (st₁,Rerr err))) ∧
  (∀vt vn st env e.
     evaluate_exp st env (Forall (vn,vt) e) =
     (let eval v = evaluate_exp (push_local st vn v) env e in (st,eval_forall (all_values vt) eval))) ∧
  (∀st env e. evaluate_exp st env (Old e) = case evaluate_exp (use_old st) env e of (st₁,r) => (unuse_old st₁ st,r)) ∧
  (∀st env e.
     evaluate_exp st env (OldHeap e) = case evaluate_exp (use_old_heap st) env e of (st₁,r) => (unuse_old_heap st₁ st,r)) ∧
  (∀st env e. evaluate_exp st env (Prev e) = case evaluate_exp (use_prev st) env e of (st₁,r) => (unuse_prev st₁ st,r)) ∧
  (∀st env e.
     evaluate_exp st env (PrevHeap e) =
     case evaluate_exp (use_prev_heap st) env e of (st₁,r) => (unuse_prev_heap st₁ st,r)) ∧
  (∀st env e.
     evaluate_exp st env (SetPrev e) = case evaluate_exp (set_prev st) env e of (st₁,r) => (unset_prev st₁ st,r)) ∧
  (∀vars st env body.
     evaluate_exp st env (Let vars body) =
     (let
        (names,rhss) = UNZIP vars
      in
        if ¬ALL_DISTINCT names then (st,Rerr Rfail)
        else
          case evaluate_exps st env rhss of
            (st₁,Rval vs) =>
              (let
                 binds = ZIP (names,vs);
                 len_binds = LENGTH binds;
                 (st₂,res) = evaluate_exp (push_locals st₁ binds) env body
               in
                 case pop_locals len_binds st₂ of NONE => (st₂,Rerr Rfail) | SOME st₃ => (st₃,res))
          | (st₁,Rerr err) => (st₁,Rerr err))) ∧
  (∀st mods env body.
     evaluate_exp st env (ForallHeap mods body) =
     case evaluate_exps st env mods of
       (st₁,Rval vs) =>
         (case get_locs vs of
            NONE => (st₁,Rerr Rfail)
          | SOME locs =>
            (let
               eval hs = evaluate_exp (st₁ with heap := hs) env body
             in
               (st₁,eval_forall (valid_mod st.heap locs) eval)))
     | (st₁,Rerr err) => (st₁,Rerr err)) ∧ (∀st env. evaluate_exps st env [] = (st,Rval [])) ∧
  ∀st₀ es env e.
    evaluate_exps st₀ env (e::es) =
    case evaluate_exp st₀ env e of
      (st₁,Rval v) =>
        (case evaluate_exps st₁ env es of (st₂,Rval vs) => (st₂,Rval (v::vs)) | (st₂,Rerr err) => (st₂,Rerr err))
    | (st₁,Rerr err) => (st₁,Rerr err) -/
theorem evaluate_exp_def :
    (∀ (st : state) (l : dafny_ast.lit) (env : sem_env),
        evaluate_exp st env (exp.Lit l) = (st, exp_result.Rval (lit_to_val l))) ∧
      (∀ (st : state) (name : mlstring) (env : sem_env),
          evaluate_exp st env (exp.Var name) =
            match read_local (state.locals st) name with
            | none => (st, exp_result.Rerr error_result.Rfail)
            | some v => (st, exp_result.Rval v)) ∧
        (∀ (tst thn : exp) (st₀ : state) (env : sem_env) (els : exp),
            evaluate_exp st₀ env (exp.Exp_If tst thn els) =
              match evaluate_exp st₀ env tst with
              | (st₁, v2) =>
                match v2 with
                | .Rval v =>
                  (match do_cond v thn els with
                  | none => (st₁, exp_result.Rerr error_result.Rfail)
                  | some branch => evaluate_exp st₁ env branch)
                | .Rerr err => (st₁, exp_result.Rerr err)) ∧
          (∀ (uop : un_op) (st₀ : state) (env : sem_env) (e : exp),
              evaluate_exp st₀ env (exp.UnOp uop e) =
                match evaluate_exp st₀ env e with
                | (st₁, v2) =>
                  match v2 with
                  | .Rval v =>
                    (match do_uop uop v with
                    | none => (st₁, exp_result.Rerr error_result.Rfail)
                    | some res => (st₁, exp_result.Rval res))
                  | .Rerr err => (st₁, exp_result.Rerr err)) ∧
            (∀ (st₀ : state) (e₁ e₀ : exp) (env : sem_env) (bop : bin_op),
                evaluate_exp st₀ env (exp.BinOp bop e₀ e₁) =
                  match evaluate_exp st₀ env e₀ with
                  | (st₁, v3) =>
                    match v3 with
                    | .Rval v₀ =>
                      (match do_sc bop v₀ with
                      | .Done v => (st₁, exp_result.Rval v)
                      | .Continue =>
                        (match evaluate_exp st₁ env e₁ with
                        | (st₂, v1) =>
                          match v1 with
                          | .Rval v₁ =>
                            (match do_bop bop v₀ v₁ with
                            | none => (st₂, exp_result.Rerr error_result.Rfail)
                            | some res => (st₂, exp_result.Rval res))
                          | .Rerr err => (st₂, exp_result.Rerr err))
                      | .Abort => (st₁, exp_result.Rerr error_result.Rfail))
                    | .Rerr err => (st₁, exp_result.Rerr err)) ∧
              (∀ (st₀ : state) (env : sem_env) (e : exp),
                  evaluate_exp st₀ env (exp.ArrLen e) =
                    match evaluate_exp st₀ env e with
                    | (st₁, v2) =>
                      match v2 with
                      | .Rval v =>
                        (match get_array_len v with
                        | none => (st₁, exp_result.Rerr error_result.Rfail)
                        | some len => (st₁, exp_result.Rval (value.IntV (int_of_num len))))
                      | .Rerr err => (st₁, exp_result.Rerr err)) ∧
                (∀ (st₀ : state) (idx : exp) (env : sem_env) (arr : exp),
                    evaluate_exp st₀ env (exp.ArrSel arr idx) =
                      match evaluate_exp st₀ env arr with
                      | (st₁, v3) =>
                        match v3 with
                        | .Rval arr' =>
                          (match evaluate_exp st₁ env idx with
                          | (st₂, v2) =>
                            match v2 with
                            | .Rval idx =>
                              (match index_array st₂ arr' idx with
                              | none => (st₂, exp_result.Rerr error_result.Rfail)
                              | some v => (st₂, exp_result.Rval v))
                            | .Rerr err => (st₂, exp_result.Rerr err))
                        | .Rerr err => (st₁, exp_result.Rerr err)) ∧
                  (∀ (st₀ : state) (name : mlstring) (env : sem_env) (args : List exp),
                      evaluate_exp st₀ env (exp.FunCall name args) =
                        match get_member name (sem_env.prog env) with
                        | none => (st₀, exp_result.Rerr error_result.Rfail)
                        | some v13 =>
                          match v13 with
                          | .Method _ _ _ _ _ _ _ _ _ => (st₀, exp_result.Rerr error_result.Rfail)
                          | .Function _ ins _ _ _ _ body =>
                            let in_names := MAP Prod.fst ins;
                            match evaluate_exps st₀ env args with
                            | (st₁, v3) =>
                              match v3 with
                              | .Rval in_vs =>
                                (match set_up_call st₁ in_names in_vs [] with
                                | none => (st₁, exp_result.Rerr error_result.Rfail)
                                | some st₂ =>
                                  if state.clock st₂ = 0 then
                                    (restore_caller st₂ st₁, exp_result.Rerr error_result.Rtimeout)
                                  else
                                    match evaluate_exp (dec_clock st₂) env body with
                                    | (st₃, v2) =>
                                      match v2 with
                                      | .Rval v => (restore_caller st₃ st₁, exp_result.Rval v)
                                      | .Rerr err => (restore_caller st₃ st₁, exp_result.Rerr err))
                              | .Rerr err => (st₁, exp_result.Rerr err)) ∧
                    (∀ (vt : type) (vn : mlstring) (st : state) (env : sem_env) (e : exp),
                        evaluate_exp st env (exp.Forall (vn, vt) e) =
                          let eval := fun v => evaluate_exp (push_local st vn v) env e;
                          (st, eval_forall (all_values vt) eval)) ∧
                      (∀ (st : state) (env : sem_env) (e : exp),
                          evaluate_exp st env (exp.Old e) =
                            match evaluate_exp (use_old st) env e with
                            | (st₁, r) => (unuse_old st₁ st, r)) ∧
                        (∀ (st : state) (env : sem_env) (e : exp),
                            evaluate_exp st env (exp.OldHeap e) =
                              match evaluate_exp (use_old_heap st) env e with
                              | (st₁, r) => (unuse_old_heap st₁ st, r)) ∧
                          (∀ (st : state) (env : sem_env) (e : exp),
                              evaluate_exp st env (exp.Prev e) =
                                match evaluate_exp (use_prev st) env e with
                                | (st₁, r) => (unuse_prev st₁ st, r)) ∧
                            (∀ (st : state) (env : sem_env) (e : exp),
                                evaluate_exp st env (exp.PrevHeap e) =
                                  match evaluate_exp (use_prev_heap st) env e with
                                  | (st₁, r) => (unuse_prev_heap st₁ st, r)) ∧
                              (∀ (st : state) (env : sem_env) (e : exp),
                                  evaluate_exp st env (exp.SetPrev e) =
                                    match evaluate_exp (set_prev st) env e with
                                    | (st₁, r) => (unset_prev st₁ st, r)) ∧
                                (∀ (vars : List (mlstring × exp)) (st : state) (env : sem_env) (body : exp),
                                    evaluate_exp st env (exp.Let vars body) =
                                      let (names, rhss) := UNZIP vars;
                                      if ¬ALL_DISTINCT names then (st, exp_result.Rerr error_result.Rfail)
                                      else
                                        match evaluate_exps st env rhss with
                                        | (st₁, v1) =>
                                          match v1 with
                                          | .Rval vs =>
                                            (let binds := ZIP (names, vs);
                                            let len_binds := LENGTH binds;
                                            let (st₂, res) := evaluate_exp (push_locals st₁ binds) env body;
                                            match pop_locals len_binds st₂ with
                                            | none => (st₂, exp_result.Rerr error_result.Rfail)
                                            | some st₃ => (st₃, res))
                                          | .Rerr err => (st₁, exp_result.Rerr err)) ∧
                                  (∀ (st : state) (mods : List exp) (env : sem_env) (body : exp),
                                      evaluate_exp st env (exp.ForallHeap mods body) =
                                        match evaluate_exps st env mods with
                                        | (st₁, v1) =>
                                          match v1 with
                                          | .Rval vs =>
                                            (match get_locs vs with
                                            | none => (st₁, exp_result.Rerr error_result.Rfail)
                                            | some locs =>
                                              let eval := fun hs => evaluate_exp { st₁ with heap := hs } env body;
                                              (st₁, eval_forall (valid_mod (state.heap st) locs) eval))
                                          | .Rerr err => (st₁, exp_result.Rerr err)) ∧
                                    (∀ (st : state) (env : sem_env), evaluate_exps st env [] = (st, exp_result.Rval [])) ∧
                                      ∀ (st₀ : state) (es : List exp) (env : sem_env) (e : exp),
                                        evaluate_exps st₀ env (e :: es) =
                                          match evaluate_exp st₀ env e with
                                          | (st₁, v3) =>
                                            match v3 with
                                            | .Rval v =>
                                              (match evaluate_exps st₁ env es with
                                              | (st₂, v2) =>
                                                match v2 with
                                                | .Rval vs => (st₂, exp_result.Rval (v :: vs))
                                                | .Rerr err => (st₂, exp_result.Rerr err))
                                            | .Rerr err => (st₁, exp_result.Rerr err) := by
  hol4 ⟨⟩ (irule Aux.exp_eqs)

/- HOL4: ∀P0 P1.
    (∀st env l. P0 st env (Lit l)) ∧ (∀st env name. P0 st env (Var name)) ∧
    (∀st₀ env tst thn els.
       (∀st₁ v2 v branch.
          evaluate_exp st₀ env tst = (st₁,v2) ∧ v2 = Rval v ∧ do_cond v thn els = SOME branch ⇒ P0 st₁ env branch) ∧
       P0 st₀ env tst ⇒
       P0 st₀ env (If tst thn els)) ∧ (∀st₀ env uop e. P0 st₀ env e ⇒ P0 st₀ env (UnOp uop e)) ∧
    (∀st₀ env bop e₀ e₁.
       (∀st₁ v3 v₀. evaluate_exp st₀ env e₀ = (st₁,v3) ∧ v3 = Rval v₀ ∧ do_sc bop v₀ = Continue ⇒ P0 st₁ env e₁) ∧
       P0 st₀ env e₀ ⇒
       P0 st₀ env (BinOp bop e₀ e₁)) ∧ (∀st₀ env e. P0 st₀ env e ⇒ P0 st₀ env (ArrLen e)) ∧
    (∀st₀ env arr idx.
       (∀st₁ v3 arr'. evaluate_exp st₀ env arr = (st₁,v3) ∧ v3 = Rval arr' ⇒ P0 st₁ env idx) ∧ P0 st₀ env arr ⇒
       P0 st₀ env (ArrSel arr idx)) ∧
    (∀st₀ env name args.
       (∀v13 v12 ins v14 v15 v16 v17 body in_names st₁ v3 in_vs st₂.
          get_member name env.prog = SOME v13 ∧ v13 = Function v12 ins v14 v15 v16 v17 body ∧ in_names = MAP FST ins ∧
          evaluate_exps st₀ env args = (st₁,v3) ∧ v3 = Rval in_vs ∧ set_up_call st₁ in_names in_vs [] = SOME st₂ ∧
          st₂.clock ≠ 0 ⇒
          P0 (dec_clock st₂) env body) ∧
       (∀v13 v12 ins v14 v15 v16 v17 body in_names.
          get_member name env.prog = SOME v13 ∧ v13 = Function v12 ins v14 v15 v16 v17 body ∧ in_names = MAP FST ins ⇒
          P1 st₀ env args) ⇒
       P0 st₀ env (FunCall name args)) ∧
    (∀st env vn vt e. (∀v. P0 (push_local st vn v) env e) ⇒ P0 st env (Forall (vn,vt) e)) ∧
    (∀st env e. P0 (use_old st) env e ⇒ P0 st env (Old e)) ∧
    (∀st env e. P0 (use_old_heap st) env e ⇒ P0 st env (OldHeap e)) ∧
    (∀st env e. P0 (use_prev st) env e ⇒ P0 st env (Prev e)) ∧
    (∀st env e. P0 (use_prev_heap st) env e ⇒ P0 st env (PrevHeap e)) ∧
    (∀st env e. P0 (set_prev st) env e ⇒ P0 st env (SetPrev e)) ∧
    (∀st env vars body.
       (∀names rhss st₁ v1 vs binds len_binds.
          (names,rhss) = UNZIP vars ∧ ALL_DISTINCT names ∧ evaluate_exps st env rhss = (st₁,v1) ∧ v1 = Rval vs ∧
          binds = ZIP (names,vs) ∧ len_binds = LENGTH binds ⇒
          P0 (push_locals st₁ binds) env body) ∧
       (∀names rhss. (names,rhss) = UNZIP vars ∧ ALL_DISTINCT names ⇒ P1 st env rhss) ⇒
       P0 st env (Let vars body)) ∧
    (∀st env mods body.
       (∀st₁ v1 vs locs hs.
          evaluate_exps st env mods = (st₁,v1) ∧ v1 = Rval vs ∧ get_locs vs = SOME locs ⇒
          P0 (st₁ with heap := hs) env body) ∧ P1 st env mods ⇒
       P0 st env (ForallHeap mods body)) ∧ (∀st env. P1 st env []) ∧
    (∀st₀ env e es.
       (∀st₁ v3 v. evaluate_exp st₀ env e = (st₁,v3) ∧ v3 = Rval v ⇒ P1 st₁ env es) ∧ P0 st₀ env e ⇒ P1 st₀ env (e::es)) ⇒
    (∀v0 v1 v2. P0 v0 v1 v2) ∧ ∀v0 v1 v2. P1 v0 v1 v2 -/
theorem evaluate_exp_ind (P0 : state → sem_env → exp → Prop) (P1 : state → sem_env → List exp → Prop) :
    ((∀ (st : state) (env : sem_env) (l : dafny_ast.lit), P0 st env (exp.Lit l)) ∧
        (∀ (st : state) (env : sem_env) (name : mlstring), P0 st env (exp.Var name)) ∧
          (∀ (st₀ : state) (env : sem_env) (tst thn els : exp),
              (∀ (st₁ : state) (v2 : exp_result value) (v : value) (branch : exp),
                    evaluate_exp st₀ env tst = (st₁, v2) ∧ v2 = exp_result.Rval v ∧ do_cond v thn els = some branch →
                      P0 st₁ env branch) ∧
                  P0 st₀ env tst →
                P0 st₀ env (exp.Exp_If tst thn els)) ∧
            (∀ (st₀ : state) (env : sem_env) (uop : un_op) (e : exp), P0 st₀ env e → P0 st₀ env (exp.UnOp uop e)) ∧
              (∀ (st₀ : state) (env : sem_env) (bop : bin_op) (e₀ e₁ : exp),
                  (∀ (st₁ : state) (v3 : exp_result value) (v₀ : value),
                        evaluate_exp st₀ env e₀ = (st₁, v3) ∧ v3 = exp_result.Rval v₀ ∧ do_sc bop v₀ = sc_res.Continue →
                          P0 st₁ env e₁) ∧
                      P0 st₀ env e₀ →
                    P0 st₀ env (exp.BinOp bop e₀ e₁)) ∧
                (∀ (st₀ : state) (env : sem_env) (e : exp), P0 st₀ env e → P0 st₀ env (exp.ArrLen e)) ∧
                  (∀ (st₀ : state) (env : sem_env) (arr idx : exp),
                      (∀ (st₁ : state) (v3 : exp_result value) (arr' : value),
                            evaluate_exp st₀ env arr = (st₁, v3) ∧ v3 = exp_result.Rval arr' → P0 st₁ env idx) ∧
                          P0 st₀ env arr →
                        P0 st₀ env (exp.ArrSel arr idx)) ∧
                    (∀ (st₀ : state) (env : sem_env) (name : mlstring) (args : List exp),
                        ((∀ (v13 : member_decl) (v12 : mlstring) (ins : List (mlstring × type)) (v14 : type)
                              (v15 v16 v17 : List exp) (body : exp) (in_names : List mlstring) (st₁ : state)
                              (v3 : exp_result (List value)) (in_vs : List value) (st₂ : state),
                              get_member name (sem_env.prog env) = some v13 ∧
                                  v13 = member_decl.Function v12 ins v14 v15 v16 v17 body ∧
                                    in_names = MAP Prod.fst ins ∧
                                      evaluate_exps st₀ env args = (st₁, v3) ∧
                                        v3 = exp_result.Rval in_vs ∧
                                          set_up_call st₁ in_names in_vs [] = some st₂ ∧ ¬state.clock st₂ = 0 →
                                P0 (dec_clock st₂) env body) ∧
                            ∀ (v13 : member_decl) (v12 : mlstring) (ins : List (mlstring × type)) (v14 : type)
                              (v15 v16 v17 : List exp) (body : exp) (in_names : List mlstring),
                              get_member name (sem_env.prog env) = some v13 ∧
                                  v13 = member_decl.Function v12 ins v14 v15 v16 v17 body ∧ in_names = MAP Prod.fst ins →
                                P1 st₀ env args) →
                          P0 st₀ env (exp.FunCall name args)) ∧
                      (∀ (st : state) (env : sem_env) (vn : mlstring) (vt : type) (e : exp),
                          (∀ (v : value), P0 (push_local st vn v) env e) → P0 st env (exp.Forall (vn, vt) e)) ∧
                        (∀ (st : state) (env : sem_env) (e : exp), P0 (use_old st) env e → P0 st env (exp.Old e)) ∧
                          (∀ (st : state) (env : sem_env) (e : exp),
                              P0 (use_old_heap st) env e → P0 st env (exp.OldHeap e)) ∧
                            (∀ (st : state) (env : sem_env) (e : exp), P0 (use_prev st) env e → P0 st env (exp.Prev e)) ∧
                              (∀ (st : state) (env : sem_env) (e : exp),
                                  P0 (use_prev_heap st) env e → P0 st env (exp.PrevHeap e)) ∧
                                (∀ (st : state) (env : sem_env) (e : exp),
                                    P0 (set_prev st) env e → P0 st env (exp.SetPrev e)) ∧
                                  (∀ (st : state) (env : sem_env) (vars : List (mlstring × exp)) (body : exp),
                                      ((∀ (names : List mlstring) (rhss : List exp) (st₁ : state)
                                            (v1 : exp_result (List value)) (vs : List value)
                                            (binds : List (mlstring × value)) (len_binds : Nat),
                                            (names, rhss) = UNZIP vars ∧
                                                ALL_DISTINCT names ∧
                                                  evaluate_exps st env rhss = (st₁, v1) ∧
                                                    v1 = exp_result.Rval vs ∧
                                                      binds = ZIP (names, vs) ∧ len_binds = LENGTH binds →
                                              P0 (push_locals st₁ binds) env body) ∧
                                          ∀ (names : List mlstring) (rhss : List exp),
                                            (names, rhss) = UNZIP vars ∧ ALL_DISTINCT names → P1 st env rhss) →
                                        P0 st env (exp.Let vars body)) ∧
                                    (∀ (st : state) (env : sem_env) (mods : List exp) (body : exp),
                                        (∀ (st₁ : state) (v1 : exp_result (List value)) (vs : List value)
                                              (locs : List Nat) (hs : List heap_value),
                                              evaluate_exps st env mods = (st₁, v1) ∧
                                                  v1 = exp_result.Rval vs ∧ get_locs vs = some locs →
                                                P0 { st₁ with heap := hs } env body) ∧
                                            P1 st env mods →
                                          P0 st env (exp.ForallHeap mods body)) ∧
                                      (∀ (st : state) (env : sem_env), P1 st env []) ∧
                                        ∀ (st₀ : state) (env : sem_env) (e : exp) (es : List exp),
                                          (∀ (st₁ : state) (v3 : exp_result value) (v : value),
                                                evaluate_exp st₀ env e = (st₁, v3) ∧ v3 = exp_result.Rval v →
                                                  P1 st₁ env es) ∧
                                              P0 st₀ env e →
                                            P1 st₀ env (e :: es)) →
      (∀ (v0 : state) (v1 : sem_env) (v2 : exp), P0 v0 v1 v2) ∧ ∀ (v0 : state) (v1 : sem_env) (v2 : List exp), P1 v0 v1 v2 := by
  intro ⟨hLit, hVar, hIf, hUn, hBin, hLen, hSel, hCall, hForall, hOld, hOldH, hPrev, hPrevH, hSet, hLet, hFH, hNil, hCons⟩
  apply evaluate_exp.mutual_induct P0 P1 <;> intros <;> (try simp only [Aux.fix_exp, Aux.fix_exps] at *)
  all_goals first
    | apply hLit | apply hVar | apply hNil | apply hIf | apply hUn | apply hBin | apply hLen | apply hSel
    | apply hCall | apply hForall | apply hOld | apply hOldH | apply hPrev | apply hPrevH | apply hSet
    | apply hLet | apply hFH | apply hCons
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals intros
  all_goals grind

/- HOL4: ∀st₀ env e st₁ res. evaluate_rhs_exp st₀ env e = (st₁,res) ⇒ st₁.clock ≤ st₀.clock -/
theorem evaluate_rhs_exp_clock (st₀ : state) (env : sem_env) (e : rhs_exp) (st₁ : state) (res : exp_result value) :
    evaluate_rhs_exp st₀ env e = (st₁, res) → state.clock st₁ ≤ state.clock st₀ := by
  hol4 ⟨st₀ env e st₁ res⟩ (rpt strip_tac
  \\ gvs [oneline evaluate_rhs_exp_def, alloc_array_def, AllCaseEqs]
  \\ imp_res_tac evaluate_exp_clock
  \\ gvs [])

/- HOL4: ∀st₀ env es st₁ res. evaluate_rhs_exps st₀ env es = (st₁,res) ⇒ st₁.clock ≤ st₀.clock -/
theorem evaluate_rhs_exps_clock (st₀ : state) (env : sem_env) (es : List rhs_exp) (st₁ : state) (res : exp_result (List value)) :
    evaluate_rhs_exps st₀ env es = (st₁, res) → state.clock st₁ ≤ state.clock st₀ := by
  hol4 ⟨st₀ env es st₁ res⟩ (Induct_on es
  \\ rpt strip_tac
  \\ gvs [evaluate_rhs_exps_def, AllCaseEqs]
  \\ imp_res_tac evaluate_rhs_exp_clock
  \\ first_x_assum drule
  \\ gvs [])

/- HOL4: ∀st₀ env e v st₁ res. assign_value st₀ env e v = (st₁,res) ⇒ st₁.clock ≤ st₀.clock -/
theorem assign_value_clock (st₀ : state) (env : sem_env) (e : lhs_exp) (v : value) (st₁ : state) (res : stmt_result) :
    assign_value st₀ env e v = (st₁, res) → state.clock st₁ ≤ state.clock st₀ := by
  hol4 ⟨st₀ env e v st₁ res⟩ (rpt strip_tac
  \\ gvs [update_local_def, update_array_def, oneline assign_value_def, AllCaseEqs]
  \\ imp_res_tac evaluate_exp_clock
  \\ gvs [])

/- HOL4: ∀st₀ env lhss vs st₁ res. assign_values st₀ env lhss vs = (st₁,res) ⇒ st₁.clock ≤ st₀.clock -/
theorem assign_values_clock (st₀ : state) (env : sem_env) (lhss : List lhs_exp) (vs : List value) (st₁ : state) (res : stmt_result) :
    assign_values st₀ env lhss vs = (st₁, res) → state.clock st₁ ≤ state.clock st₀ := by
  hol4 ⟨st₀ env lhss vs st₁ res⟩ (Induct_on lhss
  \\ Induct_on vs
  \\ rpt strip_tac
  \\ gvs [assign_values_def, AllCaseEqs]
  \\ imp_res_tac assign_value_clock
  \\ first_x_assum drule
  \\ gvs [])

/- HOL4: ∀st₀ env e st₁ r. evaluate_stmt st₀ env e = (st₁,r) ⇒ st₁.clock ≤ st₀.clock -/
theorem evaluate_stmt_clock (st₀ : state) (env : sem_env) (e : statement) (st₁ : state) (r : stmt_result) :
    evaluate_stmt st₀ env e = (st₁, r) → state.clock st₁ ≤ state.clock st₀ := by
  hol4 ⟨st₀ env e st₁ r⟩ (rpt strip_tac
  \\ imp_res_tac Aux.stmt_clock
  \\ gvs [])

/- HOL4: fix_clock st (evaluate_stmt st env stmt) = evaluate_stmt st env stmt -/
theorem fix_clock_evaluate_stmt (st : state) (env : sem_env) (stmt : statement) :
    fix_clock st (evaluate_stmt st env stmt) = evaluate_stmt st env stmt := by
  hol4 ⟨⟩ (Cases_on (evaluate_stmt st env stmt)
  \\ imp_res_tac evaluate_stmt_clock
  \\ gvs [fix_clock_def, state_component_equality])

/- HOL4: (∀st env. evaluate_stmt st env Skip = (st,Rcont)) ∧
  (∀st₀ env e.
     evaluate_stmt st₀ env (Assert e) =
     case evaluate_exp st₀ env e of
       (st₁,Rval (BoolV T)) => (st₀,Rcont)
     | (st₁,Rval vs) => (st₀,Rstop (Serr Rfail))
     | (st₁,Rerr err) => (st₀,Rstop (Serr err))) ∧
  (∀st₀ stmt₂ stmt₁ env.
     evaluate_stmt st₀ env (Then stmt₁ stmt₂) =
     case evaluate_stmt st₀ env stmt₁ of (st₁,Rcont) => evaluate_stmt st₁ env stmt₂ | (st₁,Rstop stp) => (st₁,Rstop stp)) ∧
  (∀tst thn st₀ env els.
     evaluate_stmt st₀ env (If tst thn els) =
     case evaluate_exp st₀ env tst of
       (st₁,Rval tst') =>
         (case do_cond tst' thn els of NONE => (st₁,Rstop (Serr Rfail)) | SOME branch => evaluate_stmt st₁ env branch)
     | (st₁,Rerr err) => (st₁,Rstop (Serr err))) ∧
  (∀st₀ scope local env.
     evaluate_stmt st₀ env (Dec local scope) =
     (let
        (st₁,res) = evaluate_stmt (declare_local st₀ (FST local)) env scope
      in
        case pop_locals 1 st₁ of NONE => (st₁,Rstop (Serr Rfail)) | SOME st₂ => (st₂,res))) ∧
  (∀st₀ env ass.
     evaluate_stmt st₀ env (Assign ass) =
     case evaluate_rhs_exps st₀ env (MAP SND ass) of
       (st₁,Rval vals) => assign_values st₁ env (MAP FST ass) vals
     | (st₁,Rerr err) => (st₁,Rstop (Serr err))) ∧
  (∀st₀ mods invs guard env decrs body.
     evaluate_stmt st₀ env (While guard invs decrs mods body) =
     if st₀.clock = 0 then (st₀,Rstop (Serr Rtimeout))
     else
       case evaluate_exp (dec_clock st₀) env guard of
         (st₁,Rval (BoolV F)) => (st₁,Rcont)
       | (st₁,Rval (BoolV T)) =>
         (case evaluate_stmt st₁ env body of
            (st₂,Rcont) => evaluate_stmt st₂ env (STOP (While guard invs decrs mods body))
          | (st₂,Rstop stp) => (st₂,Rstop stp))
       | (st₁,Rval guard_v) => (st₁,Rstop (Serr Rfail))
       | (st₁,Rerr err) => (st₁,Rstop (Serr err))) ∧
  (∀t st₀ env e.
     evaluate_stmt st₀ env (Print e t) =
     case evaluate_exp st₀ env e of
       (st₁,Rval v) => if ¬value_has_type t v then (st₁,Rstop (Serr Rfail)) else (st₁,Rcont)
     | (st₁,Rerr err) => (st₁,Rstop (Serr err))) ∧
  (∀st₀ name lhss env args.
     evaluate_stmt st₀ env (MetCall lhss name args) =
     case get_member name env.prog of
       NONE => (st₀,Rstop (Serr Rfail))
     | SOME (Method v ins v5 v6 v7 v8 outs v10 body) =>
       (let
          in_ns = MAP FST ins;
          out_ns = MAP FST outs
        in
          case evaluate_exps st₀ env args of
            (st₁,Rval in_vs) =>
              (case set_up_call st₁ in_ns in_vs out_ns of
                 NONE => (st₁,Rstop (Serr Rfail))
               | SOME st₂ =>
                 if st₂.clock = 0 then (restore_caller st₂ st₁,Rstop (Serr Rtimeout))
                 else
                   case evaluate_stmt (dec_clock st₂) env body of
                     (st₃,Rcont) => (restore_caller st₃ st₁,Rstop (Serr Rfail))
                   | (st₃,Rstop Sret) =>
                     (let
                        st₄ = restore_caller st₃ st₁
                      in
                        case OPT_MMAP (read_local st₃.locals) out_ns of
                          NONE => (st₄,Rstop (Serr Rfail))
                        | SOME out_vs =>
                          if LENGTH lhss ≠ LENGTH out_vs then (st₄,Rstop (Serr Rfail))
                          else assign_values st₄ env lhss out_vs)
                   | (st₃,Rstop (Serr err)) => (restore_caller st₃ st₁,Rstop (Serr err)))
          | (st₁,Rerr err) => (st₁,Rstop (Serr err)))
     | SOME (Function v12 v13 v14 v15 v16 v17 v18) => (st₀,Rstop (Serr Rfail))) ∧
  ∀st env. evaluate_stmt st env Return = (st,Rstop Sret) -/
theorem evaluate_stmt_def :
    (∀ (st : state) (env : sem_env), evaluate_stmt st env statement.Skip = (st, stmt_result.Rcont)) ∧
      (∀ (st₀ : state) (env : sem_env) (e : exp),
          evaluate_stmt st₀ env (statement.Assert e) =
            match evaluate_exp st₀ env e with
            | (_, v1) =>
              match v1 with
              | .Rval vs =>
                if vs = value.BoolV True then (st₀, stmt_result.Rcont)
                else (st₀, stmt_result.Rstop (stop.Serr error_result.Rfail))
              | .Rerr err => (st₀, stmt_result.Rstop (stop.Serr err))) ∧
        (∀ (st₀ : state) (stmt₂ stmt₁ : statement) (env : sem_env),
            evaluate_stmt st₀ env (statement.Then stmt₁ stmt₂) =
              match evaluate_stmt st₀ env stmt₁ with
              | (st₁, v1) =>
                match v1 with
                | .Rcont => evaluate_stmt st₁ env stmt₂
                | .Rstop stp => (st₁, stmt_result.Rstop stp)) ∧
          (∀ (tst : exp) (thn : statement) (st₀ : state) (env : sem_env) (els : statement),
              evaluate_stmt st₀ env (statement.If tst thn els) =
                match evaluate_exp st₀ env tst with
                | (st₁, v1) =>
                  match v1 with
                  | .Rval tst' =>
                    (match do_cond tst' thn els with
                    | none => (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
                    | some branch => evaluate_stmt st₁ env branch)
                  | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err))) ∧
            (∀ (st₀ : state) (scope : statement) («local» : mlstring × type) (env : sem_env),
                evaluate_stmt st₀ env (statement.Dec «local» scope) =
                  let (st₁, res) := evaluate_stmt (declare_local st₀ (Prod.fst «local»)) env scope;
                  match pop_locals 1 st₁ with
                  | none => (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
                  | some st₂ => (st₂, res)) ∧
              (∀ (st₀ : state) (env : sem_env) (ass : List (lhs_exp × rhs_exp)),
                  evaluate_stmt st₀ env (statement.Assign ass) =
                    match evaluate_rhs_exps st₀ env (MAP Prod.snd ass) with
                    | (st₁, v1) =>
                      match v1 with
                      | .Rval vals => assign_values st₁ env (MAP Prod.fst ass) vals
                      | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err))) ∧
                (∀ (st₀ : state) (mods invs : List exp) (guard : exp) (env : sem_env) (decrs : List exp)
                    (body : statement),
                    evaluate_stmt st₀ env (statement.While guard invs decrs mods body) =
                      if state.clock st₀ = 0 then (st₀, stmt_result.Rstop (stop.Serr error_result.Rtimeout))
                      else
                        match evaluate_exp (dec_clock st₀) env guard with
                        | (st₁, v2) =>
                          match v2 with
                          | .Rval guard_v =>
                            (if guard_v = value.BoolV False then (st₁, stmt_result.Rcont)
                            else
                              if guard_v = value.BoolV True then
                                match evaluate_stmt st₁ env body with
                                | (st₂, v1) =>
                                  match v1 with
                                  | .Rcont => evaluate_stmt st₂ env (STOP (statement.While guard invs decrs mods body))
                                  | .Rstop stp => (st₂, stmt_result.Rstop stp)
                              else (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail)))
                          | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err))) ∧
                  (∀ (t : type) (st₀ : state) (env : sem_env) (e : exp),
                      evaluate_stmt st₀ env (statement.Print e t) =
                        match evaluate_exp st₀ env e with
                        | (st₁, v2) =>
                          match v2 with
                          | .Rval v =>
                            if ¬value_has_type t v then (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
                            else (st₁, stmt_result.Rcont)
                          | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err))) ∧
                    (∀ (st₀ : state) (name : mlstring) (lhss : List lhs_exp) (env : sem_env) (args : List exp),
                        evaluate_stmt st₀ env (statement.MetCall lhss name args) =
                          match get_member name (sem_env.prog env) with
                          | none => (st₀, stmt_result.Rstop (stop.Serr error_result.Rfail))
                          | some v4 =>
                            match v4 with
                            | .Method _ ins _ _ _ _ outs _ body =>
                              (let in_ns := MAP Prod.fst ins;
                              let out_ns := MAP Prod.fst outs;
                              match evaluate_exps st₀ env args with
                              | (st₁, v3) =>
                                match v3 with
                                | .Rval in_vs =>
                                  (match set_up_call st₁ in_ns in_vs out_ns with
                                  | none => (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
                                  | some st₂ =>
                                    if state.clock st₂ = 0 then
                                      (restore_caller st₂ st₁, stmt_result.Rstop (stop.Serr error_result.Rtimeout))
                                    else
                                      match evaluate_stmt (dec_clock st₂) env body with
                                      | (st₃, v1) =>
                                        match v1 with
                                        | .Rcont =>
                                          (restore_caller st₃ st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
                                        | .Rstop v2 =>
                                          match v2 with
                                          | .Sret =>
                                            (let st₄ := restore_caller st₃ st₁;
                                            match OPT_MMAP (read_local (state.locals st₃)) out_ns with
                                            | none => (st₄, stmt_result.Rstop (stop.Serr error_result.Rfail))
                                            | some out_vs =>
                                              if ¬LENGTH lhss = LENGTH out_vs then
                                                (st₄, stmt_result.Rstop (stop.Serr error_result.Rfail))
                                              else assign_values st₄ env lhss out_vs)
                                          | .Serr err => (restore_caller st₃ st₁, stmt_result.Rstop (stop.Serr err)))
                                | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err)))
                            | .Function _ _ _ _ _ _ _ => (st₀, stmt_result.Rstop (stop.Serr error_result.Rfail))) ∧
                      ∀ (st : state) (env : sem_env),
                        evaluate_stmt st env statement.Return = (st, stmt_result.Rstop stop.Sret) := by
  hol4 ⟨⟩ (irule Aux.stmt_eqs)

/- HOL4: ∀P. (∀st env. P st env Skip) ∧ (∀st₀ env e. P st₀ env (Assert e)) ∧
      (∀st₀ env stmt₁ stmt₂.
         (∀st₁ v1. evaluate_stmt st₀ env stmt₁ = (st₁,v1) ∧ v1 = Rcont ⇒ P st₁ env stmt₂) ∧ P st₀ env stmt₁ ⇒
         P st₀ env (Then stmt₁ stmt₂)) ∧
      (∀st₀ env tst thn els.
         (∀st₁ v1 tst' branch.
            evaluate_exp st₀ env tst = (st₁,v1) ∧ v1 = Rval tst' ∧ do_cond tst' thn els = SOME branch ⇒ P st₁ env branch) ⇒
         P st₀ env (If tst thn els)) ∧
      (∀st₀ env local scope. P (declare_local st₀ (FST local)) env scope ⇒ P st₀ env (Dec local scope)) ∧
      (∀st₀ env ass. P st₀ env (Assign ass)) ∧
      (∀st₀ env guard invs decrs mods body.
         (∀st₁ v2 guard_v st₂ v1.
            st₀.clock ≠ 0 ∧ evaluate_exp (dec_clock st₀) env guard = (st₁,v2) ∧ v2 = Rval guard_v ∧ guard_v ≠ BoolV F ∧
            guard_v = BoolV T ∧ evaluate_stmt st₁ env body = (st₂,v1) ∧ v1 = Rcont ⇒
            P st₂ env (STOP (While guard invs decrs mods body))) ∧
         (∀st₁ v2 guard_v.
            st₀.clock ≠ 0 ∧ evaluate_exp (dec_clock st₀) env guard = (st₁,v2) ∧ v2 = Rval guard_v ∧ guard_v ≠ BoolV F ∧
            guard_v = BoolV T ⇒
            P st₁ env body) ⇒
         P st₀ env (While guard invs decrs mods body)) ∧ (∀st₀ env e t. P st₀ env (Print e t)) ∧
      (∀st₀ env lhss name args.
         (∀v4 v ins v5 v6 v7 v8 outs v10 body in_ns out_ns st₁ v3 in_vs st₂.
            get_member name env.prog = SOME v4 ∧ v4 = Method v ins v5 v6 v7 v8 outs v10 body ∧ in_ns = MAP FST ins ∧
            out_ns = MAP FST outs ∧ evaluate_exps st₀ env args = (st₁,v3) ∧ v3 = Rval in_vs ∧
            set_up_call st₁ in_ns in_vs out_ns = SOME st₂ ∧ st₂.clock ≠ 0 ⇒
            P (dec_clock st₂) env body) ⇒
         P st₀ env (MetCall lhss name args)) ∧ (∀st env. P st env Return) ⇒
      ∀v v1 v2. P v v1 v2 -/
theorem evaluate_stmt_ind (P : state → sem_env → statement → Prop) :
    ((∀ (st : state) (env : sem_env), P st env statement.Skip) ∧
        (∀ (st₀ : state) (env : sem_env) (e : exp), P st₀ env (statement.Assert e)) ∧
          (∀ (st₀ : state) (env : sem_env) (stmt₁ stmt₂ : statement),
              (∀ (st₁ : state) (v1 : stmt_result),
                    evaluate_stmt st₀ env stmt₁ = (st₁, v1) ∧ v1 = stmt_result.Rcont → P st₁ env stmt₂) ∧
                  P st₀ env stmt₁ →
                P st₀ env (statement.Then stmt₁ stmt₂)) ∧
            (∀ (st₀ : state) (env : sem_env) (tst : exp) (thn els : statement),
                (∀ (st₁ : state) (v1 : exp_result value) (tst' : value) (branch : statement),
                    evaluate_exp st₀ env tst = (st₁, v1) ∧
                        v1 = exp_result.Rval tst' ∧ do_cond tst' thn els = some branch →
                      P st₁ env branch) →
                  P st₀ env (statement.If tst thn els)) ∧
              (∀ (st₀ : state) (env : sem_env) («local» : mlstring × type) (scope : statement),
                  P (declare_local st₀ (Prod.fst «local»)) env scope → P st₀ env (statement.Dec «local» scope)) ∧
                (∀ (st₀ : state) (env : sem_env) (ass : List (lhs_exp × rhs_exp)), P st₀ env (statement.Assign ass)) ∧
                  (∀ (st₀ : state) (env : sem_env) (guard : exp) (invs decrs mods : List exp) (body : statement),
                      ((∀ (st₁ : state) (v2 : exp_result value) (guard_v : value) (st₂ : state) (v1 : stmt_result),
                            ¬state.clock st₀ = 0 ∧
                                evaluate_exp (dec_clock st₀) env guard = (st₁, v2) ∧
                                  v2 = exp_result.Rval guard_v ∧
                                    ¬guard_v = value.BoolV False ∧
                                      guard_v = value.BoolV True ∧
                                        evaluate_stmt st₁ env body = (st₂, v1) ∧ v1 = stmt_result.Rcont →
                              P st₂ env (STOP (statement.While guard invs decrs mods body))) ∧
                          ∀ (st₁ : state) (v2 : exp_result value) (guard_v : value),
                            ¬state.clock st₀ = 0 ∧
                                evaluate_exp (dec_clock st₀) env guard = (st₁, v2) ∧
                                  v2 = exp_result.Rval guard_v ∧
                                    ¬guard_v = value.BoolV False ∧ guard_v = value.BoolV True →
                              P st₁ env body) →
                        P st₀ env (statement.While guard invs decrs mods body)) ∧
                    (∀ (st₀ : state) (env : sem_env) (e : exp) (t : type), P st₀ env (statement.Print e t)) ∧
                      (∀ (st₀ : state) (env : sem_env) (lhss : List lhs_exp) (name : mlstring) (args : List exp),
                          (∀ (v4 : member_decl) (v : mlstring) (ins : List (mlstring × type)) (v5 v6 v7 v8 : List exp)
                              (outs : List (mlstring × type)) (v10 : List exp) (body : statement)
                              (in_ns out_ns : List mlstring) (st₁ : state) (v3 : exp_result (List value))
                              (in_vs : List value) (st₂ : state),
                              get_member name (sem_env.prog env) = some v4 ∧
                                  v4 = member_decl.Method v ins v5 v6 v7 v8 outs v10 body ∧
                                    in_ns = MAP Prod.fst ins ∧
                                      out_ns = MAP Prod.fst outs ∧
                                        evaluate_exps st₀ env args = (st₁, v3) ∧
                                          v3 = exp_result.Rval in_vs ∧
                                            set_up_call st₁ in_ns in_vs out_ns = some st₂ ∧ ¬state.clock st₂ = 0 →
                                P (dec_clock st₂) env body) →
                            P st₀ env (statement.MetCall lhss name args)) ∧
                        ∀ (st : state) (env : sem_env), P st env statement.Return) →
      ∀ (v : state) (v1 : sem_env) (v2 : statement), P v v1 v2 := by
  intro ⟨hSkip, hAssert, hThen, hIf, hDec, hAssign, hWhile, hPrint, hCall, hRet⟩
  apply evaluate_stmt.induct P <;> intros <;> (try simp only [Aux.fix_stmt] at *)
  all_goals first
    | apply hSkip | apply hAssert | apply hThen | apply hIf | apply hDec | apply hAssign | apply hWhile
    | apply hPrint | apply hCall | apply hRet
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals intros
  all_goals grind

end dafny_evaluate
