import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.Proofs.DafnyToCakemlProofDefs
import CakeML.Semantics.Ast
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Dafny.DafnyMisc
import CakeML.Compiler.Dafny.Semantics.DafnyProps
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluate
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluateProps
import CakeML.Semantics.Namespace
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.Pure.Mlint
import CakeML.Compiler.Dafny.ResultMonad
import CakeML.Compiler.Dafny.Proofs.DafnyFreshenProof
import CakeML.Compiler.Dafny.DafnyToCakeml
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Hol4.Facts
import CakeML.Hol4.Lists
import CakeML.Hol4.Maps

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors ast semanticPrimitives evaluate evaluateProps ffi dafny_misc dafnyProps dafny_semanticPrimitives dafny_evaluate dafny_evaluateProps «namespace» namespaceProps mlstring integer mlint result_monad dafny_freshenProof dafny_to_cakeml dafny_ast words string misc machine_ieee fpSem semanticPrimitivesProps alist toto mllist mlvector gcd dafny_freshen alignment arithmetic blast bitstring bag byte combin container list pred_set finite_map rich_list llist option pair sorting relation comparison bit sptree set_sep indexedLists integer_word address path res_quan lprefix_lub mergesort regexp_compiler
hol4_simps mlvector.toList_11 mlvector.toList_fromList mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set semanticPrimitivesProps.with_same_v semanticPrimitivesProps.unchanged_env semanticPrimitivesProps.Boolv_11 semanticPrimitivesProps.extend_dec_env_assoc semanticPrimitivesProps.shift_lookup_def semanticPrimitivesProps.do_shift_def semanticPrimitivesProps.do_word_op_def semanticPrimitivesProps.do_word_to_int_def semanticPrimitivesProps.do_word_from_int_def semanticPrimitivesProps.lit_same_type_refl semanticPrimitivesProps.map_error_result_def semanticPrimitivesProps.map_error_result_Rtype_error semanticPrimitivesProps.map_error_result_I semanticPrimitivesProps.map_result_def semanticPrimitivesProps.map_result_Rval semanticPrimitivesProps.map_result_Rerr semanticPrimitivesProps.exc_rel_def semanticPrimitivesProps.exc_rel_raise1 semanticPrimitivesProps.exc_rel_raise2 semanticPrimitivesProps.exc_rel_type_error1 semanticPrimitivesProps.exc_rel_type_error2 semanticPrimitivesProps.exc_rel_refl semanticPrimitivesProps.result_rel_def semanticPrimitivesProps.result_rel_Rval semanticPrimitivesProps.result_rel_Rerr1 semanticPrimitivesProps.result_rel_Rerr2 semanticPrimitivesProps.result_rel_refl semanticPrimitivesProps.every_error_result_def semanticPrimitivesProps.every_result_def semanticPrimitivesProps.map_sv_def semanticPrimitivesProps.dest_Refv_def semanticPrimitivesProps.is_Refv_def semanticPrimitivesProps.sv_every_def semanticPrimitivesProps.sv_rel_def semanticPrimitivesProps.sv_rel_refl semanticPrimitivesProps.store_v_vs_def semanticPrimitivesProps.map_match_def semanticPrimitivesProps.ctors_of_tdef_def semanticPrimitivesProps.ctors_of_dec_def semanticPrimitivesProps.FV_def semanticPrimitivesProps.FV_dec_def semanticPrimitivesProps.nat_to_v_11 misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def dafny_ast.member_name_def dafny_ast.get_param_names_def dafny_to_cakeml.cml_dec_to_string_name_def dafny_to_cakeml.cml_dec_to_string_param_def dafny_to_cakeml.cml_nat_to_string_name_def dafny_to_cakeml.cml_nat_to_string_param_def dafny_to_cakeml.cml_int_to_string_name_def dafny_to_cakeml.cml_int_to_string_param_def dafny_freshenProof.lookup_not_head dafny_freshenProof.lookup_head dafny_freshenProof.not_mem_map_lookup dafny_freshenProof.is_fresh_exp_def dafny_freshenProof.is_fresh_lhs_exp dafny_freshenProof.is_fresh_rhs_exp dafny_freshenProof.is_fresh_stmt_def dafny_freshenProof.is_fresh_member_def dafny_freshenProof.no_shadow_def dafny_freshenProof.no_shadow_method_def mlint.fromString_int_to_string mlint.fromString_toString mlint.fromNatString_toString mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def namespaceProps.mk_id_11 namespaceProps.id_to_mods_mk_id namespaceProps.id_to_namemods_mk_id namespaceProps.nsLookup_nsEmpty namespaceProps.nsLookupMod_nsEmpty namespaceProps.nsOpen_nil namespaceProps.nsOpen_cons namespaceProps.nsAppend_nsEmpty namespaceProps.alist_to_ns_nil namespaceProps.nsSub_nsEmpty namespaceProps.nsAll_nsEmpty namespaceProps.nsAll2_nsEmpty namespaceProps.nsDom_nsEmpty namespaceProps.nsDomMod_nsEmpty namespaceProps.nsMap_nsEmpty namespaceProps.nsBind_nsEmpty namespaceProps.alist_to_ns_cons namespaceProps.nsAppend_nsBind namespaceProps.nsAppend_alist_to_ns namespaceProps.nsAppend_assoc namespaceProps.nsLookup_nsBind namespaceProps.nsAppend_nsSing namespaceProps.nsLookup_nsSing namespaceProps.nsAll_nsSing namespaceProps.nsAll2_nsSing namespaceProps.nsMap_nsSing namespaceProps.nsLookupMod_nsSing namespaceProps.nsBind_11 namespaceProps.nsDom_nsBind namespaceProps.nsDom_nsSing namespaceProps.nsDomMod_nsBind namespaceProps.nsDomMod_nsSing namespaceProps.nsLookupMod_alist_to_ns namespaceProps.alist_to_ns_11 namespaceProps.nsDom_alist_to_ns namespaceProps.nsLookup_nsLift_append namespaceProps.nsDom_nsAppend_alist namespaceProps.eALL_T namespaceProps.nsAll_nsLift namespaceProps.nsAll2_nsLift namespaceProps.nsMap_alist_to_ns namespaceProps.nsMap_I namespaceProps.nsDomMod_alist_to_ns dafny_semanticPrimitives.value_same_type_def dafny_semanticPrimitives.value_has_type_def dafny_semanticPrimitives.lit_to_val_def dafnyProps.with_same_locals dafnyProps.with_same_clock dafnyProps.declare_local_clock dafnyProps.restore_caller_clock evaluateProps.no_ptr_eq_def evaluateProps.dest_IO_event_def evaluateProps.io_events_mono_refl evaluateProps.list_result_eq_Rval evaluateProps.list_result_eq_Rerr evaluateProps.result_rel_list_result evaluateProps.evaluate_nil evaluateProps.evaluate_decs_nil evaluateProps.do_eval_NONE evaluate.list_result_def semanticPrimitives.one_con_check_def semanticPrimitives.dest_Litv_def semanticPrimitives.the_Litv_IntLit_def semanticPrimitives.the_Litv_Word8_def semanticPrimitives.the_Litv_Word64_def semanticPrimitives.the_Litv_Float64_def semanticPrimitives.the_Litv_Char_def semanticPrimitives.the_Boolv_def semanticPrimitives.num_cmp_def semanticPrimitives.int_cmp_def semanticPrimitives.str_cmp_def ast.every_exp_def dafny_to_cakemlProof.is_ret_exn_def dafny_to_cakemlProof.exp_res_rel_def dafny_to_cakemlProof.exp_ress_rel_def dafny_to_cakemlProof.stmt_res_rel_def dafny_to_cakemlProof.member_get_ins_def
set_option hol4.v2 true
set_option hol4.v3 true
attribute [-simp] List.mem_map List.map_inj_left List.map_map

namespace dafny_to_cakemlProof
set_option autoImplicit false
open HOL
open ast (App Apps Con Funs Handle Ident IntLit Opapp Pcon Pvar Seqs StrLit Strcat dec op pat pats_bindings)
open dafny_ast (lhs_exp member_decl member_name program rhs_exp statement type)
open dafny_evaluate (assign_values evaluate_exp evaluate_exps evaluate_program evaluate_rhs_exp evaluate_rhs_exps evaluate_stmt)
open dafny_freshenProof (is_fresh is_fresh_exp is_fresh_lhs_exp is_fresh_member is_fresh_rhs_exp is_fresh_stmt no_shadow no_shadow_method)
open dafny_semanticPrimitives (exp_result get_member get_member_aux heap_value read_local restore_caller stmt_result stop update_array update_local update_local_aux value value_has_type)
open dafny_to_cakeml (Pstuple Stuple assign_single cml_apps cml_dec_to_string_name cml_fun cml_int_to_string_name cml_list cml_nat_to_string_name cml_new_refs cml_read_var cml_tup_vname from_exp from_member_decl from_program from_rhs_exp from_stmt gen_arg_names loop_name map_from_exp par_assign set_up_cml_fun set_up_in_refs to_string)
open evaluate (evaluate evaluate_decs)
open ffi (ffi_state)
open mlstring (implode isPrefix mlstring strcat)
open result_monad (result_mmap result_mmap2)
open semanticPrimitives (Boolv Conv ExnStamp Litv Loc Match Rabort Recclosure Refv Rraise Rtimeout_error Varray abort build_rec_env check_exp_constructors do_opapp find_recfun match_result pmatch_list result stamp store_lookup store_v v)

/- HOL4: helper, given strings are written in one way -/
theorem mlit_eq (s : String) : mlstring.mlit s = implode (lit s) := by
  rfl
attribute [hol_ss] mlit_eq

/- HOL4: callable_rel_cases -/
theorem callable_rel_cases (prog : program) (name : mlstring) (v : semanticPrimitives.v) :
    callable_rel prog name v = ∃ clos_env cml_funs env member,
      v = Recclosure env cml_funs (strcat (implode (lit "dfy_")) name) ∧
        get_member name prog = some member ∧
          result_mmap from_member_decl (dest_program prog) = Sum.inr cml_funs ∧
            ALL_DISTINCT (MAP (fun (f, (_, _)) => f) cml_funs : List mlstring) ∧
              has_cons (semanticPrimitives.sem_env.c env) ∧
                «namespace».nsLookup (semanticPrimitives.sem_env.v env) («namespace».Short cml_int_to_string_name) =
                    some (cml_int_to_string_clos clos_env) ∧
                  int_to_string_env clos_env := by
  exact propext ⟨fun h => by cases h; exact ⟨_, _, _, _, rfl, ‹_›⟩, fun ⟨_, _, _, _, e, h⟩ => e ▸ .rule1 _ _ _ _ _ _ h⟩

/- HOL4: t with <|refs := t.refs; ffi := t.ffi|> = t -/
theorem with_same_refs_ffi {ffi : Type} [Nonempty ffi] (t : semanticPrimitives.state ffi) :
    { t with refs := semanticPrimitives.state.refs t, ffi := semanticPrimitives.state.ffi t } = t := by
  hol4 ⟨⟩ (gvs [semanticPrimitives.state_component_equality])

/- HOL4: t with <|clock := c; refs := r; ffi := t.ffi|> = t with <|clock := c; refs := r|> -/
theorem with_same_ffi {ffi : Type} [Nonempty ffi] (c : Nat) (r : List (store_v v)) (t : semanticPrimitives.state ffi) :
    { t with clock := c, refs := r, ffi := semanticPrimitives.state.ffi t } = { t with clock := c, refs := r } := by
  hol4 ⟨⟩ (gvs [semanticPrimitives.state_component_equality])
attribute [hol_ss] with_same_ffi

/- HOL4: t with <|refs := r; ffi := t.ffi|> = t with refs := r -/
theorem with_same_ffi1 {ffi : Type} [Nonempty ffi] (r : List (store_v v)) (t : semanticPrimitives.state ffi) :
    { t with refs := r, ffi := semanticPrimitives.state.ffi t } = { t with refs := r } := by
  hol4 ⟨⟩ (gvs [semanticPrimitives.state_component_equality])
attribute [hol_ss] with_same_ffi1

/- HOL4: t with clock := t.clock = t -/
theorem with_same_clock {ffi : Type} [Nonempty ffi] (t : semanticPrimitives.state ffi) :
    { t with clock := semanticPrimitives.state.clock t } = t := by
  hol4 ⟨⟩ (gvs [semanticPrimitives.state_component_equality])

/- HOL4: s with refs := s.refs = s -/
theorem with_same_refs {α : Type} [Nonempty α] (s : semanticPrimitives.state α) :
    { s with refs := semanticPrimitives.state.refs s } = s := by
  hol4 ⟨⟩ (gvs [semanticPrimitives.state_component_equality])

/- HOL4: nsAppend (Bind [] []) b = b -/
theorem nsAppend_empty {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (b : «namespace».namespace α β γ) :
    «namespace».nsAppend («namespace».Bind [] []) b = b := by
  hol4 ⟨⟩ (Cases_on b
  \\ gvs [nsAppend_def])
attribute [hol_ss] nsAppend_empty

/- HOL4: value_has_type BoolT v ⇔ ∃b. v = BoolV b -/
theorem value_has_type_bool (v : value) : value_has_type type.BoolT v = ∃ b, v = value.BoolV b := by
  hol4 ⟨⟩ (Cases_on v
  \\ simp_ [])
attribute [hol_ss] value_has_type_bool

/- HOL4: value_has_type StrT v ⇔ ∃s. v = StrV s -/
theorem value_has_type_str (v : value) : value_has_type type.StrT v = ∃ s, v = value.StrV s := by
  hol4 ⟨⟩ (Cases_on v
  \\ simp_ [])
attribute [hol_ss] value_has_type_str

/- HOL4: value_has_type IntT v ⇔ ∃i. v = IntV i -/
theorem value_has_type_int (v : value) : value_has_type type.IntT v = ∃ i, v = value.IntV i := by
  hol4 ⟨⟩ (Cases_on v
  \\ simp_ [])
attribute [hol_ss] value_has_type_int

/- HOL4: helper -/
theorem dafny_do_app {φ : Type} (s : List (store_v v)) (t : ffi_state φ) :
    (∀ x y, semanticPrimitives.do_app (s, t) ast.op.Equality [x, y] = (match semanticPrimitives.do_eq x y with
        | .Eq_type_error => none
        | .Eq_val r => some ((s, t), semanticPrimitives.Rval (Boolv r)))) ∧
      (∀ tst ty x y, semanticPrimitives.do_app (s, t) (ast.op.Test tst ty) [x, y] = (match semanticPrimitives.do_test tst ty x y with
          | .Eq_type_error => none
          | .Eq_val r => some ((s, t), semanticPrimitives.Rval (Boolv r)))) ∧
      (∀ a ty vs, semanticPrimitives.do_app (s, t) (ast.op.Arith a ty) vs = (if EVERY (semanticPrimitives.check_type ty) vs then
          match semanticPrimitives.do_arith a ty vs with
          | some (Sum.inr r) => some ((s, t), semanticPrimitives.Rval r)
          | some (Sum.inl e) => some ((s, t), semanticPrimitives.Rerr (Rraise e))
          | none => none
        else none)) ∧
      (∀ ty1 ty2 x, semanticPrimitives.do_app (s, t) (ast.op.FromTo ty1 ty2) [x] = (if semanticPrimitives.check_type ty1 x then
          match semanticPrimitives.do_conversion x ty1 ty2 with
          | some (Sum.inr r) => some ((s, t), semanticPrimitives.Rval r)
          | some (Sum.inl e) => some ((s, t), semanticPrimitives.Rerr (Rraise e))
          | none => none
        else none)) ∧
      (∀ x, semanticPrimitives.do_app (s, t) ast.op.Implode [x] = (match semanticPrimitives.v_to_char_list x with
          | some ls => some ((s, t), semanticPrimitives.Rval (Litv (StrLit (implode ls))))
          | none => none)) ∧
      (∀ x, semanticPrimitives.do_app (s, t) ast.op.Strcat [x] = (match semanticPrimitives.v_to_list x with
          | some vs => (match semanticPrimitives.vs_to_string vs with
            | some str => some ((s, t), semanticPrimitives.Rval (Litv (StrLit str)))
            | none => none)
          | none => none)) ∧
      (∀ b n x, semanticPrimitives.do_app (s, t) ast.op.Opassign [Loc b n, x] = (match semanticPrimitives.store_assign n (Refv x) s with
          | some s' => some ((s', t), semanticPrimitives.Rval (Conv none []))
          | none => none)) ∧
      (∀ x, semanticPrimitives.do_app (s, t) ast.op.Opref [x] = (let (s', k) := semanticPrimitives.store_alloc (Refv x) s;
          some ((s', t), semanticPrimitives.Rval (Loc True k)))) ∧
      (∀ b n, semanticPrimitives.do_app (s, t) ast.op.Opderef [Loc b n] = (match store_lookup n s with
          | some (.Refv x) => some ((s, t), semanticPrimitives.Rval x)
          | _ => none)) ∧
      (∀ (n : Int) x, semanticPrimitives.do_app (s, t) ast.op.Aalloc [Litv (IntLit n), x] = (if n < 0 then
          some ((s, t), semanticPrimitives.Rerr (Rraise semanticPrimitives.sub_exn_v))
        else let (s', k) := semanticPrimitives.store_alloc (semanticPrimitives.store_v.Varray (REPLICATE (Num (ABS (I n))) x)) s;
          some ((s', t), semanticPrimitives.Rval (Loc True k)))) ∧
      (∀ (n : Int) w, semanticPrimitives.do_app (s, t) ast.op.Aw8alloc [Litv (IntLit n), Litv (ast.lit.Word8 w)] = (if n < 0 then
          some ((s, t), semanticPrimitives.Rerr (Rraise semanticPrimitives.sub_exn_v))
        else let (s', k) := semanticPrimitives.store_alloc (semanticPrimitives.store_v.W8array (REPLICATE (Num (ABS (I n))) w)) s;
          some ((s', t), semanticPrimitives.Rval (Loc True k)))) ∧
      (∀ b n i, semanticPrimitives.do_app (s, t) ast.op.Asub [Loc b n, Litv (IntLit i)] = (match store_lookup n s with
          | some (.Varray vs) =>
            if i < 0 then some ((s, t), semanticPrimitives.Rerr (Rraise semanticPrimitives.sub_exn_v))
            else if Num (ABS (I i)) ≥ LENGTH vs then some ((s, t), semanticPrimitives.Rerr (Rraise semanticPrimitives.sub_exn_v))
            else some ((s, t), semanticPrimitives.Rval (EL (Num (ABS (I i))) vs))
          | _ => none)) ∧
      (∀ b n i x, semanticPrimitives.do_app (s, t) ast.op.Aupdate [Loc b n, Litv (IntLit i), x] = (match store_lookup n s with
          | some (.Varray vs) =>
            if i < 0 then some ((s, t), semanticPrimitives.Rerr (Rraise semanticPrimitives.sub_exn_v))
            else if Num (ABS (I i)) ≥ LENGTH vs then some ((s, t), semanticPrimitives.Rerr (Rraise semanticPrimitives.sub_exn_v))
            else match semanticPrimitives.store_assign n (semanticPrimitives.store_v.Varray (LUPDATE x (Num (ABS (I i))) vs)) s with
              | none => none
              | some s' => some ((s', t), semanticPrimitives.Rval (Conv none []))
          | _ => none)) ∧
      (∀ n conf b l, semanticPrimitives.do_app (s, t) (ast.op.FFI n) [Litv (StrLit conf), Loc b l] = (match store_lookup l s with
          | some (.W8array ws) => (match ffi.call_FFI t (ffi.ffiname.ExtCall n) (MAP (n2w ∘ ORD) (mlstring.explode conf)) ws with
            | .FFI_return t' ws' => (match semanticPrimitives.store_assign l (semanticPrimitives.store_v.W8array ws') s with
              | some s' => some ((s', t'), semanticPrimitives.Rval (Conv none []))
              | none => none)
            | .FFI_final o => some ((s, t), semanticPrimitives.Rerr (Rabort (semanticPrimitives.abort.Rffi_error o))))
          | _ => none)) := by
  repeat' apply And.intro
  all_goals intros
  all_goals first
    | rfl
    | (delta semanticPrimitives.do_app; dsimp only; repeat' split) <;> first | rfl | simp_all

/- HOL4: helper -/
theorem Num_ABS_eq (i : Int) (k : Nat) : i = int_of_num k → Num (ABS i) = k := by
  intro h
  subst h
  have e : ABS (int_of_num k) = (k : Int) := by
    unfold ABS int_of_num; rw [if_neg (by omega)]
  have hs := Classical.epsilon_spec (p := fun n : Nat => if (0 : Int) ≤ k then (k : Int) = n else (k : Int) = -(n : Int))
    ⟨k, by dsimp only; rw [if_pos (by omega)]⟩
  rw [if_pos (by omega)] at hs
  rw [e]; unfold Num; omega

/- HOL4: helper -/
theorem nsLookup_nsBind_eq {α : Type} (n : mlstring) (x : α) (b : «namespace».namespace mlstring mlstring α) :
    «namespace».nsLookup («namespace».nsBind n x b) («namespace».Short n) = some x := by
  cases b; simp [«namespace».nsBind, «namespace».nsLookup, ALOOKUP]

/- HOL4: helper -/
theorem nsLookup_nsBind_ne {α : Type} (n k : mlstring) (x : α) (b : «namespace».namespace mlstring mlstring α) :
    n ≠ k → «namespace».nsLookup («namespace».nsBind n x b) («namespace».Short k) = «namespace».nsLookup b («namespace».Short k) := by
  intro h; cases b; simp [«namespace».nsBind, «namespace».nsLookup, ALOOKUP, h]

/- HOL4: helper -/
theorem int_of_num_lt_10 (n : Nat) : (int_of_num n < 10) = (n < 10) := by
  exact propext (by unfold int_of_num; omega)

/- HOL4: helper -/
theorem add_add_one_sub (a b c : Nat) : a + (b + (c + 1)) - 1 = a + (b + c) := by
  omega

/- HOL4: helper (INT_OF_NUM) -/
theorem int_of_num_Num (i : Int) : 0 ≤ i → int_of_num (Num i) = i := by
  intro h
  have hs := Classical.epsilon_spec (p := fun n : Nat => if (0 : Int) ≤ i then i = (n : Int) else i = -(n : Int))
    ⟨i.toNat, by dsimp only; rw [if_pos h]; omega⟩
  rw [if_pos h] at hs
  exact hs.symm

/- HOL4: ∀s env e clos_env s₁ n.
    evaluate s env [e] = (s₁,Rval [Litv (IntLit (&n))]) ∧ n < 10 ∧
    nsLookup env.v (Short cml_dec_to_string_name) = SOME (cml_dec_to_string_clos clos_env) ∧ has_list_cons clos_env ⇒
    ∃ck.
      evaluate (s with clock := s.clock + ck) env [App Opapp [Var (Short cml_dec_to_string_name); e]] =
      (s₁,Rval [Litv (StrLit (dec_to_string n))]) -/
theorem cml_dec_to_string_correct {α : Type} [Nonempty α] (s : semanticPrimitives.state α) (env : semanticPrimitives.sem_env v) (e : ast.exp) (clos_env : semanticPrimitives.sem_env v) (s₁ : semanticPrimitives.state α) (n : Nat) :
    evaluate s env [e] = (s₁, semanticPrimitives.Rval [Litv (IntLit (int_of_num n))]) ∧
        n < 10 ∧
          «namespace».nsLookup (semanticPrimitives.sem_env.v env) («namespace».Short cml_dec_to_string_name) =
              some (cml_dec_to_string_clos clos_env) ∧
            has_list_cons clos_env →
      ∃ ck,
        evaluate { s with clock := semanticPrimitives.state.clock s + ck } env
            [App Opapp [Ident («namespace».Short cml_dec_to_string_name), e]] =
          (s₁, semanticPrimitives.Rval [Litv (StrLit (dec_to_string n))]) := by
  hol4 ⟨s env e clos_env s₁ n⟩ (simp_ [has_list_cons_def]
  \\ rpt strip_tac
  \\ qexists_tac (1)
  \\ drule evaluate_add_to_clock
  \\ disch_then (qspecl_then [1] assume_tac)
  \\ gvs []
  \\ simp_ [evaluate_def, cml_dec_to_string_clos_def, do_opapp_def, evaluate.dec_clock_def]
  \\ simp_ [cml_dec_to_string_body_def, cml_list_def, evaluate_def, do_conversion_def, do_con_check_def, build_conv_def, dafny_do_app, do_arith_def, check_type_def]
  \\ hol_have (¬((48 : Int) + int_of_num n < 0 ∨ (48 : Int) + int_of_num n > 255)) by_ (decide_tac)
  \\ simp_ [nsLookup_nsBind_eq, evaluate_def, dafny_do_app, do_arith_def, check_type_def, do_conversion_def, v_to_char_list_def]
  \\ gvs [dec_to_string_def, chr_to_str_def]
  \\ rpt conj_tac
  \\ TRY (rfl)
  \\ AP_TERM_TAC
  \\ irule Num_ABS_eq
  \\ decide_tac)

/- HOL4: evaluate s env [re] = (s₁,Rval [Litv (StrLit rs)]) ∧ evaluate s₁ env [le] = (s₂,Rval [Litv (StrLit ls)]) ∧ has_list_cons env ⇒
  evaluate s env [App Strcat [cml_list [le; re]]] = (s₂,Rval [Litv (StrLit (ls ^ rs))]) -/
theorem evaluate_Strcat {α : Type} [Nonempty α] (s : semanticPrimitives.state α) (env : semanticPrimitives.sem_env v) (re : ast.exp) (s₁ : semanticPrimitives.state α) (rs : mlstring) (le : ast.exp) (s₂ : semanticPrimitives.state α) (ls : mlstring) :
    evaluate s env [re] = (s₁, semanticPrimitives.Rval [Litv (StrLit rs)]) ∧
        evaluate s₁ env [le] = (s₂, semanticPrimitives.Rval [Litv (StrLit ls)]) ∧ has_list_cons env →
      evaluate s env [App Strcat [cml_list [le, re]]] = (s₂, semanticPrimitives.Rval [Litv (StrLit (strcat ls rs))]) := by
  hol4 ⟨⟩ (simp_ [has_list_cons_def]
  \\ rpt strip_tac
  \\ simp_ [evaluate_def, cml_list_def, do_con_check_def, build_conv_def, dafny_do_app, v_to_list_def, vs_to_string_def]
  \\ hol_have (lit "" = []) by_ (rfl)
  \\ gvs [mlstring.strcat_nil])

/- HOL4: ∀n s env e s₁ clos_env₀ clos_env₁.
    evaluate s env [e] = (s₁,Rval [Litv (IntLit (&n))]) ∧
    nsLookup env.v (Short cml_nat_to_string_name) = SOME (cml_nat_to_string_clos clos_env₀) ∧ has_list_cons clos_env₀ ∧
    nsLookup clos_env₀.v (Short cml_dec_to_string_name) = SOME (cml_dec_to_string_clos clos_env₁) ∧
    has_list_cons clos_env₁ ⇒
    ∃ck.
      evaluate (s with clock := s.clock + ck) env [App Opapp [Var (Short cml_nat_to_string_name); e]] =
      (s₁,Rval [Litv (StrLit (nat_to_string n))]) -/
theorem cml_nat_to_string_correct {α : Type} [Nonempty α] (n : Nat) (s : semanticPrimitives.state α) (env : semanticPrimitives.sem_env v) (e : ast.exp) (s₁ : semanticPrimitives.state α) (clos_env₀ : semanticPrimitives.sem_env v) (clos_env₁ : semanticPrimitives.sem_env v) :
    evaluate s env [e] = (s₁, semanticPrimitives.Rval [Litv (IntLit (int_of_num n))]) ∧
        «namespace».nsLookup (semanticPrimitives.sem_env.v env) («namespace».Short cml_nat_to_string_name) =
            some (cml_nat_to_string_clos clos_env₀) ∧
          has_list_cons clos_env₀ ∧
            «namespace».nsLookup (semanticPrimitives.sem_env.v clos_env₀) («namespace».Short cml_dec_to_string_name) =
                some (cml_dec_to_string_clos clos_env₁) ∧
              has_list_cons clos_env₁ →
      ∃ ck,
        evaluate { s with clock := semanticPrimitives.state.clock s + ck } env
            [App Opapp [Ident («namespace».Short cml_nat_to_string_name), e]] =
          (s₁, semanticPrimitives.Rval [Litv (StrLit (nat_to_string n))]) := by
  hol4 ⟨n s env e s₁ clos_env₀ clos_env₁⟩ (recInduct nat_to_string_ind
  \\ rpt strip_tac
  \\ qpat_x_assum (has_list_cons clos_env₀) mp_tac
  \\ rewrite_tac [has_list_cons_def]
  \\ strip_tac
  \\ dxrule evaluate_add_to_clock
  \\ gvs []
  >- (mp_tac_spec cml_dec_to_string_correct [s₁, { clos_env₀ with v := «namespace».nsBind dafny_to_cakeml.cml_nat_to_string_param (Litv (IntLit (int_of_num x))) («namespace».nsBind cml_nat_to_string_name (cml_nat_to_string_clos clos_env₀) clos_env₀.v) }, Ident («namespace».Short dafny_to_cakeml.cml_nat_to_string_param), clos_env₁, s₁, x] mp_tac
    \\ impl_tac >- (gvs [evaluate_def, nsLookup_nsBind_eq, nsLookup_nsBind_ne, cml_nat_to_string_param_def, cml_nat_to_string_name_def, cml_dec_to_string_name_def, has_list_cons_def])
    \\ (strip_tac \\ strip_tac)
    \\ qexists_tac (ck + 1)
    \\ hol_have (int_of_num x < 10) by_ (decide_tac)
    \\ gvs [evaluate_def, do_opapp_def, cml_nat_to_string_clos_def, find_recfun_def, build_rec_env_def, evaluate.dec_clock_def, cml_nat_to_string_body_def, dafny_do_app, do_if_def, do_test_def, nsLookup_nsBind_eq, nsLookup_nsBind_ne]
    \\ simp_ [nat_to_string_def])
  \\ strip_tac
  \\ qabbrev_tac call_env = ({ clos_env₀ with v := «namespace».nsBind dafny_to_cakeml.cml_nat_to_string_param (Litv (IntLit (int_of_num x))) («namespace».nsBind cml_nat_to_string_name (cml_nat_to_string_clos clos_env₀) clos_env₀.v) })
  \\ qabbrev_tac arg_div_10 = (App (ast.Arith (ast.Div ast.RoundDown) ast.IntT) [Ident («namespace».Short dafny_to_cakeml.cml_nat_to_string_param), ast.Lit (IntLit 10)])
  \\ qabbrev_tac arg_mod_10 = (App (ast.Arith (ast.Mod ast.RoundDown) ast.IntT) [Ident («namespace».Short dafny_to_cakeml.cml_nat_to_string_param), ast.Lit (IntLit 10)])
  \\ last_x_assum (qspecl_then [s₁, call_env, arg_div_10, s₁, clos_env₀, clos_env₁] mp_tac)
  \\ impl_tac
  >- (unabbrev_all_tac
      \\ gvs [evaluate_def, dafny_do_app, do_arith_def, check_type_def, nsLookup_nsBind_eq, nsLookup_nsBind_ne, int_div, Int.fdiv_eq_ediv_of_nonneg, has_list_cons_def, cml_nat_to_string_clos_def, dafny_to_cakeml.cml_nat_to_string_param_def, dafny_to_cakeml.cml_nat_to_string_name_def, dafny_to_cakeml.cml_dec_to_string_name_def])
  \\ strip_tac
  \\ qabbrev_tac ck₁ = (ck)
  \\ mp_tac_spec cml_dec_to_string_correct [s₁, call_env, arg_mod_10, clos_env₁, s₁, x % 10] mp_tac
  \\ impl_tac
  >- (unabbrev_all_tac
      \\ gvs [evaluate_def, dafny_do_app, do_arith_def, check_type_def, nsLookup_nsBind_eq, nsLookup_nsBind_ne, int_mod, Int.fmod_eq_emod_of_nonneg, dafny_to_cakeml.cml_nat_to_string_param_def, dafny_to_cakeml.cml_nat_to_string_name_def, dafny_to_cakeml.cml_dec_to_string_name_def]
      \\ decide_tac)
  \\ strip_tac
  \\ drule evaluate_add_to_clock
  \\ disch_then (qspecl_then [ck₁] assume_tac)
  \\ gvs []
  \\ qexists_tac (ck' + ck₁ + 1)
  \\ hol_have (¬x < 10) by_ (decide_tac)
  \\ gvs [cml_nat_to_string_clos_def, cml_nat_to_string_body_def, cml_list_def]
  \\ qabbrev_tac nat_call = (App Opapp [Ident («namespace».Short (implode (lit "nat_to_string"))), App (ast.Arith (ast.Div ast.RoundDown) ast.IntT) [Ident («namespace».Short (implode (lit "n"))), ast.Lit (IntLit 10)]])
  \\ qabbrev_tac dec_call = (App Opapp [Ident («namespace».Short (implode (lit "dec_to_string"))), App (ast.Arith (ast.Mod ast.RoundDown) ast.IntT) [Ident («namespace».Short (implode (lit "n"))), ast.Lit (IntLit 10)]])
  \\ qpat_x_assum (App Opapp bbb = nat_call) kall_tac
  \\ qpat_x_assum (App Opapp bbb = dec_call) kall_tac
  \\ gvs [Nat.add_assoc, add_add_one_sub, int_of_num_lt_10, evaluate_def, do_opapp_def, cml_nat_to_string_clos_def, find_recfun_def, build_rec_env_def, evaluate.dec_clock_def, cml_nat_to_string_body_def, dafny_do_app, do_if_def, do_test_def, nsLookup_nsBind_eq, nsLookup_nsBind_ne, cml_list_def, do_con_check_def, build_conv_def, v_to_list_def, vs_to_string_def]
  \\ hol_have (lit "" = []) by_ (rfl)
  \\ hol_have (nat_to_string x = strcat (nat_to_string (x / 10)) (dec_to_string (x % 10))) by_
       (once_rewrite_tac [nat_to_string_def]
        \\ gvs [])
  \\ gvs [mlstring.strcat_nil])

/- HOL4: ∀s env e s₁ i clos_env₀ clos_env₁ clos_env₂.
    evaluate s env [e] = (s₁,Rval [Litv (IntLit i)]) ∧
    nsLookup env.v (Short cml_int_to_string_name) = SOME (cml_int_to_string_clos clos_env₀) ∧
    int_to_string_env clos_env₀ ⇒
    ∃ck.
      evaluate (s with clock := s.clock + ck) env [App Opapp [Var (Short cml_int_to_string_name); e]] =
      (s₁,Rval [Litv (StrLit (int_to_string i))]) -/
theorem cml_int_to_string_correct {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (s : semanticPrimitives.state α) (env : semanticPrimitives.sem_env v) (e : ast.exp) (s₁ : semanticPrimitives.state α) (i : Int) (clos_env₀ : semanticPrimitives.sem_env v) (clos_env₁ : β) (clos_env₂ : γ) :
    evaluate s env [e] = (s₁, semanticPrimitives.Rval [Litv (IntLit i)]) ∧
        «namespace».nsLookup (semanticPrimitives.sem_env.v env) («namespace».Short cml_int_to_string_name) =
            some (cml_int_to_string_clos clos_env₀) ∧
          int_to_string_env clos_env₀ →
      ∃ ck,
        evaluate { s with clock := semanticPrimitives.state.clock s + ck } env
            [App Opapp [Ident («namespace».Short cml_int_to_string_name), e]] =
          (s₁, semanticPrimitives.Rval [Litv (StrLit (int_to_string i))]) := by
  hol4 ⟨s env e s₁ i clos_env₀ clos_env₁ clos_env₂⟩ (rpt strip_tac
  \\ qpat_x_assum (int_to_string_env _) mp_tac
  \\ simp_ [int_to_string_env_def]
  \\ strip_tac
  \\ dxrule evaluate_add_to_clock
  \\ gvs []
  \\ strip_tac
  \\ qabbrev_tac call_env = ({ clos_env₀ with v := «namespace».nsBind (implode (lit "i")) (Litv (IntLit i)) clos_env₀.v })
  \\ reverse (Cases_on (i < 0))
  >- (mp_tac_spec cml_nat_to_string_correct [(HOL.Num i), s₁, call_env, (Ident («namespace».Short (implode (lit "i")))), s₁, x, x'] mp_tac
      \\ impl_tac
      >- (unabbrev_all_tac
          \\ gvs [evaluate_def, nsLookup_nsBind_eq, nsLookup_nsBind_ne, int_of_num_Num, cml_nat_to_string_name_def, has_list_cons_def])
      \\ strip_tac
      \\ qexists_tac (ck + 1)
      \\ unabbrev_all_tac
      \\ gvs [cml_int_to_string_clos_def, cml_int_to_string_body_def, int_to_string_def]
      \\ qabbrev_tac nat_call = (App Opapp [Ident («namespace».Short (implode (lit "nat_to_string"))), Ident («namespace».Short (implode (lit "i")))])
      \\ qpat_x_assum (App Opapp bbb = nat_call) kall_tac
      \\ gvs [evaluate_def, do_opapp_def, evaluate.dec_clock_def, dafny_do_app, do_if_def, do_test_def, nsLookup_nsBind_eq, nsLookup_nsBind_ne])
  \\ mp_tac_spec cml_nat_to_string_correct [(HOL.Num (-i)), s₁, call_env, (App (ast.Arith ast.Sub ast.IntT) [ast.Lit (IntLit 0), Ident («namespace».Short (implode (lit "i")))]), s₁, x, x'] mp_tac
  \\ impl_tac
  >- (unabbrev_all_tac
      \\ gvs [evaluate_def, dafny_do_app, do_arith_def, check_type_def, nsLookup_nsBind_eq, nsLookup_nsBind_ne, int_of_num_Num, cml_nat_to_string_name_def, has_list_cons_def])
  \\ strip_tac
  \\ qexists_tac (ck + 1)
  \\ unabbrev_all_tac
  \\ gvs [cml_int_to_string_clos_def, cml_int_to_string_body_def, int_to_string_def, cml_list_def]
  \\ qabbrev_tac nat_call = (App Opapp [Ident («namespace».Short (implode (lit "nat_to_string"))), App (ast.Arith ast.Sub ast.IntT) [ast.Lit (IntLit 0), Ident («namespace».Short (implode (lit "i")))]])
  \\ qpat_x_assum (App Opapp bbb = nat_call) kall_tac
  \\ gvs [evaluate_def, do_opapp_def, evaluate.dec_clock_def, dafny_do_app, do_if_def, do_test_def, nsLookup_nsBind_eq, nsLookup_nsBind_ne, do_con_check_def, build_conv_def, v_to_list_def, vs_to_string_def, has_list_cons_def]
  \\ hol_have (lit "" = []) by_ (rfl)
  \\ gvs [mlstring.strcat_nil])

/- HOL4: LENGTH xs ≠ 1 ⇒ Stuple xs = Tuple xs -/
theorem Stuple_Tuple (xs : List ast.exp) : ¬LENGTH xs = 1 → Stuple xs = Con none xs := by
  hol4 ⟨⟩ (namedCases_on (xs) ["", "x xs'"]
  \\ gvs [Stuple_def]
  \\ namedCases_on (xs') ["", "x' xs''"]
  \\ gvs [Stuple_def])

/- HOL4: LENGTH xs ≠ 1 ⇒ Pstuple xs = Pcon NONE xs -/
theorem Pstuple_Tuple (xs : List pat) : ¬LENGTH xs = 1 → Pstuple xs = Pcon none xs := by
  hol4 ⟨⟩ (namedCases_on (xs) ["", "x xs'"]
  \\ gvs [Pstuple_def]
  \\ namedCases_on (xs') ["", "x' xs''"]
  \\ gvs [Pstuple_def])

/- HOL4: is_fresh n ∧ ¬is_fresh n' ⇒ n ≠ n' -/
theorem is_fresh_neq (n : mlstring) (n' : mlstring) : is_fresh n ∧ ¬is_fresh n' → ¬n = n' := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [is_fresh_def])
attribute [hol_ss] is_fresh_neq

/- HOL4: nsOptBind (SOME n) x env = nsBind n x env -/
theorem nsOptBind_some_simp {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (n : β) (x : γ) (env : «namespace».namespace α β γ) :
    «namespace».nsOptBind (some n) x env = «namespace».nsBind n x env := by
  hol4 ⟨⟩ (gvs [nsOptBind_def])
attribute [hol_ss] nsOptBind_some_simp

/- HOL4: nsOptBind NONE x env = env -/
theorem nsOptBind_none_simp {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (x : γ) (env : «namespace».namespace α β γ) :
    «namespace».nsOptBind none x env = env := by
  hol4 ⟨⟩ (gvs [nsOptBind_def])
attribute [hol_ss] nsOptBind_none_simp

/- HOL4: no_shadow (set (MAP FST s.locals)) stmt ∧ evaluate_exp s env stmt' = (s',r) ⇒ no_shadow (set (MAP FST s'.locals)) stmt -/
theorem no_shadow_evaluate_exp (s : dafny_semanticPrimitives.state) (stmt : statement) (env : dafny_semanticPrimitives.sem_env) (stmt' : dafny_ast.exp) (s' : dafny_semanticPrimitives.state) (r : exp_result value) :
    no_shadow (LIST_TO_SET (MAP Prod.fst (dafny_semanticPrimitives.state.locals s))) stmt ∧
        evaluate_exp s env stmt' = (s', r) →
      no_shadow (LIST_TO_SET (MAP Prod.fst (dafny_semanticPrimitives.state.locals s'))) stmt := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ imp_res_tac evaluate_exp_with_clock
  \\ gvs [])

/- HOL4: no_shadow (set (MAP FST s.locals)) stmt ∧ evaluate_stmt s env stmt' = (s',r) ⇒ no_shadow (set (MAP FST s'.locals)) stmt -/
theorem no_shadow_evaluate_stmt (s : dafny_semanticPrimitives.state) (stmt : statement) (env : dafny_semanticPrimitives.sem_env) (stmt' : statement) (s' : dafny_semanticPrimitives.state) (r : stmt_result) :
    no_shadow (LIST_TO_SET (MAP Prod.fst (dafny_semanticPrimitives.state.locals s))) stmt ∧
        evaluate_stmt s env stmt' = (s', r) →
      no_shadow (LIST_TO_SET (MAP Prod.fst (dafny_semanticPrimitives.state.locals s'))) stmt := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule evaluate_stmt_locals
  \\ gvs [])

/- HOL4: (val_rel m (BoolV b) v ⇔ v = Boolv b) ∧ (val_rel m (IntV i) v ⇔ v = Litv (IntLit i)) ∧
  (val_rel m (StrV s) v ⇔ v = Litv (StrLit s)) ∧
  (val_rel m (ArrV len loc ty) v ⇔
   ∃loc''. v = Conv NONE [Litv (IntLit (&len)); Loc T loc''] ∧ FLOOKUP m loc = SOME loc'') -/
theorem val_rel_simp (m : fmap Nat Nat) (b : Prop) (v : semanticPrimitives.v) (i : Int) (s : mlstring) (len : Nat) (loc : Nat) (ty : type) :
    val_rel m (value.BoolV b) v = (v = Boolv b) ∧
      val_rel m (value.IntV i) v = (v = Litv (IntLit i)) ∧
        val_rel m (value.StrV s) v = (v = Litv (StrLit s)) ∧
          val_rel m (value.ArrV len loc ty) v =
            ∃ loc'', v = Conv none [Litv (IntLit (int_of_num len)), Loc True loc''] ∧ FLOOKUP m loc = some loc'' := by
  hol4 ⟨⟩ (simp_ [val_rel_cases])

/- HOL4: cml_state_preserved t t -/
theorem cml_state_preserved_refl {α : Type} [Nonempty α] (t : semanticPrimitives.state α) :
    cml_state_preserved t t := by
  hol4 ⟨⟩ (simp_ [cml_state_preserved_def])
attribute [hol_ss] cml_state_preserved_refl

/- HOL4: exp_res_rel m (Rval dfy_v) r_cml ⇔ ∃cml_v. r_cml = Rval [cml_v] ∧ val_rel m dfy_v cml_v -/
theorem exp_res_rel_rval {α : Type} [Nonempty α] (m : fmap Nat Nat) (dfy_v : value) (r_cml : result (List v) α) :
    exp_res_rel m (exp_result.Rval dfy_v) r_cml = ∃ cml_v, r_cml = semanticPrimitives.Rval [cml_v] ∧ val_rel m dfy_v cml_v := by
  hol4 ⟨⟩ (namedCases_on (r_cml) ["vs", "err"]
  \\ gvs []
  \\ namedCases_on (vs) ["", "v rest"]
  \\ gvs []
  \\ Cases_on rest
  \\ gvs [])
attribute [hol_ss] exp_res_rel_rval

/- HOL4: exp_res_rel m (Rerr dfy_err) r_cml ⇔ dfy_err = Rtimeout ∧ r_cml = Rerr (Rabort Rtimeout_error) -/
theorem exp_res_rel_rerr {α : Type} [Nonempty α] (m : fmap Nat Nat) (dfy_err : dafny_semanticPrimitives.error_result) (r_cml : result (List v) α) :
    exp_res_rel m (exp_result.Rerr dfy_err) r_cml =
      (dfy_err = dafny_semanticPrimitives.error_result.Rtimeout ∧ r_cml = semanticPrimitives.Rerr (Rabort Rtimeout_error)) := by
  hol4 ⟨⟩ (namedCases_on (r_cml) ["vs", "err"]
  \\ gvs []
  \\ namedCases_on (err) ["raise", "abort"]
  \\ gvs []
  \\ Cases_on abort
  \\ gvs []
  \\ Cases_on dfy_err
  \\ gvs [])
attribute [hol_ss] exp_res_rel_rerr

/- HOL4: exp_ress_rel m (Rerr dfy_err) rs_cml ⇔ dfy_err = Rtimeout ∧ rs_cml = Rerr (Rabort Rtimeout_error) -/
theorem exp_ress_rel_rerr {α : Type} [Nonempty α] (m : fmap Nat Nat) (dfy_err : dafny_semanticPrimitives.error_result) (rs_cml : result (List v) α) :
    exp_ress_rel m (exp_result.Rerr dfy_err) rs_cml =
      (dfy_err = dafny_semanticPrimitives.error_result.Rtimeout ∧
        rs_cml = semanticPrimitives.Rerr (Rabort Rtimeout_error)) := by
  hol4 ⟨⟩ (namedCases_on (rs_cml) ["vs", "err"]
  \\ gvs []
  \\ namedCases_on (err) ["raise", "abort"]
  \\ gvs []
  \\ Cases_on abort
  \\ gvs []
  \\ Cases_on dfy_err
  \\ gvs [])
attribute [hol_ss] exp_ress_rel_rerr

/- HOL4: exp_ress_rel m (Rval dfy_vs) rs_cml ⇔ ∃cml_vs. rs_cml = Rval cml_vs ∧ LIST_REL (val_rel m) dfy_vs cml_vs -/
theorem exp_ress_rel_rval {α : Type} [Nonempty α] (m : fmap Nat Nat) (dfy_vs : List value) (rs_cml : result (List v) α) :
    exp_ress_rel m (exp_result.Rval dfy_vs) rs_cml =
      ∃ cml_vs, rs_cml = semanticPrimitives.Rval cml_vs ∧ LIST_REL (val_rel m) dfy_vs cml_vs := by
  hol4 ⟨⟩ (namedCases_on (rs_cml) ["vs", "err"]
  \\ gvs [])
attribute [hol_ss] exp_ress_rel_rval

/- HOL4: (stmt_res_rel Rcont r_cml ⇔ ∃vs. r_cml = Rval vs) ∧ (stmt_res_rel (Rstop Sret) r_cml ⇔ ∃v. r_cml = Rerr (Rraise v) ∧ is_ret_exn v) ∧
  (stmt_res_rel (Rstop (Serr Rtimeout)) r_cml ⇔ r_cml = Rerr (Rabort Rtimeout_error)) -/
theorem stmt_res_rel_simp {α : Type} [Nonempty α] (r_cml : result α v) :
    (stmt_res_rel stmt_result.Rcont r_cml = ∃ vs, r_cml = semanticPrimitives.Rval vs) ∧
      (stmt_res_rel (stmt_result.Rstop stop.Sret) r_cml =
          ∃ v, r_cml = semanticPrimitives.Rerr (Rraise v) ∧ is_ret_exn v) ∧
        stmt_res_rel (stmt_result.Rstop (stop.Serr dafny_semanticPrimitives.error_result.Rtimeout)) r_cml =
          (r_cml = semanticPrimitives.Rerr (Rabort Rtimeout_error)) := by
  hol4 ⟨⟩ (namedCases_on (r_cml) ["vs", "err"]
  \\ gvs []
  \\ namedCases_on (err) ["exn", "abrt"]
  \\ gvs []
  \\ Cases_on abrt
  \\ gvs [])
attribute [hol_ss] stmt_res_rel_simp

/- HOL4: read_local s.locals name = SOME dfy_v ∧ state_rel m l s t env ∧ is_fresh name ⇒
  ∃loc cml_v. FLOOKUP l name = SOME loc ∧ store_lookup loc t.refs = SOME (Refv cml_v) ∧ val_rel m dfy_v cml_v ∧ nsLookup env.v (Short name) = SOME (Loc T loc) -/
theorem read_local_some_imp {ffi : Type} [Nonempty ffi] (s : dafny_semanticPrimitives.state) (name : mlstring) (dfy_v : value) (m : fmap Nat Nat) (l : fmap mlstring Nat) (t : semanticPrimitives.state ffi) (env : semanticPrimitives.sem_env v) :
    read_local (dafny_semanticPrimitives.state.locals s) name = some dfy_v ∧ state_rel m l s t env ∧ is_fresh name →
      ∃ loc cml_v,
        FLOOKUP l name = some loc ∧
          store_lookup loc (semanticPrimitives.state.refs t) = some (Refv cml_v) ∧
            val_rel m dfy_v cml_v ∧
              «namespace».nsLookup (semanticPrimitives.sem_env.v env) («namespace».Short name) = some (Loc True loc) := by
  hol4 ⟨⟩ (gvs [state_rel_def, read_local_def, locals_rel_def, AllCaseEqs]
  \\ rpt strip_tac
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: nsLookup (nsBind n v env) (Short n) = SOME v -/
theorem nslookup_nsbind {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (n : γ) (v : α) (env : «namespace».namespace β γ α) :
    «namespace».nsLookup («namespace».nsBind n v env) («namespace».Short n) = some v := by
  hol4 ⟨⟩ (Cases_on env
  \\ gvs [nsBind_def, nsLookup_def])
attribute [hol_ss] nslookup_nsbind

/- HOL4: n ≠ n' ⇒ nsLookup (nsBind n' v env) (Short n) = nsLookup env (Short n) -/
theorem neq_nslookup_nsbind {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (n : α) (n' : α) (v : β) (env : «namespace».namespace γ α β) :
    ¬n = n' →
      «namespace».nsLookup («namespace».nsBind n' v env) («namespace».Short n) =
        «namespace».nsLookup env («namespace».Short n) := by
  hol4 ⟨⟩ (Cases_on env
  \\ gvs [nsBind_def, nsLookup_def])

/- HOL4: state_rel m l s t env ∧ ¬is_fresh n ⇒ state_rel m l s t (env with v := nsBind n v env.v) -/
theorem state_rel_env_push_not_fresh {ffi : Type} [Nonempty ffi] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state ffi) (env : semanticPrimitives.sem_env v) (n : mlstring) (v : semanticPrimitives.v) :
    state_rel m l s t env ∧ ¬is_fresh n →
      state_rel m l s t { env with v := «namespace».nsBind n v (semanticPrimitives.sem_env.v env) } := by
  hol4 ⟨⟩ (gvs [state_rel_def, locals_rel_def]
  \\ rpt strip_tac
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ hol_have (n ≠ var) by_ (metis_tac [])
  \\ gvs [nsLookup_nsBind_ne])

/- HOL4: ¬is_fresh n ∧ state_rel m l s t (env with v := nsBind n v env.v) ⇒ state_rel m l s t env -/
theorem state_rel_env_pop_not_fresh {ffi : Type} [Nonempty ffi] (n : mlstring) (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state ffi) (v : semanticPrimitives.v) (env : semanticPrimitives.sem_env semanticPrimitives.v) :
    ¬is_fresh n ∧ state_rel m l s t { env with v := «namespace».nsBind n v (semanticPrimitives.sem_env.v env) } →
      state_rel m l s t env := by
  hol4 ⟨⟩ (gvs [state_rel_def, locals_rel_def]
  \\ rpt strip_tac
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ hol_have (n ≠ var) by_ (metis_tac [])
  \\ gvs [nsLookup_nsBind_ne])

/- HOL4: is_fresh n ⇒ n ≠ «dfy_» ^ sfx -/
theorem is_fresh_not_dfy_pfx (n : mlstring) (sfx : mlstring) :
    is_fresh n → ¬n = strcat (implode (lit "dfy_")) sfx := by
  hol4 ⟨⟩ (Cases_on n
  \\ simp_ [is_fresh_def, isprefix_thm])

/- HOL4: EVERY (λn. is_fresh n) ns ⇒ ∀sfx. EVERY (λn. n ≠ «dfy_» ^ sfx) ns -/
theorem every_is_fresh_not_dfy (ns : List mlstring) :
    EVERY (fun n => is_fresh n) ns → ∀ (sfx : mlstring), EVERY (fun n => ¬n = strcat (implode (lit "dfy_")) sfx) ns := by
  hol4 ⟨⟩ (simp_ [EVERY_MEM, MEM_MAP]
  \\ rpt strip_tac
  \\ last_x_assum (also drule (plain disch_then assume_tac))
  \\ fs [is_fresh_def, isprefix_thm])

/- HOL4: EVERY (λn. is_fresh n) ns ⇒ EVERY (λn. n ≠ cml_int_to_string_name) ns -/
theorem every_is_fresh_not_int_to_string (ns : List mlstring) :
    EVERY (fun n => is_fresh n) ns → EVERY (fun n => ¬n = cml_int_to_string_name) ns := by
  hol4 ⟨⟩ (simp_ [EVERY_MEM, MEM_MAP]
  \\ rpt strip_tac
  \\ last_x_assum (also drule (plain disch_then assume_tac))
  \\ fs [is_fresh_def, isprefix_thm])

/- HOL4: (∀n. is_fresh n ⇒ nsLookup env_v (Short n) = nsLookup env_v' (Short n)) ∧ locals_rel m l s_locals t_refs env_v ⇒ locals_rel m l s_locals t_refs env_v' -/
theorem locals_rel_env_change (env_v : «namespace».namespace mlstring mlstring v) (env_v' : «namespace».namespace mlstring mlstring v) (m : fmap Nat Nat) (l : fmap mlstring Nat) (s_locals : List (mlstring × Option value)) (t_refs : List (store_v v)) :
    (∀ (n : mlstring),
          is_fresh n →
            «namespace».nsLookup env_v («namespace».Short n) = «namespace».nsLookup env_v' («namespace».Short n)) ∧
        locals_rel m l s_locals t_refs env_v →
      locals_rel m l s_locals t_refs env_v' := by
  hol4 ⟨⟩ (gvs [locals_rel_def]
  \\ rpt strip_tac
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ rpt (first_x_assum irule_at)
  \\ last_x_assum (also drule (plain disch_then assume_tac))
  \\ gvs [])

/- HOL4: (∀n. is_fresh n ⇒ nsLookup env.v (Short n) = nsLookup env'.v (Short n)) ∧ state_rel m l s t env ⇒ state_rel m l s t env' -/
theorem state_rel_env_change {α : Type} [Nonempty α] (env : semanticPrimitives.sem_env v) (env' : semanticPrimitives.sem_env v) (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state α) :
    (∀ (n : mlstring),
          is_fresh n →
            «namespace».nsLookup (semanticPrimitives.sem_env.v env) («namespace».Short n) =
              «namespace».nsLookup (semanticPrimitives.sem_env.v env') («namespace».Short n)) ∧
        state_rel m l s t env →
      state_rel m l s t env' := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [state_rel_def]
  \\ irule locals_rel_env_change
  \\ first_x_assum irule_at
  \\ gvs [])

/- HOL4: (∀n. isPrefix «dfy_» n ⇒ nsLookup env_cml.v (Short n) = nsLookup env_cml'.v (Short n)) ∧
  (∃clos_env. nsLookup env_cml'.v (Short «int_to_string») = SOME (cml_int_to_string_clos clos_env) ∧ int_to_string_env clos_env) ∧ has_cons env_cml'.c ∧
  env_rel env_dfy env_cml ⇒
  env_rel env_dfy env_cml' -/
theorem env_rel_env_change (env_cml : semanticPrimitives.sem_env v) (env_cml' : semanticPrimitives.sem_env v) (env_dfy : dafny_semanticPrimitives.sem_env) :
    (∀ (n : mlstring),
          isPrefix (implode (lit "dfy_")) n →
            «namespace».nsLookup (semanticPrimitives.sem_env.v env_cml) («namespace».Short n) =
              «namespace».nsLookup (semanticPrimitives.sem_env.v env_cml') («namespace».Short n)) ∧
        (∃ clos_env,
            «namespace».nsLookup (semanticPrimitives.sem_env.v env_cml')
                  («namespace».Short (implode (lit "int_to_string"))) =
                some (cml_int_to_string_clos clos_env) ∧
              int_to_string_env clos_env) ∧
          has_cons (semanticPrimitives.sem_env.c env_cml') ∧ env_rel env_dfy env_cml →
      env_rel env_dfy env_cml' := by
  hol4 ⟨⟩ (simp_ [env_rel_def]
  \\ rpt strip_tac
  >- (gvs [])
  >- (qexists_tac (clos_env)
      \\ gvs [])
  \\ first_x_assum drule
  \\ rpt strip_tac
  \\ first_x_assum (qspecl_then [strcat (implode (lit "dfy_")) name] mp_tac)
  \\ simp_ [isprefix_strcat]
  \\ gvs [])

/- HOL4: state_rel m l s t env ∧ LLOOKUP s.heap dfy_loc = SOME (HArr dfy_arr ty) ∧ FLOOKUP m dfy_loc = SOME cml_loc ⇒
  ∃cml_arr. store_lookup cml_loc t.refs = SOME (Varray cml_arr) ∧ LIST_REL (val_rel m) dfy_arr cml_arr -/
theorem state_rel_llookup {α : Type} [Nonempty α] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state α) (env : semanticPrimitives.sem_env v) (dfy_loc : Nat) (dfy_arr : List value) (ty : type) (cml_loc : Nat) :
    state_rel m l s t env ∧
        oEL dfy_loc (dafny_semanticPrimitives.state.heap s) = some (heap_value.HArr dfy_arr ty) ∧
          FLOOKUP m dfy_loc = some cml_loc →
      ∃ cml_arr,
        store_lookup cml_loc (semanticPrimitives.state.refs t) = some (Varray cml_arr) ∧
          LIST_REL (val_rel m) dfy_arr cml_arr := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [state_rel_def, array_rel_def]
  \\ last_x_assum drule
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: ∀name members member cml_funs.
    get_member_aux name members = SOME member ∧ result_mmap from_member_decl members = INR cml_funs ⇒
    ∃cml_param cml_body. from_member_decl member = INR («dfy_» ^ name,cml_param,cml_body) ∧ find_recfun («dfy_» ^ name) cml_funs = SOME (cml_param,cml_body) -/
theorem find_recfun_some_aux (name : mlstring) (members : List member_decl) (member : member_decl) (cml_funs : List (mlstring × mlstring × ast.exp)) :
    get_member_aux name members = some member ∧ result_mmap from_member_decl members = Sum.inr cml_funs →
      ∃ cml_param cml_body,
        from_member_decl member = Sum.inr (strcat (implode (lit "dfy_")) name, cml_param, cml_body) ∧
          find_recfun (strcat (implode (lit "dfy_")) name) cml_funs = some (cml_param, cml_body) := by
  hol4 ⟨name members member cml_funs⟩ (Induct_on members
  \\ gvs [get_member_aux_def]
  \\ (qx_gen_tac member
      \\ qx_gen_tac name)
  \\ rpt strip_tac
  \\ namedCases_on (member) ["mem_n _ _ _ _ _ _ _ _", "mem_n _ _ _ _ _ _"]
  \\ Cases_on (mem_n = name)
  \\ gvs []
  \\ gvs [result_mmap_def, from_member_decl_def, set_up_cml_fun_def, oneline bind_def, AllCaseEqs]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ simp_ [Once find_recfun_def])

/- HOL4: get_member name prog = SOME member ∧ result_mmap from_member_decl (dest_program prog) = INR cml_funs ⇒
  ∃cml_param cml_body. from_member_decl member = INR («dfy_» ^ name,cml_param,cml_body) ∧ find_recfun («dfy_» ^ name) cml_funs = SOME (cml_param,cml_body) -/
theorem find_recfun_some (name : mlstring) (prog : program) (member : member_decl) (cml_funs : List (mlstring × mlstring × ast.exp)) :
    get_member name prog = some member ∧ result_mmap from_member_decl (dest_program prog) = Sum.inr cml_funs →
      ∃ cml_param cml_body,
        from_member_decl member = Sum.inr (strcat (implode (lit "dfy_")) name, cml_param, cml_body) ∧
          find_recfun (strcat (implode (lit "dfy_")) name) cml_funs = some (cml_param, cml_body) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ namedCases_on (prog) ["members"]
  \\ gvs [get_member_def, dest_program_def]
  \\ drule_all find_recfun_some_aux
  \\ gvs [])

/- HOL4: callable_rel prog name reclos ⇒
  ∃clos_env env cml_funs member.
    reclos = Recclosure env cml_funs («dfy_» ^ name) ∧ get_member name prog = SOME member ∧ result_mmap from_member_decl (dest_program prog) = INR cml_funs ∧
    ALL_DISTINCT (MAP (λ(f,x,e). f) cml_funs) ∧ has_cons env.c ∧ nsLookup env.v (Short cml_int_to_string_name) = SOME (cml_int_to_string_clos clos_env) ∧
    int_to_string_env clos_env -/
theorem callable_rel_inversion (prog : program) (name : mlstring) (reclos : v) :
    callable_rel prog name reclos →
      ∃ clos_env env cml_funs member,
        reclos = Recclosure env cml_funs (strcat (implode (lit "dfy_")) name) ∧
          get_member name prog = some member ∧
            result_mmap from_member_decl (dest_program prog) = Sum.inr cml_funs ∧
              ALL_DISTINCT (MAP (fun (f, (_, _)) => f) cml_funs) ∧
                has_cons (semanticPrimitives.sem_env.c env) ∧
                  «namespace».nsLookup (semanticPrimitives.sem_env.v env) («namespace».Short cml_int_to_string_name) =
                      some (cml_int_to_string_clos clos_env) ∧
                    int_to_string_env clos_env := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [callable_rel_cases]
  \\ first_x_assum irule_at
  \\ simp_ [])

/- HOL4: nsLookup (nsBind k x b) (Short k) = SOME x -/
theorem nsLookup_nsBind {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (k : γ) (x : α) (b : «namespace».namespace β γ α) :
    «namespace».nsLookup («namespace».nsBind k x b) («namespace».Short k) = some x := by
  hol4 ⟨⟩ (Cases_on b
  \\ gvs [nsLookup_def, nsBind_def])

/- HOL4: k' ≠ k ⇒ nsLookup (nsBind k' x b) (Short k) = nsLookup b (Short k) -/
theorem nsLookup_nsBind_neq {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (k' : α) (k : α) (x : β) (b : «namespace».namespace γ α β) :
    ¬k' = k →
      «namespace».nsLookup («namespace».nsBind k' x b) («namespace».Short k) =
        «namespace».nsLookup b («namespace».Short k) := by
  hol4 ⟨⟩ (Cases_on b
  \\ gvs [nsLookup_def, nsBind_def])

/- HOL4: ∀name members member cml_funs' cml_funs env env₂_v.
    get_member_aux name members = SOME member ∧ result_mmap from_member_decl members = INR cml_funs ⇒
    nsLookup (FOLDR (λ(f,x,e) env₁. nsBind f (Recclosure env cml_funs' f) env₁) env₂_v cml_funs) (Short («dfy_» ^ name)) =
    SOME (Recclosure env cml_funs' («dfy_» ^ name)) -/
theorem nslookup_build_rec_env_reclos_aux (name : mlstring) (members : List member_decl) (member : member_decl) (cml_funs' : List (mlstring × mlstring × ast.exp)) (cml_funs : List (mlstring × mlstring × ast.exp)) (env : semanticPrimitives.sem_env v) (env₂_v : «namespace».namespace mlstring mlstring v) :
    get_member_aux name members = some member ∧ result_mmap from_member_decl members = Sum.inr cml_funs →
      «namespace».nsLookup
          (FOLDR (fun (f, (_, _)) => fun env₁ => «namespace».nsBind f (Recclosure env cml_funs' f) env₁) env₂_v cml_funs)
          («namespace».Short (strcat (implode (lit "dfy_")) name)) =
        some (Recclosure env cml_funs' (strcat (implode (lit "dfy_")) name)) := by
  hol4 ⟨name members member cml_funs' cml_funs env env₂_v⟩ (Induct_on members
  \\ gvs [get_member_aux_def]
  \\ (qx_gen_tac member'
      \\ qx_gen_tac name)
  \\ rpt strip_tac
  \\ namedCases_on (member') ["mem_n _ _ _ _ _ _ _ _", "mem_n _ _ _ _ _ _"]
  \\ Cases_on (mem_n = name)
  \\ gvs []
  \\ gvs [result_mmap_def, from_member_decl_def, set_up_cml_fun_def, oneline bind_def, AllCaseEqs]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ gvs [build_rec_env_def, nsLookup_nsBind, nsLookup_nsBind_neq])

/- HOL4: get_member name prog = SOME member ∧ result_mmap from_member_decl (dest_program prog) = INR cml_funs ∧ ALL_DISTINCT (MAP (λ(f,x,e). f) cml_funs) ∧
  has_cons env.c ∧ nsLookup env.v (Short «int_to_string») = SOME (cml_int_to_string_clos clos_env) ∧ int_to_string_env clos_env ⇒
  ∃reclos.
    nsLookup (build_rec_env cml_funs env env'_v) (Short («dfy_» ^ name)) = SOME reclos ∧ callable_rel prog name reclos ∧
    reclos = Recclosure env cml_funs («dfy_» ^ name) -/
theorem nslookup_build_rec_env_reclos (name : mlstring) (prog : program) (member : member_decl) (cml_funs : List (mlstring × mlstring × ast.exp)) (env : semanticPrimitives.sem_env v) (clos_env : semanticPrimitives.sem_env v) (env'_v : «namespace».namespace mlstring mlstring v) :
    get_member name prog = some member ∧
        result_mmap from_member_decl (dest_program prog) = Sum.inr cml_funs ∧
          ALL_DISTINCT (MAP (fun (f, (_, _)) => f) cml_funs) ∧
            has_cons (semanticPrimitives.sem_env.c env) ∧
              «namespace».nsLookup (semanticPrimitives.sem_env.v env)
                    («namespace».Short (implode (lit "int_to_string"))) =
                  some (cml_int_to_string_clos clos_env) ∧
                int_to_string_env clos_env →
      ∃ reclos,
        «namespace».nsLookup (build_rec_env cml_funs env env'_v)
              («namespace».Short (strcat (implode (lit "dfy_")) name)) =
            some reclos ∧
          callable_rel prog name reclos ∧ reclos = Recclosure env cml_funs (strcat (implode (lit "dfy_")) name) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ namedCases_on (prog) ["members"]
  \\ gvs [build_rec_env_def]
  \\ gvs [get_member_def, dest_program_def]
  \\ drule_all nslookup_build_rec_env_reclos_aux
  \\ disch_then (qspecl_then [cml_funs, env, env'_v] mp_tac)
  \\ rpt strip_tac
  \\ gvs []
  \\ gvs [callable_rel_cases]
  \\ gvs [get_member_def, dest_program_def]
  \\ conj_tac
  >- (gvs [])
  \\ qexists_tac (clos_env)
  \\ gvs [])

/- HOL4: store_preserve m base xs ys ⇒ LENGTH xs ≤ LENGTH ys -/
theorem store_preserve_length {α : Type} [Nonempty α] (m : Nat → Prop) (base : Nat) (xs : List (store_v α)) (ys : List (store_v α)) :
    store_preserve m base xs ys → LENGTH xs ≤ LENGTH ys := by
  hol4 ⟨⟩ (simp_ [store_preserve_def])

/- HOL4: store_preserve m base' xs ys ∧ base ≤ base' ⇒ store_preserve m base xs ys -/
theorem store_preserve_weaken_base {α : Type} [Nonempty α] (m : Nat → Prop) (base' : Nat) (xs : List (store_v α)) (ys : List (store_v α)) (base : Nat) :
    store_preserve m base' xs ys ∧ base ≤ base' → store_preserve m base xs ys := by
  hol4 ⟨⟩ (simp_ [store_preserve_def])

/- HOL4: store_preserve_all xs ys ⇒ LENGTH xs ≤ LENGTH ys -/
theorem store_preserve_all_length {α : Type} [Nonempty α] (xs : List (store_v α)) (ys : List (store_v α)) :
    store_preserve_all xs ys → LENGTH xs ≤ LENGTH ys := by
  hol4 ⟨⟩ (simp_ [store_preserve_all_def]
  \\ strip_tac
  \\ drule store_preserve_length
  \\ simp_ [])

/- HOL4: store_preserve m base xs xs -/
theorem store_preserve_same {α : Type} [Nonempty α] (m : Nat → Prop) (base : Nat) (xs : List (store_v α)) :
    store_preserve m base xs xs := by
  hol4 ⟨⟩ (gvs [store_preserve_def])
attribute [hol_ss] store_preserve_same

/- HOL4: store_preserve_all xs xs -/
theorem store_preserve_all_same {α : Type} [Nonempty α] (xs : List (store_v α)) : store_preserve_all xs xs := by
  hol4 ⟨⟩ (gvs [store_preserve_all_def])
attribute [hol_ss] store_preserve_all_same

/- HOL4: store_preserve m base (xs ++ ys) zs ⇒ store_preserve m base xs zs -/
theorem store_preserve_decat {α : Type} [Nonempty α] (m : Nat → Prop) (base : Nat) (xs : List (store_v α)) (ys : List (store_v α)) (zs : List (store_v α)) :
    store_preserve m base (APPEND xs ys) zs → store_preserve m base xs zs := by
  hol4 ⟨⟩ (gvs [store_preserve_def, store_lookup_def, EL_APPEND])

/- HOL4: store_preserve_all xs ys ∧ store_preserve_all ys zs ⇒ store_preserve_all xs zs -/
theorem store_preserve_all_trans {α : Type} [Nonempty α] (xs : List (store_v α)) (ys : List (store_v α)) (zs : List (store_v α)) :
    store_preserve_all xs ys ∧ store_preserve_all ys zs → store_preserve_all xs zs := by
  hol4 ⟨⟩ (gvs [store_preserve_all_def, store_preserve_def])

/- HOL4: store_preserve_all xs ys ⇒ store_preserve_all xs (ys ++ zs) -/
theorem store_preserve_all_concat {α : Type} [Nonempty α] (xs : List (store_v α)) (ys : List (store_v α)) (zs : List (store_v α)) :
    store_preserve_all xs ys → store_preserve_all xs (APPEND ys zs) := by
  hol4 ⟨⟩ (gvs [store_preserve_all_def, store_preserve_def, store_lookup_def, EL_APPEND])

/- HOL4: store_preserve_all (xs ++ ys) zs ⇒ store_preserve_all xs zs -/
theorem store_preserve_all_decat {α : Type} [Nonempty α] (xs : List (store_v α)) (ys : List (store_v α)) (zs : List (store_v α)) :
    store_preserve_all (APPEND xs ys) zs → store_preserve_all xs zs := by
  hol4 ⟨⟩ (gvs [store_preserve_all_def, store_preserve_def, store_lookup_def, EL_APPEND])

/- HOL4: locals_rel m l s.locals t.refs env ∧ store_preserve_all t.refs t'.refs ⇒ locals_rel m l s.locals t'.refs env -/
theorem store_preserve_all_locals_rel {ffi : Type} [Nonempty ffi] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state ffi) (env : «namespace».namespace mlstring mlstring v) (t' : semanticPrimitives.state ffi) :
    locals_rel m l (dafny_semanticPrimitives.state.locals s) (semanticPrimitives.state.refs t) env ∧
        store_preserve_all (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') →
      locals_rel m l (dafny_semanticPrimitives.state.locals s) (semanticPrimitives.state.refs t') env := by
  hol4 ⟨⟩ (gvs [locals_rel_def, store_preserve_all_def, store_preserve_def]
  \\ rpt strip_tac
  >- (last_x_assum drule
      \\ gvs [])
  \\ qpat_x_assum (∀ _ _, ALOOKUP _ _ = _ ∧ _ → _) drule_all
  \\ rpt strip_tac
  \\ qexists_tac (loc)
  \\ gvs []
  \\ qexists_tac (x)
  \\ gvs []
  \\ first_x_assum irule
  \\ gvs [store_lookup_def])

/- HOL4: store_preserve_all xs ys ⇒ store_preserve m base xs ys -/
theorem store_preserve_all_weaken {α : Type} [Nonempty α] (xs : List (store_v α)) (ys : List (store_v α)) (m : Nat → Prop) (base : Nat) :
    store_preserve_all xs ys → store_preserve m base xs ys := by
  hol4 ⟨⟩ (gvs [store_preserve_all_def, store_preserve_def, store_lookup_def])

/- HOL4: state_rel m l s t env ∧ state_rel m l s' t' env' ∧ store_preserve_all t.refs t'.refs ⇒ state_rel m l (restore_caller s' s) t' env -/
theorem state_rel_restore_caller {ffi : Type} [Nonempty ffi] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state ffi) (env : semanticPrimitives.sem_env v) (s' : dafny_semanticPrimitives.state) (t' : semanticPrimitives.state ffi) (env' : semanticPrimitives.sem_env v) :
    state_rel m l s t env ∧
        state_rel m l s' t' env' ∧
          store_preserve_all (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') →
      state_rel m l (restore_caller s' s) t' env := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [restore_caller_def, state_rel_def]
  \\ irule store_preserve_all_locals_rel
  \\ last_x_assum irule_at
  \\ gvs [])

/- HOL4: LENGTH (gen_arg_names xs) = LENGTH xs -/
theorem gen_arg_names_len {α : Type} [Nonempty α] (xs : List α) : LENGTH (gen_arg_names xs) = LENGTH xs := by
  hol4 ⟨⟩ (gvs [gen_arg_names_def])
attribute [hol_ss] gen_arg_names_len

/- HOL4: env_rel env_dfy env_cml ∧ get_member name env_dfy.prog = SOME member ⇒
  is_fresh_member member ∧ no_shadow_method member ∧ no_assert_member member ∧
  ∃reclos. nsLookup env_cml.v (Short («dfy_» ^ name)) = SOME reclos ∧ callable_rel env_dfy.prog name reclos -/
theorem env_rel_nsLookup (env_dfy : dafny_semanticPrimitives.sem_env) (env_cml : semanticPrimitives.sem_env v) (name : mlstring) (member : member_decl) :
    env_rel env_dfy env_cml ∧ get_member name (dafny_semanticPrimitives.sem_env.prog env_dfy) = some member →
      is_fresh_member member ∧
        no_shadow_method member ∧
          no_assert_member member ∧
            ∃ reclos,
              «namespace».nsLookup (semanticPrimitives.sem_env.v env_cml)
                    («namespace».Short (strcat (implode (lit "dfy_")) name)) =
                  some reclos ∧
                callable_rel (dafny_semanticPrimitives.sem_env.prog env_dfy) name reclos := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [env_rel_def]
  \\ res_tac)

/- HOL4: map_from_exp [] = INR [] -/
theorem map_from_exp_empty : map_from_exp [] = Sum.inr [] := by
  hol4 ⟨⟩ (gvs [from_exp_def])
attribute [hol_ss] map_from_exp_empty

/- HOL4: ∀xs id. xs ≠ [] ⇒ cml_apps id xs = Apps id xs -/
theorem cml_apps_apps (xs : List ast.exp) (id : ast.exp) : ¬xs = [] → cml_apps id xs = Apps id xs := by
  hol4 ⟨xs id⟩ (Cases_on xs
  \\ gvs [cml_apps_def])

/- HOL4: ∀es cml_es. map_from_exp es = INR cml_es ⇒ LENGTH cml_es = LENGTH es -/
theorem map_from_exp_len (es : List dafny_ast.exp) (cml_es : List ast.exp) :
    map_from_exp es = Sum.inr cml_es → LENGTH cml_es = LENGTH es := by
  hol4 ⟨es cml_es⟩ (Induct_on es
  \\ rpt strip_tac
  \\ gvs [from_exp_def, oneline bind_def, AllCaseEqs])

/- HOL4: ∀s env es s' vs. evaluate_exps s env es = (s',Rval vs) ⇒ LENGTH vs = LENGTH es -/
theorem evaluate_exps_length (s : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (es : List dafny_ast.exp) (s' : dafny_semanticPrimitives.state) (vs : List value) :
    evaluate_exps s env es = (s', exp_result.Rval vs) → LENGTH vs = LENGTH es := by
  hol4 ⟨s env es s' vs⟩ (Induct_on es
  \\ rpt strip_tac
  \\ gvs [evaluate_exp_def, AllCaseEqs]
  \\ res_tac)

/- HOL4: enumerate_from offset (n::ns) = (n,offset)::enumerate_from (offset + 1) ns -/
theorem enumerate_from_cons {α : Type} [Nonempty α] (offset : Nat) (n : α) (ns : List α) :
    enumerate_from offset (n :: ns) = (n, offset) :: enumerate_from (offset + 1) ns := by
  hol4 ⟨⟩ (gvs [enumerate_from_def]
  \\ irule MAPi_CONG
  \\ gvs [])

/- HOL4: ∀offset xs ys. enumerate_from offset (xs ++ ys) = enumerate_from offset xs ++ enumerate_from (offset + LENGTH xs) ys -/
theorem enumerate_from_append {α : Type} [Nonempty α] (offset : Nat) (xs : List α) (ys : List α) :
    enumerate_from offset (APPEND xs ys) = APPEND (enumerate_from offset xs) (enumerate_from (offset + LENGTH xs) ys) := by
  hol4 ⟨offset xs ys⟩ (Induct_on xs
  >- gvs [enumerate_from_def]
  \\ rpt strip_tac
  \\ gvs [enumerate_from_cons])

/- HOL4: mk_locals_map (xs ++ ys) offset = mk_locals_map xs offset |++ enumerate_from (offset + LENGTH xs) ys -/
theorem mk_locals_map_append (xs : List mlstring) (ys : List mlstring) (offset : Nat) :
    mk_locals_map (APPEND xs ys) offset = FUPDATE_LIST (mk_locals_map xs offset) (enumerate_from (offset + LENGTH xs) ys) := by
  hol4 ⟨⟩ (gvs [mk_locals_map_def]
  \\ gvs [enumerate_from_append, FUPDATE_LIST_APPEND])

/- HOL4: helper (LENGTH_MAPi) -/
theorem LENGTH_MAPi {α β : Type} (f : Nat → α → β) (l : List α) : (MAPi f l).length = l.length := by
  induction l generalizing f with
  | nil => rfl
  | cons h t ih => simp [MAPi, ih]

/- HOL4: helper (EL_MAPi) -/
theorem EL_MAPi {α β : Type} [Nonempty α] [Nonempty β] (f : Nat → α → β) (l : List α) (n : Nat) :
    n < l.length → EL n (MAPi f l) = f n (EL n l) := by
  induction l generalizing f n with
  | nil => simp
  | cons h t ih =>
    cases n with
    | zero => intro _; simp [MAPi, EL, HD]
    | succ n => intro hn; simpa [MAPi, EL] using ih (fun k => f (k + 1)) n (by simpa using hn)

/- HOL4: INJ (λn. (mk_locals_map ns offset)⟨n⟩) (FDOM (mk_locals_map ns offset)) 𝕌(:num) -/
theorem inj_mk_locals_map (ns : List mlstring) (offset : Nat) :
    INJ (fun n => FAPPLY (mk_locals_map ns offset) n) (FDOM (mk_locals_map ns offset)) UNIV := by
  hol4 ⟨⟩ (gvs [INJ_DEF]
  \\ rpt strip_tac
  \\ gvs [mk_locals_map_def, enumerate_from_def]
  \\ qabbrev_tac kvs = (MAPi (fun i n => (n, offset + i)) ns)
  \\ namedCases_on (ALOOKUP kvs.reverse x) ["", "a"]
  \\ namedCases_on (ALOOKUP kvs.reverse y) ["", "b"]
  >- (gvs [TO_FLOOKUP, flookup_fupdate_list])
  >- (gvs [TO_FLOOKUP, flookup_fupdate_list])
  >- (gvs [TO_FLOOKUP, flookup_fupdate_list])
  \\ hol_have (FLOOKUP (FUPDATE_LIST FEMPTY kvs) x = some a) by_ (gvs [flookup_fupdate_list])
  \\ hol_have (FLOOKUP (FUPDATE_LIST FEMPTY kvs) y = some b) by_ (gvs [flookup_fupdate_list])
  \\ imp_res_tac ALOOKUP_MEM
  \\ unabbrev_all_tac
  \\ gvs [FLOOKUP_DEF]
  \\ gvs [MEM_EL, EL_MAPi, LENGTH_MAPi])

/- HOL4: ∀offset. MAP FST (enumerate_from offset vars) = vars -/
theorem FST_enumerate_from {α : Type} [Nonempty α] (vars : List α) (offset : Nat) :
    MAP Prod.fst (enumerate_from offset vars) = vars := by
  hol4 ⟨offset⟩ (Induct_on vars
  >- gvs [enumerate_from_def]
  \\ gvs [enumerate_from_cons])
attribute [hol_ss] FST_enumerate_from

/- HOL4: (λi n. (n,i + x)) ∘ SUC = (λi n. (n,i + (x + 1))) -/
theorem lambda_SUC {α : Type} [Nonempty α] (x : Nat) :
    (fun (i : Nat) (n : α) => (n, i + x)) ∘ Nat.succ = fun (i : Nat) (n : α) => (n, i + (x + ((1 : Nat) : Nat))) := by
  hol4 ⟨⟩ (gvs [FUN_EQ_THM])
attribute [hol_ss] lambda_SUC

/- HOL4: ∀i vars offset. i < LENGTH vars ∧ ALL_DISTINCT vars ⇒ ALOOKUP (enumerate_from offset vars) vars❲i❳ = SOME (i + offset) -/
theorem ALOOKUP_enumerate_from {α : Type} [Nonempty α] (i : Nat) (vars : List α) (offset : Nat) :
    i < LENGTH vars ∧ ALL_DISTINCT vars → ALOOKUP (enumerate_from offset vars) (EL i vars) = some (i + offset) := by
  hol4 ⟨i vars offset⟩ (Induct_on vars
  \\ gvs [enumerate_from_def]
  \\ rpt strip_tac
  \\ Cases_on i
  >- (gvs [EL])
  \\ hol_have (h ≠ EL n vars) by_ (hol_have (MEM (EL n vars) vars) by_
                                     (irule EL_MEM
                                      \\ gvs [])
                                   \\ metis_tac [])
  \\ first_x_assum (qspecl_then [n, (offset + 1)] mp_tac)
  \\ gvs [EL, TL, Nat.add_assoc])

/- HOL4: ∀vars offset. i ∈ FRANGE (mk_locals_map vars offset) ∧ ALL_DISTINCT vars ⇒ offset ≤ i ∧ i < LENGTH vars + offset -/
theorem FRANGE_mk_locals_map (i : Nat) (vars : List mlstring) (offset : Nat) :
    IN i (FRANGE (mk_locals_map vars offset)) ∧ ALL_DISTINCT vars → offset ≤ i ∧ i < LENGTH vars + offset := by
  hol4 ⟨vars offset⟩ (gvs [mk_locals_map_def, TO_FLOOKUP, flookup_update_list_some]
  \\ (strip_tac
      \\ strip_tac
      \\ strip_tac)
  \\ (rename1 (ALOOKUP _ k))
  \\ with_thm alookup_distinct_reverse (qspecl_then [enumerate_from offset vars, k] assume_tac)
  \\ fs []
  \\ pop_assum kall_tac
  \\ (drule ALOOKUP_find_index_SOME
      \\ disch_then assume_tac)
  \\ gvs []
  \\ gvs [find_index_ALL_DISTINCT_EL_eq]
  \\ gvs [enumerate_from_def, LENGTH_MAPi, EL_MAPi, LENGTH]
  \\ decide_tac)

/- HOL4: LENGTH vs = LENGTH ns ⇒ nsAppend (alist_to_ns (ZIP (ns,vs))) (nsBind n v env) = nsAppend (alist_to_ns (ZIP (SNOC n ns,SNOC v vs))) env -/
theorem nsappend_alist_to_ns_nsbind {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (vs : List α) (ns : List β) (n : β) (v : α) (env : «namespace».namespace γ β α) :
    LENGTH vs = LENGTH ns →
      «namespace».nsAppend («namespace».alist_to_ns (ZIP (ns, vs))) («namespace».nsBind n v env) =
        «namespace».nsAppend («namespace».alist_to_ns (ZIP (SNOC n ns, SNOC v vs))) env := by
  hol4 ⟨⟩ (strip_tac
  \\ Cases_on env
  \\ simp_ [alist_to_ns_def, nsBind_def, nsAppend_def]
  \\ hol_have (ZIP (SNOC n ns, SNOC v vs) = ZIP (ns, vs) ++ [(n, v)]) by_
       (simp_ [SNOC_APPEND]
        \\ with_thm ZIP_APPEND (qspecl_then [ns, [n], vs, [v]] mp_tac)
        \\ gvs [ZIP, APPEND])
  \\ gvs [])

/- HOL4: nsAppend (alist_to_ns (REVERSE xs ++ [(n,v)])) env_v = nsAppend (alist_to_ns (REVERSE xs)) (nsBind n v env_v) -/
theorem nsappend_alist_to_ns_reverse_cons {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (xs : List (β × γ)) (n : β) (v : γ) (env_v : «namespace».namespace α β γ) :
    «namespace».nsAppend («namespace».alist_to_ns (APPEND (REVERSE xs) [(n, v)])) env_v =
      «namespace».nsAppend («namespace».alist_to_ns (REVERSE xs)) («namespace».nsBind n v env_v) := by
  hol4 ⟨⟩ (Cases_on env_v
  \\ gvs [alist_to_ns_def, nsAppend_def, nsBind_def])

/- HOL4: add_refs_to_env env_v (n::ns) offset = add_refs_to_env (nsBind n (Loc T offset) env_v) ns (offset + 1) -/
theorem add_refs_to_env_cons (env_v : «namespace».namespace mlstring mlstring v) (n : mlstring) (ns : List mlstring) (offset : Nat) :
    add_refs_to_env env_v (n :: ns) offset =
      add_refs_to_env («namespace».nsBind n (Loc True offset) env_v) ns (offset + 1) := by
  hol4 ⟨⟩ (gvs [add_refs_to_env_def, enumerate_from_cons, nsappend_alist_to_ns_reverse_cons])

/- HOL4: ∀params vs s env body.
    LIST_REL (λn v. nsLookup env.v (Short n) = SOME v) params vs ∧ ALL_DISTINCT params ⇒
    evaluate s env [set_up_in_refs params body] =
    evaluate (s with refs := s.refs ++ MAP Refv vs) (env with v := add_refs_to_env env.v params (LENGTH s.refs)) [body] -/
theorem evaluate_set_up_in_refs {ffi : Type} [Nonempty ffi] (params : List mlstring) (vs : List v) (s : semanticPrimitives.state ffi) (env : semanticPrimitives.sem_env v) (body : ast.exp) :
    LIST_REL (fun n v => «namespace».nsLookup (semanticPrimitives.sem_env.v env) («namespace».Short n) = some v) params
          vs ∧
        ALL_DISTINCT params →
      evaluate s env [set_up_in_refs params body] =
        evaluate { s with refs := APPEND (semanticPrimitives.state.refs s) (MAP Refv vs) }
          { env with
            v := add_refs_to_env (semanticPrimitives.sem_env.v env) params (LENGTH (semanticPrimitives.state.refs s)) }
          [body] := by
  hol4 ⟨params vs s env body⟩ (Induct_on params
  \\ rpt strip_tac
  >- (gvs [set_up_in_refs_def, add_refs_to_env_def, enumerate_from_def])
  \\ Cases_on vs
  >- (gvs [LIST_REL])
  \\ gvs [set_up_in_refs_def, evaluate_def, dafny_do_app, store_alloc_def, LIST_REL, add_refs_to_env_cons]
  \\ first_x_assum (qspecl_then [t, { s with refs := s.refs ++ [Refv h'] }, { env with v := «namespace».nsBind h (Loc True (LENGTH s.refs)) env.v }, body] mp_tac)
  \\ impl_tac
  >- (gvs [LIST_REL_EL_EQN]
      \\ rpt strip_tac
      \\ hol_have (h ≠ EL n params) by_
           (hol_have (MEM (EL n params) params) by_
              (irule EL_MEM
               \\ gvs [])
            \\ metis_tac [])
      \\ gvs [nsLookup_nsBind_ne])
  \\ gvs [LENGTH])

/- HOL4: ¬MEM x (MAP FST ys) ⇒ nsLookup (nsAppend (alist_to_ns ys) ns) (Short x) = nsLookup ns (Short x) -/
theorem not_mem_nslookup_nsappend_alist {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (x : α) (ys : List (α × β)) (ns : «namespace».namespace γ α β) :
    ¬MEM x (MAP Prod.fst ys) →
      «namespace».nsLookup («namespace».nsAppend («namespace».alist_to_ns ys) ns) («namespace».Short x) =
        «namespace».nsLookup ns («namespace».Short x) := by
  hol4 ⟨⟩ (strip_tac
  \\ Cases_on (nsLookup ns (Short x))
  \\ simp_ []
  >- (simp_ [nsLookup_nsAppend_none, nsLookup_alist_to_ns_none, ALOOKUP_NONE])
  \\ simp_ [nsLookup_nsAppend_some]
  \\ disj2_tac
  \\ simp_ [nsLookup_alist_to_ns_none, ALOOKUP_NONE, id_to_mods_def])

/- HOL4: FST ∘ (λ(n,i). (n,Loc T i)) = FST -/
theorem FST_o_n_Loc {α : Type} [Nonempty α] :
    ((Prod.fst : α × v → α) ∘ fun (n, i) => (n, Loc True i) : α × Nat → α) = Prod.fst := by
  hol4 ⟨⟩ (gvs [FUN_EQ_THM]
  \\ Cases
  \\ gvs [])
attribute [hol_ss] FST_o_n_Loc

/- HOL4: helper -/
theorem MAP_FST_enumerate_loc (ns : List mlstring) (offset : Nat) :
    MAP Prod.fst (MAP (fun (n, i) => (n, Loc True i)) (enumerate_from offset ns)) = ns := by
  refine Eq.trans ?_ (FST_enumerate_from ns offset)
  induction (enumerate_from offset ns) with
  | nil => rfl
  | cons h t ih => simpa [MAP] using ih

/- HOL4: ¬MEM x ns ⇒ nsLookup (add_refs_to_env env_v ns offset) (Short x) = nsLookup env_v (Short x) -/
theorem not_mem_nslookup_add_refs_to_env (x : mlstring) (ns : List mlstring) (env_v : «namespace».namespace mlstring mlstring v) (offset : Nat) :
    ¬MEM x ns →
      «namespace».nsLookup (add_refs_to_env env_v ns offset) («namespace».Short x) =
        «namespace».nsLookup env_v («namespace».Short x) := by
  hol4 ⟨⟩ (strip_tac
  \\ simp_ [add_refs_to_env_def]
  \\ dep_rewrite [not_mem_nslookup_nsappend_alist]
  \\ simp_ [MAP_REVERSE, MAP_FST_enumerate_loc])

/- HOL4: store_lookup l st = SOME v ⇒ store_lookup l (st ++ st') = SOME v -/
theorem store_lookup_append {α : Type} [Nonempty α] (l : Nat) (st : List (store_v α)) (v : store_v α) (st' : List (store_v α)) :
    store_lookup l st = some v → store_lookup l (APPEND st st') = some v := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [store_lookup_def, rich_list.EL_APPEND1])

/- HOL4: array_rel m s_heap t_heap ⇒ array_rel m s_heap (t_heap ++ xs) -/
theorem array_rel_append (m : fmap Nat Nat) (s_heap : List heap_value) (t_heap : List (store_v v)) (xs : List (store_v v)) :
    array_rel m s_heap t_heap → array_rel m s_heap (APPEND t_heap xs) := by
  hol4 ⟨⟩ (gvs [array_rel_def]
  \\ rpt strip_tac
  \\ res_tac
  >- (decide_tac)
  >- (drule store_lookup_append
      \\ simp_ [])
  >- (drule store_lookup_append
      \\ simp_ []))

/- HOL4: ALL_DISTINCT (MAP FST l) ⇒ read_local (REVERSE l) var = read_local l var -/
theorem read_local_reverse_eq {β α : Type} [Nonempty β] [Nonempty α] (l : List (α × Option β)) (var : α) :
    ALL_DISTINCT (MAP Prod.fst l) → read_local (REVERSE l) var = read_local l var := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule alookup_distinct_reverse
  \\ disch_then (qspecl_then [var] assume_tac)
  \\ gvs [read_local_def])

/- HOL4: ∀ns vs var val. ALOOKUP (ZIP (ns,MAP SOME vs)) var = SOME (SOME val) ∧ ALL_DISTINCT ns ∧ LENGTH vs = LENGTH ns ⇒ ∃i. var = ns❲i❳ ∧ val = vs❲i❳ ∧ i < LENGTH ns -/
theorem ALOOKUP_ZIP_SOME_EL (ns : List mlstring) (vs : List value) (var : mlstring) (val : value) :
    ALOOKUP (ZIP (ns, MAP some vs)) var = some (some val) ∧ ALL_DISTINCT ns ∧ LENGTH vs = LENGTH ns →
      ∃ i, var = EL i ns ∧ val = EL i vs ∧ i < LENGTH ns := by
  hol4 ⟨ns vs var val⟩ (rpt strip_tac
  \\ drule ALOOKUP_find_index_SOME
  \\ rpt strip_tac
  \\ qexists_tac (i)
  \\ gvs [EL_ZIP, find_index_ALL_DISTINCT_EL_eq, EL_MAP, MAP_ZIP])

/- HOL4: helper (ALOOKUP_MAP) -/
theorem ALOOKUP_enumerate_loc (l : List (mlstring × Nat)) (k : mlstring) :
    ALOOKUP (MAP (fun (n, i) => (n, Loc True i)) l) k = OPTION_MAP (Loc True) (ALOOKUP l k) := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨a, b⟩ := h
    simp only [MAP, List.map_cons, ALOOKUP] at ih ⊢
    split <;> simp_all [OPTION_MAP]

/- HOL4: ALL_DISTINCT ns ∧ i < LENGTH ns ⇒ nsLookup (add_refs_to_env env_v ns offset) (Short ns❲i❳) = SOME (Loc T (i + offset)) -/
theorem nsLookup_add_refs_to_env (ns : List mlstring) (i : Nat) (env_v : «namespace».namespace mlstring mlstring v) (offset : Nat) :
    ALL_DISTINCT ns ∧ i < LENGTH ns →
      «namespace».nsLookup (add_refs_to_env env_v ns offset) («namespace».Short (EL i ns)) = some (Loc True (i + offset)) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [add_refs_to_env_def]
  \\ gvs [nsLookup_nsAppend_some]
  \\ disj1_tac
  \\ gvs [nsLookup_alist_to_ns_some]
  \\ dep_rewrite [alookup_distinct_reverse]
  \\ strip_tac
  >- (gvs [MAP_FST_enumerate_loc])
  \\ gvs [ALOOKUP_enumerate_loc, ALOOKUP_enumerate_from, OPTION_MAP])

/- HOL4: LIST_REL (val_rel m) in_vs cml_vs ∧ i < LENGTH cml_vs ⇒
  store_lookup (i + LENGTH s.refs) (s.refs ++ MAP Refv cml_vs) = SOME (Refv cml_vs❲i❳) ∧ val_rel m in_vs❲i❳ cml_vs❲i❳ -/
theorem LIST_REL_store_lookup {α : Type} [Nonempty α] (m : fmap Nat Nat) (in_vs : List value) (cml_vs : List v) (i : Nat) (s : semanticPrimitives.state α) :
    LIST_REL (val_rel m) in_vs cml_vs ∧ i < LENGTH cml_vs →
      store_lookup (i + LENGTH (semanticPrimitives.state.refs s))
            (APPEND (semanticPrimitives.state.refs s) (MAP Refv cml_vs)) =
          some (Refv (EL i cml_vs)) ∧
        val_rel m (EL i in_vs) (EL i cml_vs) := by
  hol4 ⟨⟩ (strip_tac
  \\ simp_ [store_lookup_def]
  \\ simp_ [EL_APPEND, EL_MAP]
  \\ fs [LIST_REL_EL_EQN])

/- HOL4: ALOOKUP (ZIP (ns,MAP SOME vs)) var = SOME ov ∧ LENGTH ns = LENGTH vs ⇒ ∃v. ov = SOME v -/
theorem ALOOKUP_ZIP_MAP_SOME_SOME {β α : Type} [Nonempty β] [Nonempty α] (ns : List β) (vs : List α) (var : β) (ov : Option α) :
    ALOOKUP (ZIP (ns, MAP some vs)) var = some ov ∧ LENGTH ns = LENGTH vs → ∃ v, ov = some v := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule ALOOKUP_MEM
  \\ rpt strip_tac
  \\ gvs [MEM_ZIP, EL_MAP])

/- HOL4: i < LENGTH ns ∧ ALL_DISTINCT ns ⇒ FLOOKUP (mk_locals_map ns offset) ns❲i❳ = SOME (i + offset) -/
theorem FLOOKUP_mk_locals_map (i : Nat) (ns : List mlstring) (offset : Nat) :
    i < LENGTH ns ∧ ALL_DISTINCT ns → FLOOKUP (mk_locals_map ns offset) (EL i ns) = some (i + offset) := by
  hol4 ⟨⟩ (strip_tac
  \\ imp_res_tac ALOOKUP_enumerate_from
  \\ simp_ [mk_locals_map_def, flookup_fupdate_list, AllCaseEqs]
  \\ dep_rewrite [alookup_distinct_reverse]
  \\ simp_ [])

/- HOL4: xs ≠ [] ⇒ SNOC (HD xs) (REVERSE (TL xs)) = REVERSE xs -/
theorem SNOC_HD_REVERSE_TL {α : Type} [Nonempty α] (xs : List α) :
    ¬xs = [] → SNOC (HD xs) (REVERSE (TL xs)) = REVERSE xs := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have ((HD xs)::(TL xs) = xs) by_
       (Cases_on xs
        \\ gvs [])
  \\ simp_ [GSYM REVERSE_SNOC_DEF])

/- HOL4: INJ (λx. m⟨x⟩) (FDOM m) 𝕌(:num) ∧ FLOOKUP m x = SOME v ∧ FLOOKUP m y = SOME w ⇒ (v = w ⇔ x = y) -/
theorem INJ_FLOOKUP_IMP (m : fmap Nat Nat) (x : Nat) (v : Nat) (y : Nat) (w : Nat) :
    INJ (fun x => FAPPLY m x) (FDOM m) UNIV ∧ FLOOKUP m x = some v ∧ FLOOKUP m y = some w → (v = w) = (x = y) := by
  hol4 ⟨⟩ (simp_ [INJ_DEF, FLOOKUP_DEF]
  \\ metis_tac [])

/- HOL4: state_rel m l s t env_cml ⇒ INJ (λx. m⟨x⟩) (FDOM m) 𝕌(:num) -/
theorem state_rel_array_loc_INJ {ffi : Type} [Nonempty ffi] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state ffi) (env_cml : semanticPrimitives.sem_env v) :
    state_rel m l s t env_cml → INJ (fun x => FAPPLY m x) (FDOM m) UNIV := by
  hol4 ⟨⟩ (gvs [state_rel_def, array_rel_def])

/- HOL4: ∀names vals ns.
    ALL_DISTINCT names ∧ LENGTH names = LENGTH vals ⇒ LIST_REL (λn v. nsLookup (nsAppend (alist_to_ns (ZIP (names,vals))) ns) (Short n) = SOME v) names vals -/
theorem LIST_REL_nsLookup_nsAppend (names : List mlstring) (vals : List v) (ns : «namespace».namespace mlstring mlstring v) :
    ALL_DISTINCT names ∧ LENGTH names = LENGTH vals →
      LIST_REL
        (fun n v =>
          «namespace».nsLookup («namespace».nsAppend («namespace».alist_to_ns (ZIP (names, vals))) ns)
              («namespace».Short n) =
            some v)
        names vals := by
  hol4 ⟨names vals ns⟩ (Induct_on names
  \\ simp_ []
  \\ Cases_on vals
  \\ simp_ []
  \\ rpt strip_tac
  \\ simp_ []
  \\ fs [LIST_REL_EL_EQN]
  \\ rpt strip_tac
  \\ hol_have (h ≠ EL n names) by_ (hol_have (MEM (EL n names) names) by_
                                      (irule EL_MEM
                                       \\ gvs [])
                                    \\ metis_tac [])
  \\ gvs [nsLookup_nsBind_ne])

/- HOL4: helper (list$EVERY2_REVERSE) -/
theorem EVERY2_REVERSE {α β : Type} (R : α → β → Prop) (es : List α) (vs : List β) :
    LIST_REL R es vs → LIST_REL R (REVERSE es) (REVERSE vs) := by
  have snoc : ∀ (l : List α) (ws : List β) a b, LIST_REL R l ws → R a b → LIST_REL R (l ++ [a]) (ws ++ [b]) := by
    intro l
    induction l with
    | nil => intro ws a b h hr; cases ws <;> simp_all [LIST_REL]
    | cons x l ih =>
      intro ws a b h hr
      cases ws with
      | nil => simp [LIST_REL] at h
      | cons y ws => exact ⟨h.1, ih ws a b h.2 hr⟩
  induction es generalizing vs with
  | nil => intro h; cases vs <;> simp_all [LIST_REL, REVERSE]
  | cons e es ih =>
    intro h
    cases vs with
    | nil => simp [LIST_REL] at h
    | cons x vs =>
      simpa [REVERSE] using snoc _ _ _ _ (ih vs h.2) h.1

/- HOL4: ∀names vals ns.
    ALL_DISTINCT names ∧ LENGTH names = LENGTH vals ⇒
    LIST_REL (λn v. nsLookup (nsAppend (alist_to_ns (ZIP (REVERSE names,vals))) ns) (Short n) = SOME v) names (REVERSE vals) -/
theorem LIST_REL_nsLookup_nsAppend_REVERSE (names : List mlstring) (vals : List v) (ns : «namespace».namespace mlstring mlstring v) :
    ALL_DISTINCT names ∧ LENGTH names = LENGTH vals →
      LIST_REL
        (fun n v =>
          «namespace».nsLookup («namespace».nsAppend («namespace».alist_to_ns (ZIP (REVERSE names, vals))) ns)
              («namespace».Short n) =
            some v)
        names (REVERSE vals) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec LIST_REL_nsLookup_nsAppend [(REVERSE names), vals, ns] mp_tac
  \\ impl_tac
  >- (gvs [ALL_DISTINCT_REVERSE])
  \\ strip_tac
  \\ drule EVERY2_REVERSE
  \\ gvs [])

/- HOL4: ∀names vals ns.
    ALL_DISTINCT names ∧ LENGTH names = LENGTH vals ⇒
    LIST_REL (λn v. nsLookup (nsAppend (alist_to_ns (ZIP (names,REVERSE vals))) ns) (Short n) = SOME v) names (REVERSE vals) -/
theorem LIST_REL_nsLookup_nsAppend_REVERSE1 (names : List mlstring) (vals : List v) (ns : «namespace».namespace mlstring mlstring v) :
    ALL_DISTINCT names ∧ LENGTH names = LENGTH vals →
      LIST_REL
        (fun n v =>
          «namespace».nsLookup («namespace».nsAppend («namespace».alist_to_ns (ZIP (names, REVERSE vals))) ns)
              («namespace».Short n) =
            some v)
        names (REVERSE vals) := by
  hol4 ⟨names vals ns⟩ (rpt strip_tac
  \\ with_thm LIST_REL_nsLookup_nsAppend (qspecl_then [names, REVERSE vals, ns] mp_tac)
  \\ strip_tac
  \\ gvs []
  \\ drule_all EVERY2_REVERSE)

/- HOL4: ∀s env ins in_vs var dfy_v m cml_vs.
    ALOOKUP (ZIP (MAP FST ins,MAP SOME in_vs)) var = SOME (SOME dfy_v) ∧ LIST_REL (val_rel m) in_vs cml_vs ∧ ALL_DISTINCT (MAP FST ins) ∧
    LENGTH in_vs = LENGTH ins ⇒
    ∃loc cml_v.
      nsLookup (add_refs_to_env env.v (MAP FST ins) (LENGTH s.refs)) (Short var) = SOME (Loc T loc) ∧
      FLOOKUP (mk_locals_map (MAP FST ins) (LENGTH s.refs)) var = SOME loc ∧ store_lookup loc (s.refs ++ MAP Refv cml_vs) = SOME (Refv cml_v) ∧
      val_rel m dfy_v cml_v -/
theorem alookup_nslookup_store_lookup {α ffi : Type} [Nonempty α] [Nonempty ffi] (s : semanticPrimitives.state ffi) (env : semanticPrimitives.sem_env v) (ins : List (mlstring × α)) (in_vs : List value) (var : mlstring) (dfy_v : value) (m : fmap Nat Nat) (cml_vs : List v) :
    ALOOKUP (ZIP (MAP Prod.fst ins, MAP some in_vs)) var = some (some dfy_v) ∧
        LIST_REL (val_rel m) in_vs cml_vs ∧ ALL_DISTINCT (MAP Prod.fst ins) ∧ LENGTH in_vs = LENGTH ins →
      ∃ loc cml_v,
        «namespace».nsLookup
              (add_refs_to_env (semanticPrimitives.sem_env.v env) (MAP Prod.fst ins)
                (LENGTH (semanticPrimitives.state.refs s)))
              («namespace».Short var) =
            some (Loc True loc) ∧
          FLOOKUP (mk_locals_map (MAP Prod.fst ins) (LENGTH (semanticPrimitives.state.refs s))) var = some loc ∧
            store_lookup loc (APPEND (semanticPrimitives.state.refs s) (MAP Refv cml_vs)) = some (Refv cml_v) ∧
              val_rel m dfy_v cml_v := by
  hol4 ⟨s env ins in_vs var dfy_v m cml_vs⟩ (rpt strip_tac
  \\ (drule ALOOKUP_ZIP_SOME_EL
      \\ disch_then assume_tac)
  \\ gvs []
  \\ qexists_tac (i + LENGTH s.refs)
  \\ gvs [GSYM MAP_MAP_o]
  \\ conj_tac
  >- (irule nsLookup_add_refs_to_env
      \\ gvs [])
  \\ conj_tac
  >- (irule FLOOKUP_mk_locals_map
      \\ gvs [])
  \\ qexists_tac (EL i cml_vs)
  \\ irule LIST_REL_store_lookup
  \\ gvs []
  \\ imp_res_tac LIST_REL_LENGTH
  \\ gvs [])

/- HOL4: ¬MEM x xs ⇒ ¬MEM x (TL xs) -/
theorem NOT_MEM_TL {α : Type} [Nonempty α] (x : α) (xs : List α) :
    ¬MEM x xs → ¬MEM x (TL xs) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule MEM_TL
  \\ simp_ [])

/- HOL4: cml_fun params body = (param,cml_body) ∧ params ≠ [] ⇒ MEM param params -/
theorem cml_fun_MEM_var (params : List mlstring) (body : ast.exp) (param : mlstring) (cml_body : ast.exp) :
    cml_fun params body = (param, cml_body) ∧ ¬params = [] → MEM param params := by
  hol4 ⟨⟩ (Cases_on params
  \\ simp_ [cml_fun_def])

/- HOL4: helper -/
theorem dfy_ne_int_to_string (n : mlstring) : strcat (implode (lit "dfy_")) n ≠ implode (lit "int_to_string") := by
  cases n; simp [mlstring.strcat, mlstring.concat, mlstring.implode, FLAT, Hol4.litAppEq]

/- HOL4: ∀members cml_funs' cml_funs env_v clos_env.
    result_mmap from_member_decl members = INR cml_funs ∧ nsLookup env_v (Short «int_to_string») = SOME (cml_int_to_string_clos clos_env) ∧
    int_to_string_env clos_env ⇒
    nsLookup (FOLDR (λ(f,x,e) env₁. nsBind f (Recclosure env cml_funs' f) env₁) env_v cml_funs) (Short cml_int_to_string_name) =
    SOME (cml_int_to_string_clos clos_env) ∧ int_to_string_env clos_env -/
theorem nslookup_build_rec_env_int_to_string_aux (env : semanticPrimitives.sem_env v) (members : List member_decl) (cml_funs' : List (mlstring × mlstring × ast.exp)) (cml_funs : List (mlstring × mlstring × ast.exp)) (env_v : «namespace».namespace mlstring mlstring v) (clos_env : semanticPrimitives.sem_env v) :
    result_mmap from_member_decl members = Sum.inr cml_funs ∧
        «namespace».nsLookup env_v («namespace».Short (implode (lit "int_to_string"))) =
            some (cml_int_to_string_clos clos_env) ∧
          int_to_string_env clos_env →
      «namespace».nsLookup
            (FOLDR (fun (f, (_, _)) => fun env₁ => «namespace».nsBind f (Recclosure env cml_funs' f) env₁) env_v cml_funs)
            («namespace».Short cml_int_to_string_name) =
          some (cml_int_to_string_clos clos_env) ∧
        int_to_string_env clos_env := by
  hol4 ⟨members cml_funs' cml_funs env_v clos_env⟩ (Induct_on members
  \\ gvs [get_member_aux_def]
  \\ (qx_gen_tac member'
      \\ qx_gen_tac name)
  \\ rpt strip_tac
  \\ gvs [result_mmap_def, oneline bind_def, AllCaseEqs]
  \\ gvs [from_member_decl_def, oneline bind_def, set_up_cml_fun_def, AllCaseEqs]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ simp_ [nsLookup_nsBind_ne, dfy_ne_int_to_string]
  \\ first_x_assum (qspecl_then [name, env_v, clos_env] mp_tac)
  \\ gvs []
  \\ strip_tac
  \\ first_x_assum irule)

/- HOL4: result_mmap from_member_decl (dest_program prog) = INR cml_funs ∧ nsLookup env.v (Short «int_to_string») = SOME (cml_int_to_string_clos clos_env) ∧
  int_to_string_env clos_env ⇒
  nsLookup (build_rec_env cml_funs env env.v) (Short cml_int_to_string_name) = SOME (cml_int_to_string_clos clos_env) ∧ int_to_string_env clos_env -/
theorem nslookup_build_rec_env_int_to_string (prog : program) (cml_funs : List (mlstring × mlstring × ast.exp)) (env : semanticPrimitives.sem_env v) (clos_env : semanticPrimitives.sem_env v) :
    result_mmap from_member_decl (dest_program prog) = Sum.inr cml_funs ∧
        «namespace».nsLookup (semanticPrimitives.sem_env.v env) («namespace».Short (implode (lit "int_to_string"))) =
            some (cml_int_to_string_clos clos_env) ∧
          int_to_string_env clos_env →
      «namespace».nsLookup (build_rec_env cml_funs env (semanticPrimitives.sem_env.v env))
            («namespace».Short cml_int_to_string_name) =
          some (cml_int_to_string_clos clos_env) ∧
        int_to_string_env clos_env := by
  hol4 ⟨⟩ (strip_tac
  \\ namedCases_on (prog) ["members"]
  \\ gvs [build_rec_env_def]
  \\ gvs [dest_program_def]
  \\ drule_all nslookup_build_rec_env_int_to_string_aux
  \\ strip_tac
  \\ first_x_assum irule)

/- HOL4: helper -/
theorem clock_add_zero {ffi : Type} [Nonempty ffi] (t : semanticPrimitives.state ffi) : { t with clock := t.clock + 0 } = t := by
  rfl

/- HOL4: helper -/
/-- `exp_res_rel`, kept folded so that the simplifier leaves it alone -/
def exp_post {α : Type} [Nonempty α] (m : fmap Nat Nat) (r : exp_result value) (r_cml : result (List v) α) : Prop :=
  exp_res_rel m r r_cml

theorem exp_post_rval {α : Type} [Nonempty α] (m : fmap Nat Nat) (dfy_v : value) (r_cml : result (List v) α) :
    exp_post m (exp_result.Rval dfy_v) r_cml = ∃ cml_v, r_cml = semanticPrimitives.Rval [cml_v] ∧ val_rel m dfy_v cml_v :=
  exp_res_rel_rval m dfy_v r_cml

theorem exp_post_rerr {α : Type} [Nonempty α] (m : fmap Nat Nat) (err : dafny_semanticPrimitives.error_result) (r_cml : result (List v) α) :
    exp_post m (exp_result.Rerr err) r_cml =
      (err = dafny_semanticPrimitives.error_result.Rtimeout ∧ r_cml = semanticPrimitives.Rerr (Rabort Rtimeout_error)) :=
  exp_res_rel_rerr m err r_cml

/- HOL4: helper -/
/-- `exp_ress_rel`, kept folded -/
def exps_post {α : Type} [Nonempty α] (m : fmap Nat Nat) (r : exp_result (List value)) (r_cml : result (List v) α) : Prop :=
  exp_ress_rel m r r_cml

theorem exps_post_rval {α : Type} [Nonempty α] (m : fmap Nat Nat) (dfy_vs : List value) (r_cml : result (List v) α) :
    exps_post m (exp_result.Rval dfy_vs) r_cml = ∃ cml_vs, r_cml = semanticPrimitives.Rval cml_vs ∧ LIST_REL (val_rel m) dfy_vs cml_vs :=
  exp_ress_rel_rval m dfy_vs r_cml

theorem exps_post_rerr {α : Type} [Nonempty α] (m : fmap Nat Nat) (err : dafny_semanticPrimitives.error_result) (r_cml : result (List v) α) :
    exps_post m (exp_result.Rerr err) r_cml =
      (err = dafny_semanticPrimitives.error_result.Rtimeout ∧ r_cml = semanticPrimitives.Rerr (Rabort Rtimeout_error)) :=
  exp_ress_rel_rerr m err r_cml

/- HOL4: helper -/
theorem env_rel_nsBind_not_dfy (env_dfy : dafny_semanticPrimitives.sem_env) (env_cml : semanticPrimitives.sem_env v) (k : mlstring) (w : v) :
    env_rel env_dfy env_cml ∧ ¬isPrefix (implode (lit "dfy_")) k ∧ k ≠ implode (lit "int_to_string") →
      env_rel env_dfy { env_cml with v := «namespace».nsBind k w env_cml.v } := by
  hol4 ⟨⟩ (strip_tac
  \\ irule env_rel_env_change
  \\ qexists_tac env_cml
  \\ conj_tac
  >- (rpt strip_tac
      \\ hol_have (n ≠ k) by_ (CCONTR_TAC
                               \\ gvs [])
      \\ gvs [nsLookup_nsBind_ne])
  \\ conj_tac
  >- (hol_have («namespace».nsLookup («namespace».nsBind k w env_cml.v) («namespace».Short (implode (lit "int_to_string"))) = «namespace».nsLookup env_cml.v («namespace».Short (implode (lit "int_to_string")))) by_
        (irule nsLookup_nsBind_ne
         \\ simp_ [])
      \\ gvs [env_rel_def]
      \\ metis_tac [])
  \\ gvs [env_rel_def])

/- HOL4: helper -/
theorem env_rel_bind_arr (env_dfy : dafny_semanticPrimitives.sem_env) (env_cml : semanticPrimitives.sem_env v) (w : v) :
    env_rel env_dfy env_cml → env_rel env_dfy { env_cml with v := «namespace».nsBind (implode (lit " arr")) w env_cml.v } := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (¬isPrefix (implode (lit "dfy_")) (implode (lit " arr")) ∧ implode (lit " arr") ≠ implode (lit "int_to_string")) by_
       (simp_ [isprefix_thm, explode_implode, isPREFIX]
        \\ EVAL_TAC)
  \\ metis_tac [env_rel_nsBind_not_dfy])

/- HOL4: helper -/
theorem env_rel_bind_l (env_dfy : dafny_semanticPrimitives.sem_env) (env_cml : semanticPrimitives.sem_env v) (w : v) :
    env_rel env_dfy env_cml → env_rel env_dfy { env_cml with v := «namespace».nsBind (implode (lit " l")) w env_cml.v } := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (¬isPrefix (implode (lit "dfy_")) (implode (lit " l")) ∧ implode (lit " l") ≠ implode (lit "int_to_string")) by_
       (simp_ [isprefix_thm, explode_implode, isPREFIX]
        \\ EVAL_TAC)
  \\ metis_tac [env_rel_nsBind_not_dfy])

/- HOL4: helper -/
theorem env_rel_bind_r (env_dfy : dafny_semanticPrimitives.sem_env) (env_cml : semanticPrimitives.sem_env v) (w : v) :
    env_rel env_dfy env_cml → env_rel env_dfy { env_cml with v := «namespace».nsBind (implode (lit " r")) w env_cml.v } := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (¬isPrefix (implode (lit "dfy_")) (implode (lit " r")) ∧ implode (lit " r") ≠ implode (lit "int_to_string")) by_
       (simp_ [isprefix_thm, explode_implode, isPREFIX]
        \\ EVAL_TAC)
  \\ metis_tac [env_rel_nsBind_not_dfy])

/- HOL4: helper -/
theorem val_rel_StrV (m : fmap Nat Nat) (x : mlstring) (w : semanticPrimitives.v) : val_rel m (value.StrV x) w = (w = Litv (StrLit x)) :=
  (val_rel_simp m True w 0 x 0 0 type.IntT).2.2.1

/- HOL4: helper -/
theorem int_not_neg (i : Int) (h : 0 ≤ i) : (i < 0) = False :=
  eq_false (Int.not_lt.mpr h)

/- HOL4: helper -/
theorem val_rel_BoolV (m : fmap Nat Nat) (b : Prop) (w : semanticPrimitives.v) : val_rel m (value.BoolV b) w = (w = Boolv b) :=
  (val_rel_simp m b w 0 (implode (lit "")) 0 0 type.IntT).1

/- HOL4: helper -/
theorem val_rel_IntV (m : fmap Nat Nat) (i : Int) (w : semanticPrimitives.v) : val_rel m (value.IntV i) w = (w = Litv (IntLit i)) :=
  (val_rel_simp m True w i (implode (lit "")) 0 0 type.IntT).2.1

/- HOL4: helper -/
theorem val_rel_ArrV (m : fmap Nat Nat) (len loc : Nat) (ty : type) (w : semanticPrimitives.v) :
    val_rel m (value.ArrV len loc ty) w =
      ∃ loc', w = Conv none [Litv (IntLit (int_of_num len)), Loc True loc'] ∧ FLOOKUP m loc = some loc' :=
  (val_rel_simp m True w 0 (implode (lit "")) len loc ty).2.2.2

/- HOL4: helper -/
theorem cml_tup_vname_11 (a b : Nat) : (cml_tup_vname a = cml_tup_vname b) = (a = b) := by
  refine propext ⟨fun h => ?_, fun h => by rw [h]⟩
  have h' := congrArg (fun x => implode (List.drop (mlstring.explode (implode (lit " "))).length (mlstring.explode x))) h
  simpa only [cml_tup_vname, mlstring.explode_strcat, List.drop_left, mlstring.implode_explode, mlint.num_to_str_11] using h'

/- HOL4: helper -/
theorem not_is_fresh_l : ¬is_fresh (implode (lit " l")) := by
  hol4 ⟨⟩ (hol_have (lit "v" = [CHR 118] ∧ lit " l" = [CHR 32, CHR 108]) by_ EVAL_TAC
  \\ gvs [is_fresh_def, isprefix_thm, explode_implode, isPREFIX]
  \\ EVAL_TAC)

/- HOL4: helper -/
theorem not_is_fresh_r : ¬is_fresh (implode (lit " r")) := by
  hol4 ⟨⟩ (hol_have (lit "v" = [CHR 118] ∧ lit " r" = [CHR 32, CHR 114]) by_ EVAL_TAC
  \\ gvs [is_fresh_def, isprefix_thm, explode_implode, isPREFIX]
  \\ EVAL_TAC)

/- HOL4: helper -/
/-- what `correct_from_exp` claims about one expression -/
def correct_exp {ffi : Type} [Nonempty ffi] (s : dafny_semanticPrimitives.state) (env_dfy : dafny_semanticPrimitives.sem_env) (e_dfy : dafny_ast.exp) : Prop :=
  ∀ (s' : dafny_semanticPrimitives.state) (r_dfy : exp_result value) (t : semanticPrimitives.state ffi)
        (env_cml : semanticPrimitives.sem_env v) (e_cml : ast.exp) (m : fmap Nat Nat) (l : fmap mlstring Nat),
        evaluate_exp s env_dfy e_dfy = (s', r_dfy) ∧
            from_exp e_dfy = Sum.inr e_cml ∧
              state_rel m l s t env_cml ∧
                env_rel env_dfy env_cml ∧
                  is_fresh_exp e_dfy ∧ ¬r_dfy = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail →
          ∃ ck t' r_cml,
            evaluate { t with clock := semanticPrimitives.state.clock t + ck } env_cml [e_cml] = (t', r_cml) ∧
              store_preserve_all (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
                state_rel m l s' t' env_cml ∧ cml_state_preserved t t' ∧ exp_post m r_dfy r_cml

/-- what `correct_from_exp` claims about a list of expressions -/
def correct_exps {ffi : Type} [Nonempty ffi] (s : dafny_semanticPrimitives.state) (env_dfy : dafny_semanticPrimitives.sem_env) (es_dfy : List dafny_ast.exp) : Prop :=
  ∀ (s' : dafny_semanticPrimitives.state) (rs_dfy : exp_result (List value)) (t : semanticPrimitives.state ffi)
        (env_cml : semanticPrimitives.sem_env v) (es_cml : List ast.exp) (m : fmap Nat Nat) (l : fmap mlstring Nat),
        evaluate_exps s env_dfy es_dfy = (s', rs_dfy) ∧
            map_from_exp es_dfy = Sum.inr es_cml ∧
              state_rel m l s t env_cml ∧
                env_rel env_dfy env_cml ∧
                  EVERY (fun e => is_fresh_exp e) es_dfy ∧
                    ¬rs_dfy = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail →
          ∃ ck t' rs_cml,
            evaluate { t with clock := semanticPrimitives.state.clock t + ck } env_cml es_cml = (t', rs_cml) ∧
              store_preserve_all (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
                state_rel m l s' t' env_cml ∧ cml_state_preserved t t' ∧ exps_post m rs_dfy rs_cml

theorem correct_exp_Lit {ffi : Type} [Nonempty ffi] :
    ∀ (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (lit : dafny_ast.lit),
      correct_exp (ffi := ffi) st env (dafny_ast.exp.Lit lit) := by
  hol4 ⟨⟩ (unfold correct_exp
  \\ rpt strip_tac
  \\ qexistsl_tac [0, t]
  \\ simp_ [clock_add_zero]
  \\ Cases_on lit
  \\ gvs [evaluate_exp_def, from_lit_def, from_exp_def, evaluate_def, cml_state_preserved_def, exp_post_rval]
  \\ try (Cases_on f)
  \\ gvs [evaluate_def, semanticPrimitives.do_con_check_def, env_rel_def, has_cons_def, semanticPrimitives.build_conv_def, semanticPrimitives.Boolv_def, semanticPrimitives.bool_type_num_def]
  \\ rpt conj_tac
  \\ mp_tac_spec val_rel.rule1 [m, True] mp_tac
  \\ mp_tac_spec val_rel.rule1 [m, False] mp_tac
  \\ simp_ [semanticPrimitives.Boolv_def, semanticPrimitives.bool_type_num_def])

/- HOL4: helper -/
theorem correct_exp_Var {ffi : Type} [Nonempty ffi] :
    ∀ (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (name : mlstring),
      correct_exp (ffi := ffi) st env (dafny_ast.exp.Var name) := by
  hol4 ⟨⟩ (unfold correct_exp
  \\ rpt strip_tac
  \\ qexists_tac (0)
  \\ simp_ [clock_add_zero]
  \\ gvs [evaluate_exp_def, AllCaseEqs]
  \\ drule_all read_local_some_imp
  \\ rpt strip_tac
  \\ gvs [from_exp_def, cml_read_var_def]
  \\ gvs [evaluate_def, dafny_do_app, state_rel_def, cml_state_preserved_def, exp_post_rval])

/- HOL4: helper -/
theorem correct_exp_If {ffi : Type} [Nonempty ffi] :
    ∀ (st₀ : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (tst thn els : dafny_ast.exp),
      (∀ (st₁ : dafny_semanticPrimitives.state) (v2 : exp_result value) (v : value) (branch : dafny_ast.exp),
            evaluate_exp st₀ env tst = (st₁, v2) ∧ v2 = exp_result.Rval v ∧ dafny_semanticPrimitives.do_cond v thn els = some branch →
              correct_exp (ffi := ffi) st₁ env branch) ∧ correct_exp (ffi := ffi) st₀ env tst →
      correct_exp (ffi := ffi) st₀ env (dafny_ast.exp.Exp_If tst thn els) := by
  hol4 ⟨⟩ (unfold correct_exp
  \\ rpt strip_tac
  \\ gvs [evaluate_exp_def, from_exp_def, result_monad.bind_def, AllCaseEqs]
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs [exp_post_rval, exp_post_rerr]
  >- (Cases_on v
      \\ gvs [dafny_semanticPrimitives.do_cond, val_rel_simp]
      \\ Cases_on f
      \\ gvs []
      \\ first_x_assum drule_all
      \\ rpt strip_tac
      \\ qexists_tac (ck + ck')
      \\ rev_drule evaluate_add_to_clock
      \\ gvs []
      \\ disch_then (qspecl_then [ck'] assume_tac)
      \\ simp_ [GSYM Nat.add_assoc]
      \\ gvs [evaluate_def, semanticPrimitives.do_if_def, cml_state_preserved_def, val_rel_cases, semanticPrimitives.Boolv_def]
      \\ irule store_preserve_all_trans
      \\ metis_tac [])
  \\ qexists_tac ck
  \\ gvs [evaluate_def, exp_post_rerr])

/- HOL4: helper -/
theorem correct_exp_UnOp {ffi : Type} [Nonempty ffi] :
    ∀ (st₀ : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (uop : dafny_ast.un_op) (e : dafny_ast.exp),
      correct_exp (ffi := ffi) st₀ env e →
      correct_exp (ffi := ffi) st₀ env (dafny_ast.exp.UnOp uop e) := by
  hol4 ⟨⟩ (unfold correct_exp
  \\ rpt strip_tac
  \\ gvs [evaluate_exp_def, from_exp_def, result_monad.bind_def, AllCaseEqs]
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ qexists_tac ck
  \\ Cases_on uop
  \\ gvs [from_un_op_def, evaluate_def, exp_post_rval, exp_post_rerr]
  \\ Cases_on v
  \\ gvs [dafny_semanticPrimitives.do_uop, val_rel_cases, dafny_do_app, semanticPrimitives.check_type_def]
  \\ Cases_on f
  \\ gvs [semanticPrimitives.do_arith_def, semanticPrimitives.Boolv_def, semanticPrimitives.check_type_def]
  \\ gvs [state_rel_def, cml_state_preserved_def])

/- HOL4: helper -/
theorem evaluate_from_bin_op {ffi : Type} [Nonempty ffi] (bop : dafny_ast.bin_op) (v₀ v₁ v₂ : value) (m : fmap Nat Nat)
    (cml_v₀ cml_v₁ : semanticPrimitives.v) (st t' : semanticPrimitives.state ffi) (env' : semanticPrimitives.sem_env semanticPrimitives.v)
    (e' : ast.exp) :
    evaluate st env' [e'] = (t', semanticPrimitives.Rval [cml_v₁]) ∧ val_rel m v₀ cml_v₀ ∧ val_rel m v₁ cml_v₁ ∧
        dafny_semanticPrimitives.do_bop bop v₀ v₁ = some v₂ ∧
        dafny_semanticPrimitives.do_sc bop v₀ = dafny_semanticPrimitives.sc_res.Continue ∧
        «namespace».nsLookup env'.v («namespace».Short (implode (lit " l"))) = some cml_v₀ ∧ has_cons env'.c ∧
        INJ (fun x => FAPPLY m x) (FDOM m) UNIV →
      ∃ cml_v₂, evaluate st env' [dafny_to_cakeml.from_bin_op bop (Ident («namespace».Short (implode (lit " l")))) e'] =
          (t', semanticPrimitives.Rval [cml_v₂]) ∧ val_rel m v₂ cml_v₂ := by
  hol4 ⟨⟩ (strip_tac
  \\ Cases_on v₀
  \\ Cases_on v₁
  \\ Cases_on bop
  \\ gvs [dafny_semanticPrimitives.do_bop, dafny_semanticPrimitives.value_same_type, dafny_semanticPrimitives.do_sc, AllCaseEqs]
  \\ gvs [dafny_to_cakeml.from_bin_op, evaluate_def, val_rel_BoolV, val_rel_IntV, val_rel_StrV, val_rel_ArrV, dafny_do_app, semanticPrimitives.do_test_def, semanticPrimitives.do_arith_def, semanticPrimitives.check_type_def, semanticPrimitives.do_log_def, semanticPrimitives.do_if_def, semanticPrimitives.Boolv_def, nsLookup_nsBind_eq, nsLookup_nsBind_ne]
  \\ gvs [evaluate_def, semanticPrimitives.do_eq_def, semanticPrimitives.lit_same_type_def, semanticPrimitives.ctor_same_type_def, semanticPrimitives.same_type_def, semanticPrimitives.do_if_def, semanticPrimitives.do_con_check_def, semanticPrimitives.build_conv_def, semanticPrimitives.Boolv_def, semanticPrimitives.bool_type_num_def, has_cons_def, dafny_do_app, nsLookup_nsBind_eq, nsLookup_nsBind_ne, val_rel_BoolV, val_rel_IntV, val_rel_StrV, integer.ediv, integer.emod]
  >- rfl
  >- rfl
  >- rfl
  >- rfl
  >- (Cases_on (I = I')
      \\ gvs [evaluate_def, semanticPrimitives.do_eq_def, semanticPrimitives.lit_same_type_def, semanticPrimitives.ctor_same_type_def, semanticPrimitives.same_type_def, semanticPrimitives.do_if_def, semanticPrimitives.do_con_check_def, semanticPrimitives.build_conv_def, semanticPrimitives.Boolv_def, semanticPrimitives.bool_type_num_def, has_cons_def, dafny_do_app, nsLookup_nsBind_eq, nsLookup_nsBind_ne, val_rel_BoolV, val_rel_IntV, val_rel_StrV, integer.ediv, integer.emod, semanticPrimitives.do_arith_def, semanticPrimitives.check_type_def, HOL.ABS, int_not_neg, Int.natCast_inj]
      \\ rfl)
  >- rfl
  >- rfl
  >- rfl
  >- (Cases_on (0 < I')
      \\ gvs [evaluate_def, semanticPrimitives.do_eq_def, semanticPrimitives.lit_same_type_def, semanticPrimitives.ctor_same_type_def, semanticPrimitives.same_type_def, semanticPrimitives.do_if_def, semanticPrimitives.do_con_check_def, semanticPrimitives.build_conv_def, semanticPrimitives.Boolv_def, semanticPrimitives.bool_type_num_def, has_cons_def, dafny_do_app, nsLookup_nsBind_eq, nsLookup_nsBind_ne, val_rel_BoolV, val_rel_IntV, val_rel_StrV, integer.ediv, integer.emod, semanticPrimitives.do_arith_def, semanticPrimitives.check_type_def, HOL.ABS, int_not_neg, Int.natCast_inj]
      \\ rfl)
  >- (Cases_on (I' < 0)
      \\ gvs [evaluate_def, semanticPrimitives.do_eq_def, semanticPrimitives.lit_same_type_def, semanticPrimitives.ctor_same_type_def, semanticPrimitives.same_type_def, semanticPrimitives.do_if_def, semanticPrimitives.do_con_check_def, semanticPrimitives.build_conv_def, semanticPrimitives.Boolv_def, semanticPrimitives.bool_type_num_def, has_cons_def, dafny_do_app, nsLookup_nsBind_eq, nsLookup_nsBind_ne, val_rel_BoolV, val_rel_IntV, val_rel_StrV, integer.ediv, integer.emod, semanticPrimitives.do_arith_def, semanticPrimitives.check_type_def, HOL.ABS, int_not_neg, Int.natCast_inj]
      \\ rfl)
  >- (Cases_on f
      \\ Cases_on f'
      \\ gvs [evaluate_def, semanticPrimitives.do_eq_def, semanticPrimitives.lit_same_type_def, semanticPrimitives.ctor_same_type_def, semanticPrimitives.same_type_def, semanticPrimitives.do_if_def, semanticPrimitives.do_con_check_def, semanticPrimitives.build_conv_def, semanticPrimitives.Boolv_def, semanticPrimitives.bool_type_num_def, has_cons_def, dafny_do_app, nsLookup_nsBind_eq, nsLookup_nsBind_ne, val_rel_BoolV, val_rel_IntV, val_rel_StrV, integer.ediv, integer.emod, semanticPrimitives.do_arith_def, semanticPrimitives.check_type_def, HOL.ABS, int_not_neg, Int.natCast_inj]
      \\ rfl)
  >- (Cases_on f
      \\ Cases_on f'
      \\ gvs [evaluate_def, semanticPrimitives.do_eq_def, semanticPrimitives.lit_same_type_def, semanticPrimitives.ctor_same_type_def, semanticPrimitives.same_type_def, semanticPrimitives.do_if_def, semanticPrimitives.do_con_check_def, semanticPrimitives.build_conv_def, semanticPrimitives.Boolv_def, semanticPrimitives.bool_type_num_def, has_cons_def, dafny_do_app, nsLookup_nsBind_eq, nsLookup_nsBind_ne, val_rel_BoolV, val_rel_IntV, val_rel_StrV, integer.ediv, integer.emod, semanticPrimitives.do_arith_def, semanticPrimitives.check_type_def, HOL.ABS, int_not_neg, Int.natCast_inj]
      \\ rfl)
  >- rfl
  >- (Cases_on (m' = m'')
      \\ gvs [evaluate_def, semanticPrimitives.do_eq_def, semanticPrimitives.lit_same_type_def, semanticPrimitives.ctor_same_type_def, semanticPrimitives.same_type_def, semanticPrimitives.do_if_def, semanticPrimitives.do_con_check_def, semanticPrimitives.build_conv_def, semanticPrimitives.Boolv_def, semanticPrimitives.bool_type_num_def, has_cons_def, dafny_do_app, nsLookup_nsBind_eq, nsLookup_nsBind_ne, val_rel_BoolV, val_rel_IntV, val_rel_StrV, integer.ediv, integer.emod, semanticPrimitives.do_arith_def, semanticPrimitives.check_type_def, HOL.ABS, int_not_neg, Int.natCast_inj]
      \\ rfl)
  >- (mp_tac_spec INJ_FLOOKUP_IMP [m, n', loc', n''', loc''] mp_tac
      \\ impl_tac
      >- simp_ []
      \\ strip_tac
      \\ Cases_on (n = n'')
      \\ Cases_on (n' = n''')
      \\ gvs [evaluate_def, semanticPrimitives.do_eq_def, semanticPrimitives.lit_same_type_def, semanticPrimitives.ctor_same_type_def, semanticPrimitives.same_type_def, semanticPrimitives.do_if_def, semanticPrimitives.do_con_check_def, semanticPrimitives.build_conv_def, semanticPrimitives.Boolv_def, semanticPrimitives.bool_type_num_def, has_cons_def, dafny_do_app, nsLookup_nsBind_eq, nsLookup_nsBind_ne, val_rel_BoolV, val_rel_IntV, val_rel_StrV, integer.ediv, integer.emod, semanticPrimitives.do_arith_def, semanticPrimitives.check_type_def, HOL.ABS, int_not_neg, Int.natCast_inj]
      \\ rfl)
  >- (mp_tac_spec INJ_FLOOKUP_IMP [m, n', loc', n''', loc''] mp_tac
      \\ impl_tac
      >- simp_ []
      \\ strip_tac
      \\ Cases_on (n = n'')
      \\ Cases_on (n' = n''')
      \\ gvs [evaluate_def, semanticPrimitives.do_eq_def, semanticPrimitives.lit_same_type_def, semanticPrimitives.ctor_same_type_def, semanticPrimitives.same_type_def, semanticPrimitives.do_if_def, semanticPrimitives.do_con_check_def, semanticPrimitives.build_conv_def, semanticPrimitives.Boolv_def, semanticPrimitives.bool_type_num_def, has_cons_def, dafny_do_app, nsLookup_nsBind_eq, nsLookup_nsBind_ne, val_rel_BoolV, val_rel_IntV, val_rel_StrV, integer.ediv, integer.emod, semanticPrimitives.do_arith_def, semanticPrimitives.check_type_def, HOL.ABS, int_not_neg, Int.natCast_inj]
      \\ rfl))

/- HOL4: helper -/
theorem correct_exp_BinOp {ffi : Type} [Nonempty ffi] :
    ∀ (st₀ : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (bop : dafny_ast.bin_op) (e₀ e₁ : dafny_ast.exp),
      (∀ (st₁ : dafny_semanticPrimitives.state) (v3 : exp_result value) (v₀ : value),
            evaluate_exp st₀ env e₀ = (st₁, v3) ∧ v3 = exp_result.Rval v₀ ∧ dafny_semanticPrimitives.do_sc bop v₀ = dafny_semanticPrimitives.sc_res.Continue →
              correct_exp (ffi := ffi) st₁ env e₁) ∧ correct_exp (ffi := ffi) st₀ env e₀ →
      correct_exp (ffi := ffi) st₀ env (dafny_ast.exp.BinOp bop e₀ e₁) := by
  hol4 ⟨⟩ (unfold correct_exp
  \\ rpt strip_tac
  \\ gvs [from_exp_def, result_monad.bind_def, AllCaseEqs]
  \\ gvs [evaluate_exp_def]
  \\ namedCases_on (evaluate_exp st₀ env e₀) ["s₁ r"]
  \\ gvs []
  \\ Cases_on (r = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail)
  \\ gvs []
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs [evaluate_def]
  \\ reverse (Cases_on r)
  >- (qexists_tac ck
      \\ gvs [exp_post_rerr])
  \\ gvs [exp_post_rval]
  \\ Cases_on (dafny_semanticPrimitives.do_sc bop v)
  \\ gvs []
  >- (qexists_tac ck
      \\ Cases_on bop
      \\ gvs [dafny_semanticPrimitives.do_sc, val_rel_cases, evaluate_def, from_bin_op, semanticPrimitives.do_log_def, semanticPrimitives.Boolv_def, semanticPrimitives.do_if_def, semanticPrimitives.do_con_check_def, env_rel_def, semanticPrimitives.build_conv_def, semanticPrimitives.bool_type_num_def, has_cons_def, nsLookup_nsBind_eq, AllCaseEqs]
      \\ simp_ [exp_post_rval, val_rel_BoolV, semanticPrimitives.Boolv_def, semanticPrimitives.bool_type_num_def])
  \\ namedCases_on (evaluate_exp s₁ env e₁) ["s₂ r₂"]
  \\ gvs []
  \\ Cases_on (r₂ = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail)
  \\ gvs []
  \\ mp_tac_spec state_rel_env_push_not_fresh [m, l, s₁, t', env_cml, (implode (lit " l")), cml_v] mp_tac
  \\ simp_ [not_is_fresh_l]
  \\ strip_tac
  \\ first_x_assum (qspecl_then [t', ({ env_cml with v := «namespace».nsBind (implode (lit " l")) cml_v env_cml.v }), m, l] mp_tac)
  \\ simp_ [env_rel_bind_l]
  \\ rpt strip_tac
  \\ qexists_tac (ck + ck')
  \\ rev_drule evaluate_add_to_clock
  \\ gvs []
  \\ disch_then (qspecl_then [ck'] assume_tac)
  \\ simp_ [GSYM Nat.add_assoc]
  \\ mp_tac_spec state_rel_env_pop_not_fresh [(implode (lit " l")), m, l, s₂, t'', cml_v, env_cml] mp_tac
  \\ simp_ [not_is_fresh_l]
  \\ strip_tac
  \\ hol_have (store_preserve_all t.refs t''.refs) by_
       (irule store_preserve_all_trans
        \\ metis_tac [])
  \\ reverse (Cases_on r₂)
  >- (Cases_on bop
      \\ gvs [dafny_semanticPrimitives.do_sc, val_rel_BoolV, exp_post_rerr, evaluate_def, from_bin_op, semanticPrimitives.do_log_def, semanticPrimitives.Boolv_def, semanticPrimitives.do_if_def, nsLookup_nsBind_eq, cml_state_preserved_def, AllCaseEqs])
  \\ gvs [exp_post_rval]
  \\ Cases_on (dafny_semanticPrimitives.do_bop bop v v')
  \\ gvs []
  \\ hol_have («namespace».nsLookup («namespace».nsBind (implode (lit " l")) cml_v env_cml.v) («namespace».Short (implode (lit " l"))) = some cml_v) by_ (simp_ [nsLookup_nsBind_eq])
  \\ hol_have (has_cons env_cml.c) by_ (gvs [env_rel_def])
  \\ drule_all state_rel_array_loc_INJ
  \\ strip_tac
  \\ mp_tac_spec evaluate_from_bin_op [bop, v, v', x'', m, cml_v, cml_v', ({ t' with clock := t'.clock + ck' }), t'', ({ env_cml with v := «namespace».nsBind (implode (lit " l")) cml_v env_cml.v }), x'] mp_tac
  \\ simp_ []
  \\ rpt strip_tac
  \\ qexists_tac t''
  \\ gvs [exp_post_rval, cml_state_preserved_def])

/- HOL4: helper -/
theorem correct_exp_ArrLen {ffi : Type} [Nonempty ffi] :
    ∀ (st₀ : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (e : dafny_ast.exp),
      correct_exp (ffi := ffi) st₀ env e →
      correct_exp (ffi := ffi) st₀ env (dafny_ast.exp.ArrLen e) := by
  hol4 ⟨⟩ (unfold correct_exp
  \\ rpt strip_tac
  \\ gvs [evaluate_exp_def, from_exp_def, result_monad.bind_def, AllCaseEqs]
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ qexists_tac ck
  \\ gvs [cml_get_arr_dim, cml_tup_select, cml_tup_case, GENLIST_def, Pstuple, evaluate_def, exp_post_rval, exp_post_rerr]
  \\ Cases_on v
  \\ gvs [dafny_semanticPrimitives.get_array_len, val_rel_cases]
  \\ gvs [semanticPrimitives.can_pmatch_all_def, semanticPrimitives.pmatch_def, ast.pat_bindings_def, ast.pats_bindings_def, cml_tup_vname_11]
  \\ gvs [nsLookup_nsBind_ne, nsLookup_nsBind_eq, cml_tup_vname_11])

/- HOL4: helper -/
theorem correct_exp_ArrSel {ffi : Type} [Nonempty ffi] :
    ∀ (st₀ : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (arr idx : dafny_ast.exp),
      (∀ (st₁ : dafny_semanticPrimitives.state) (v3 : exp_result value) (arr' : value),
            evaluate_exp st₀ env arr = (st₁, v3) ∧ v3 = exp_result.Rval arr' → correct_exp (ffi := ffi) st₁ env idx) ∧ correct_exp (ffi := ffi) st₀ env arr →
      correct_exp (ffi := ffi) st₀ env (dafny_ast.exp.ArrSel arr idx) := by
  hol4 ⟨⟩ (unfold correct_exp
  \\ rpt strip_tac
  \\ reverse (gvs [evaluate_exp_def, from_exp_def, result_monad.bind_def, AllCaseEqs])
  >- (first_x_assum drule_all
      \\ rpt strip_tac
      \\ qexists_tac ck
      \\ gvs [cml_get_arr_data, cml_tup_select, cml_tup_case, GENLIST_def, Pstuple, evaluate_def, exp_post_rerr])
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs [cml_get_arr_data, cml_tup_select, cml_tup_case, GENLIST_def, Pstuple, exp_post_rval, exp_post_rerr]
  \\ hol_have (¬is_fresh (implode (lit " arr"))) by_
       (hol_have (lit "v" = [CHR 118] ∧ lit " arr" = [CHR 32, CHR 97, CHR 114, CHR 114]) by_ EVAL_TAC
        \\ gvs [is_fresh_def, isprefix_thm, explode_implode, isPREFIX]
        \\ EVAL_TAC)
  \\ mp_tac_spec state_rel_env_push_not_fresh [m, l, st₁, t', env_cml, (implode (lit " arr")), cml_v] mp_tac
  \\ simp_ []
  \\ strip_tac
  \\ last_x_assum drule
  \\ simp_ [env_rel_bind_arr]
  \\ rpt strip_tac
  \\ qexists_tac (ck + ck')
  \\ rev_drule evaluate_add_to_clock
  \\ gvs []
  \\ disch_then (qspecl_then [ck'] assume_tac)
  \\ simp_ [GSYM Nat.add_assoc]
  \\ mp_tac_spec state_rel_env_pop_not_fresh [(implode (lit " arr")), m, l, st₁', t'', cml_v, env_cml] mp_tac
  \\ simp_ []
  \\ strip_tac
  \\ hol_have (store_preserve_all t.refs t''.refs) by_
       (irule store_preserve_all_trans
        \\ metis_tac [])
  \\ gvs [exp_post_rval, exp_post_rerr, evaluate_def, nsLookup_nsBind_eq, semanticPrimitives.can_pmatch_all_def, semanticPrimitives.pmatch_def, ast.pat_bindings_def, ast.pats_bindings_def, cml_tup_vname_11, cml_state_preserved_def]
  \\ Cases_on v'
  \\ Cases_on v
  \\ gvs [dafny_semanticPrimitives.index_array, dafny_semanticPrimitives.val_to_num, val_rel_ArrV, AllCaseEqs]
  \\ gvs [semanticPrimitives.pmatch_def, nsLookup_nsBind_ne, nsLookup_nsBind_eq, cml_tup_vname_11, dafny_do_app]
  \\ drule_all state_rel_llookup
  \\ rpt strip_tac
  \\ drule LIST_REL_LENGTH
  \\ strip_tac
  \\ hol_have (Num (ABS I) = Num I) by_
       (irule Num_ABS_eq
        \\ simp_ [int_of_num_Num])
  \\ gvs [oEL_EQ_EL, LIST_REL_EL_EQN, val_rel_IntV, dafny_do_app, cml_state_preserved_def, state_rel_def]
  \\ gvs [int_not_neg])

/- HOL4: helper -/
theorem do_opapp_recclosure (env : semanticPrimitives.sem_env semanticPrimitives.v) (funs : List (mlstring × mlstring × ast.exp))
    (n x : mlstring) (e : ast.exp) (w : semanticPrimitives.v) :
    ALL_DISTINCT (MAP (fun (f, (_, _)) => f) funs : List mlstring) ∧ find_recfun n funs = some (x, e) →
      semanticPrimitives.do_opapp [semanticPrimitives.v.Recclosure env funs n, w] =
        some ({ env with v := «namespace».nsBind x w (build_rec_env funs env env.v) }, e) := by
  intro h
  simp only [semanticPrimitives.do_opapp, h.2]
  exact if_pos h.1

/- HOL4: helper -/
theorem env_rel_build_rec_env (env_dfy : dafny_semanticPrimitives.sem_env) (env_cml env' clos_env : semanticPrimitives.sem_env v) (cml_funs : List (mlstring × mlstring × ast.exp)) :
    env_rel env_dfy env_cml ∧ result_mmap from_member_decl (dest_program env_dfy.prog) = Sum.inr cml_funs ∧
      ALL_DISTINCT (MAP (fun (f, (_, _)) => f) cml_funs) ∧ has_cons env'.c ∧
      «namespace».nsLookup env'.v («namespace».Short (implode (lit "int_to_string"))) = some (cml_int_to_string_clos clos_env) ∧
      int_to_string_env clos_env →
    env_rel env_dfy { env' with v := build_rec_env cml_funs env' env'.v } := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ qpat_x_assum (env_rel env_dfy env_cml) mp_tac
  \\ simp_ [env_rel_def]
  \\ rpt strip_tac
  >- (mp_tac_spec nslookup_build_rec_env_int_to_string [env_dfy.prog, cml_funs, env', clos_env] mp_tac
      \\ simp_ []
      \\ rpt strip_tac
      \\ qexists_tac clos_env
      \\ gvs [cml_int_to_string_name])
  \\ first_x_assum drule
  \\ rpt strip_tac
  \\ simp_ []
  \\ mp_tac_spec nslookup_build_rec_env_reclos [name, env_dfy.prog, member, cml_funs, env', clos_env, env'.v] mp_tac
  \\ simp_ []
  \\ rpt strip_tac
  \\ qexists_tac (semanticPrimitives.v.Recclosure env' cml_funs (strcat (implode (lit "dfy_")) name))
  \\ gvs [])

/- HOL4: helper -/
theorem fresh_not_dfy (n : mlstring) : is_fresh n → isPrefix (implode (lit "dfy_")) n → False := by
  have h1 : (lit "v" : HOL.string) = [CHR 118] := by decide
  have h2 : (lit "dfy_" : HOL.string) = [CHR 100, CHR 102, CHR 121, CHR 95] := by decide
  simp only [is_fresh, mlstring.isprefix_thm, mlstring.explode_implode, h1, h2]
  cases h : mlstring.explode n with
  | nil => simp [isPREFIX]
  | cons c cs =>
    simp only [isPREFIX]
    rintro ⟨e, -⟩ ⟨e', -⟩
    rw [← e] at e'
    exact absurd e' (by decide)

/- HOL4: helper -/
theorem env_rel_call (env_dfy : dafny_semanticPrimitives.sem_env) (env' clos_env : semanticPrimitives.sem_env v) (cml_funs : List (mlstring × mlstring × ast.exp)) (names params : List mlstring) (vs : List v) (p : mlstring) (w : v) (off : Nat) :
    env_rel env_dfy { env' with v := build_rec_env cml_funs env' env'.v } ∧
      result_mmap from_member_decl (dest_program env_dfy.prog) = Sum.inr cml_funs ∧
      «namespace».nsLookup env'.v («namespace».Short (implode (lit "int_to_string"))) = some (cml_int_to_string_clos clos_env) ∧
      int_to_string_env clos_env ∧ EVERY (fun n => is_fresh n) params ∧ MEM p params ∧
      (∀ n, MEM n (MAP Prod.fst (ZIP (names, vs))) → MEM n params) →
    env_rel env_dfy { env' with v := add_refs_to_env («namespace».nsAppend («namespace».alist_to_ns (ZIP (names, vs))) («namespace».nsBind p w (build_rec_env cml_funs env' env'.v))) params off } := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have (∀ k, ¬MEM k params → «namespace».nsLookup (add_refs_to_env («namespace».nsAppend («namespace».alist_to_ns (ZIP (names, vs))) («namespace».nsBind p w (build_rec_env cml_funs env' env'.v))) params off) («namespace».Short k) = «namespace».nsLookup (build_rec_env cml_funs env' env'.v) («namespace».Short k)) by_
       (rpt strip_tac
        \\ hol_have (p ≠ k ∧ ¬MEM k (MAP Prod.fst (ZIP (names, vs)))) by_ (metis_tac [])
        \\ mp_tac_spec not_mem_nslookup_add_refs_to_env [k, params, («namespace».nsAppend («namespace».alist_to_ns (ZIP (names, vs))) («namespace».nsBind p w (build_rec_env cml_funs env' env'.v))), off] mp_tac
        \\ impl_tac
        >- (simp_ [])
        \\ strip_tac
        \\ mp_tac_spec not_mem_nslookup_nsappend_alist [k, (ZIP (names, vs)), («namespace».nsBind p w (build_rec_env cml_funs env' env'.v))] mp_tac
        \\ impl_tac
        >- (simp_ [])
        \\ strip_tac
        \\ hol_have («namespace».nsLookup («namespace».nsBind p w (build_rec_env cml_funs env' env'.v)) («namespace».Short k) = «namespace».nsLookup (build_rec_env cml_funs env' env'.v) («namespace».Short k)) by_
             (irule nsLookup_nsBind_ne
              \\ simp_ [])
        \\ metis_tac [])
  \\ mp_tac_spec env_rel_env_change [({ env' with v := build_rec_env cml_funs env' env'.v }), ({ env' with v := add_refs_to_env («namespace».nsAppend («namespace».alist_to_ns (ZIP (names, vs))) («namespace».nsBind p w (build_rec_env cml_funs env' env'.v))) params off }), env_dfy] mp_tac
  \\ impl_tac
  >- (conj_tac
>- (rpt strip_tac
\\ hol_have (¬MEM n params) by_ (CCONTR_TAC
  \\ hol_have (is_fresh n) by_ (gvs [EVERY_MEM])
  \\ metis_tac [fresh_not_dfy])
\\ hol_have («namespace».nsLookup (semanticPrimitives.sem_env.v ({ env' with v := add_refs_to_env («namespace».nsAppend («namespace».alist_to_ns (ZIP (names, vs))) («namespace».nsBind p w (build_rec_env cml_funs env' env'.v))) params off })) («namespace».Short n) = «namespace».nsLookup (build_rec_env cml_funs env' env'.v) («namespace».Short n)) by_ (first_x_assum irule
  \\ simp_ [])
\\ simp_ [])
\\ conj_tac
>- (qexists_tac clos_env
\\ mp_tac_spec every_is_fresh_not_int_to_string [params] mp_tac
\\ impl_tac >- (simp_ [])
\\ strip_tac
\\ hol_have (¬MEM cml_int_to_string_name params) by_ (CCONTR_TAC
  \\ gvs [EVERY_MEM])
\\ mp_tac_spec nslookup_build_rec_env_int_to_string [(dafny_semanticPrimitives.sem_env.prog env_dfy), cml_funs, env', clos_env] mp_tac
\\ impl_tac >- (metis_tac [])
\\ strip_tac
\\ hol_have («namespace».nsLookup (semanticPrimitives.sem_env.v ({ env' with v := add_refs_to_env («namespace».nsAppend («namespace».alist_to_ns (ZIP (names, vs))) («namespace».nsBind p w (build_rec_env cml_funs env' env'.v))) params off })) («namespace».Short cml_int_to_string_name) = «namespace».nsLookup (build_rec_env cml_funs env' env'.v) («namespace».Short cml_int_to_string_name)) by_ (first_x_assum irule
  \\ simp_ [])
\\ gvs [cml_int_to_string_name])
\\ conj_tac
>- (gvs [env_rel_def])
\\ simp_ [])
  \\ simp_ [])

/- HOL4: helper -/
theorem state_rel_call {ffi : Type} [Nonempty ffi] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state ffi) (env_cml env : semanticPrimitives.sem_env v) (ins : List (mlstring × type)) (vals : List value) (vs : List v) :
    state_rel m l s t env_cml ∧ LIST_REL (val_rel m) vals vs ∧ ALL_DISTINCT (MAP Prod.fst ins) ∧ LENGTH vals = LENGTH ins ∧ LENGTH vs = LENGTH ins →
    state_rel m (mk_locals_map (MAP Prod.fst ins) (LENGTH t.refs))
      (dafny_evaluate.dec_clock { s with locals := REVERSE (ZIP (MAP Prod.fst ins, MAP some vals)), locals_old := REVERSE (ZIP (MAP Prod.fst ins, MAP some vals)), heap_old := s.heap, locals_prev := REVERSE (ZIP (MAP Prod.fst ins, MAP some vals)), heap_prev := s.heap })
      { t with clock := t.clock - 1, refs := t.refs ++ MAP semanticPrimitives.store_v.Refv vs }
      { env with v := add_refs_to_env env.v (MAP Prod.fst ins) (LENGTH t.refs) } := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have (s.clock = t.clock ∧ array_rel m s.heap t.refs) by_ (gvs [state_rel_def])
  \\ rewrite_tac [state_rel_def]
  \\ conj_tac
  >- (simp_ [dafny_evaluate.dec_clock])
  \\ conj_tac
  >- (simp_ [dafny_evaluate.dec_clock]
      \\ irule array_rel_append
      \\ gvs [array_rel_def, INJ_DEF])
  \\ rewrite_tac [locals_rel_def]
  \\ conj_tac
  >- (metis_tac [inj_mk_locals_map])
  \\ conj_tac
  >- (rpt strip_tac
      \\ mp_tac_spec FRANGE_mk_locals_map [i, (MAP Prod.fst ins), (LENGTH t.refs)] mp_tac
      \\ impl_tac
      >- (simp_ [])
      \\ strip_tac
      \\ hol_have (LENGTH vs = ins.length ∧ LENGTH (MAP Prod.fst ins) = ins.length) by_ (gvs [])
      \\ hol_have (LENGTH (t.refs ++ MAP semanticPrimitives.store_v.Refv vs) = LENGTH t.refs + ins.length) by_ (gvs [List.length_append, List.length_map])
      \\ omega)
  \\ simp_ [dafny_evaluate.dec_clock]
  \\ rpt strip_tac
  \\ hol_have (ALL_DISTINCT (MAP Prod.fst (ZIP (MAP Prod.fst ins, MAP some vals)))) by_ (gvs [MAP_ZIP])
  \\ mp_tac_spec alookup_distinct_reverse [(ZIP (MAP Prod.fst ins, MAP some vals)), var] mp_tac
  \\ impl_tac
  >- (simp_ [])
  \\ strip_tac
  \\ hol_have (ALOOKUP (ZIP (MAP Prod.fst ins, MAP some vals)) var = some dfy_ov) by_ (metis_tac [])
  \\ mp_tac_spec ALOOKUP_ZIP_MAP_SOME_SOME [(MAP Prod.fst ins), vals, var, dfy_ov] mp_tac
  \\ impl_tac
  >- (gvs [])
  \\ rpt strip_tac
  \\ mp_tac_spec alookup_nslookup_store_lookup [t, env, ins, vals, var, v, m, vs] mp_tac
  \\ impl_tac
  >- (gvs [])
  \\ rpt strip_tac
  \\ qexists_tac loc
  \\ gvs []
  \\ qexists_tac cml_v
  \\ gvs [])

/- HOL4: helper -/
theorem SNOC_LAST_FRONT_ne {α : Type} [Nonempty α] : ∀ (xs : List α), xs ≠ [] → SNOC (LAST xs) (FRONT xs) = xs
  | [], h => absurd rfl h
  | [_], _ => by simp [LAST, FRONT, SNOC]
  | a :: b :: t, _ => by
    have ih := SNOC_LAST_FRONT_ne (b :: t) (by simp)
    simp only [LAST, FRONT, SNOC]
    rw [ih]

/- HOL4: helper -/
theorem state_rel_imp {ffi : Type} (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state ffi) (env : semanticPrimitives.sem_env v) :
    state_rel m l s t env → s.clock = t.clock ∧ array_rel m s.heap t.refs ∧ locals_rel m l s.locals t.refs env.v :=
  fun h => h

/- HOL4: helper -/
theorem correct_exp_FunCall {ffi : Type} [Nonempty ffi] :
    ∀ (st₀ : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (name : mlstring) (args : List dafny_ast.exp),
      (∀ (v13 : member_decl) (v12 : mlstring) (ins : List (mlstring × type)) (v14 : type) (v15 v16 v17 : List dafny_ast.exp)
            (body : dafny_ast.exp) (in_names : List mlstring) (st₁ : dafny_semanticPrimitives.state) (v3 : exp_result (List value))
            (in_vs : List value) (st₂ : dafny_semanticPrimitives.state),
            get_member name (dafny_semanticPrimitives.sem_env.prog env) = some v13 ∧
              v13 = member_decl.Function v12 ins v14 v15 v16 v17 body ∧ in_names = MAP Prod.fst ins ∧
              evaluate_exps st₀ env args = (st₁, v3) ∧ v3 = exp_result.Rval in_vs ∧
              dafny_semanticPrimitives.set_up_call st₁ in_names in_vs [] = some st₂ ∧ ¬dafny_semanticPrimitives.state.clock st₂ = 0 →
            correct_exp (ffi := ffi) (dafny_evaluate.dec_clock st₂) env body) ∧
        (∀ (v13 : member_decl) (v12 : mlstring) (ins : List (mlstring × type)) (v14 : type) (v15 v16 v17 : List dafny_ast.exp)
            (body : dafny_ast.exp) (in_names : List mlstring),
            get_member name (dafny_semanticPrimitives.sem_env.prog env) = some v13 ∧
              v13 = member_decl.Function v12 ins v14 v15 v16 v17 body ∧ in_names = MAP Prod.fst ins →
            correct_exps (ffi := ffi) st₀ env args) →
      correct_exp (ffi := ffi) st₀ env (dafny_ast.exp.FunCall name args) := by
  hol4 ⟨⟩ (unfold correct_exp correct_exps
  \\ rpt strip_tac
  \\ gvs [from_exp_def, result_monad.bind_def, AllCaseEqs]
  \\ gvs [evaluate_exp_def]
  \\ namedCases_on (get_member name env.prog) ["", "member"]
  \\ gvs []
  \\ Cases_on member
  \\ gvs []
  \\ drule get_member_some_fun_name
  \\ strip_tac
  \\ gvs []
  \\ mp_tac_spec env_rel_nsLookup [env, env_cml, m', (member_decl.Function m' l' t' l'' l''' l'''' e)] mp_tac
  \\ simp_ []
  \\ rpt strip_tac
  \\ drule callable_rel_inversion
  \\ rpt strip_tac
  \\ drule_all find_recfun_some
  \\ rpt strip_tac
  \\ hol_have (∀ w, semanticPrimitives.do_opapp [semanticPrimitives.v.Recclosure env' cml_funs (strcat (implode (lit "dfy_")) m'), w] = some ({ env' with v := «namespace».nsBind cml_param w (build_rec_env cml_funs env' env'.v) }, cml_body)) by_ (strip_tac
    \\ irule do_opapp_recclosure
    \\ metis_tac [])
  \\ gvs [cml_fapp, «namespace».mk_id_def]
  \\ drule map_from_exp_len
  \\ strip_tac
  \\ namedCases_on (evaluate_exps st₀ env args) ["s₁ r"]
  \\ gvs []
  \\ Cases_on (r = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail)
  \\ gvs []
  \\ last_x_assum drule_all
  \\ rpt strip_tac
  \\ reverse (Cases_on r)
  >- (qpat_x_assum (bbb = (s', r_dfy)) mp_tac
      \\ simp_ []
      \\ strip_tac
      \\ hol_have (r_dfy = exp_result.Rerr e') by_ (simp_ [])
      \\ gvs [exps_post_rerr, exp_post_rerr]
      \\ qexists_tac ck
      \\ Cases_on (x = [])
      \\ gvs [evaluate_def, exps_post_rerr, exp_post_rerr]
      \\ mp_tac_spec cml_apps_apps [x.reverse, Ident («namespace».Short (strcat (implode (lit "dfy_")) m'))] mp_tac
      \\ simp_ []
      \\ strip_tac
      \\ drule evaluate_Apps_Rerr
      \\ disch_then (qspecl_then [Ident («namespace».Short (strcat (implode (lit "dfy_")) m'))] assume_tac)
      \\ gvs [])
  \\ drule evaluate_exps_length
  \\ strip_tac
  \\ namedCases_on (dafny_semanticPrimitives.set_up_call s₁ (MAP Prod.fst l') l''''' []) ["", "st₂"]
  \\ gvs [dafny_semanticPrimitives.set_up_call, safe_zip, AllCaseEqs, exps_post_rval]
  \\ Cases_on (s₁.clock = 0)
  \\ gvs []
  >- (qexists_tac ck
      \\ gvs [from_member_decl_def, set_up_cml_fun_def, result_monad.bind_def, AllCaseEqs]
      \\ Cases_on (x = [])
      >- (gvs [cml_apps_def, evaluate_def, semanticPrimitives.do_con_check_def, semanticPrimitives.build_conv_def]
          \\ gvs [state_rel_def, restore_caller, cml_state_preserved_def, exp_post_rerr, semanticPrimitives.evaluate.dec_clock_def])
      \\ mp_tac_spec cml_apps_apps [x.reverse, Ident («namespace».Short (strcat (implode (lit "dfy_")) m'))] mp_tac
      \\ simp_ []
      \\ strip_tac
      \\ hol_have (¬REVERSE (MAP Prod.fst l') = []) by_ (CCONTR_TAC
        \\ gvs [List.length_eq_zero_iff])
      \\ namedCases_on (REVERSE (MAP Prod.fst l')) ["", "p ps"]
      \\ gvs []
      \\ hol_have (cml_param = p ∧ cml_body = Funs ps (set_up_in_refs (MAP Prod.fst l') x')) by_ (gvs [cml_fun])
      \\ gvs []
      \\ hol_have (LENGTH (MAP Prod.fst l') = ps.length + 1) by_ (gvs [List.length_reverse])
      \\ hol_have (args.length = ps.length + 1) by_ (gvs [List.length_map])
      \\ mp_tac_spec semanticPrimitives.evaluate_Apps [ps, («namespace».Short (strcat (implode (lit "dfy_")) m')), (semanticPrimitives.v.Recclosure env' cml_funs (strcat (implode (lit "dfy_")) m')), ({ env' with v := «namespace».nsBind p (LAST cml_vs) (build_rec_env cml_funs env' env'.v) }), (set_up_in_refs (MAP Prod.fst l') x'), x, ({ t with clock := t.clock + ck }), env_cml, t'', cml_vs] mp_tac
      \\ impl_tac >- (gvs [])
      \\ rpt strip_tac
      \\ hol_have (t''.clock = 0) by_ (gvs [state_rel_def])
      \\ gvs [restore_caller, state_rel_def, cml_state_preserved_def, exp_post_rerr])
  \\ gvs [from_member_decl_def, set_up_cml_fun_def, result_monad.bind_def, AllCaseEqs]
  \\ (Cases_on (x = [])
  >- (hol_have (args.length = 0) by_ (gvs [])
      \\ hol_have (l' = []) by_ (gvs [List.length_eq_zero_iff])
      \\ gvs [evaluate_def, cml_fun, set_up_in_refs]
      \\ hol_have (state_rel m l (dafny_evaluate.dec_clock { s₁ with locals := [], locals_old := [], heap_old := s₁.heap, locals_prev := [], heap_prev := s₁.heap }) ({ t with clock := t.clock + ck - 1 }) ({ env' with v := «namespace».nsBind (implode []) (semanticPrimitives.v.Conv none []) (build_rec_env cml_funs env' env'.v) })) by_ (gvs [state_rel_def, dafny_evaluate.dec_clock, semanticPrimitives.evaluate.dec_clock_def, locals_rel_def])
      \\ hol_have (env_rel env ({ env' with v := build_rec_env cml_funs env' env'.v })) by_ (mp_tac_spec env_rel_build_rec_env [env, env_cml, env', clos_env, cml_funs] mp_tac
          \\ simp_ [])
      \\ hol_have (env_rel env ({ env' with v := «namespace».nsBind (implode []) (semanticPrimitives.v.Conv none []) (build_rec_env cml_funs env' env'.v) })) by_ (mp_tac_spec env_rel_nsBind_not_dfy [env, ({ env' with v := build_rec_env cml_funs env' env'.v }), implode [], (semanticPrimitives.v.Conv none [])] mp_tac
          \\ impl_tac >- (simp_ [isPrefix]
              \\ EVAL_TAC)
          \\ simp_ [])
      \\ last_x_assum drule_all
      \\ rpt strip_tac
      \\ qexists_tac (ck + ck')
      \\ hol_have (¬t.clock + ck = 0 ∧ t.clock + (ck + ck') - 1 = t.clock + ck - 1 + ck' ∧ ¬t.clock + (ck + ck') = 0 ∧ t.clock + (ck + ck') = t.clock + ck + ck') by_ (hol_have (s₁.clock = t.clock + ck) by_ (gvs [state_rel_def])
          \\ omega)
      \\ gvs [cml_apps_def, evaluate_def, semanticPrimitives.do_con_check_def, semanticPrimitives.build_conv_def, semanticPrimitives.evaluate.dec_clock_def]
      \\ qexists_tac t''
      \\ qexists_tac r_cml
      \\ mp_tac_spec state_rel_restore_caller [m, l, s₁, ({ t with clock := t.clock + ck }), env_cml, st₁, t'', ({ env' with v := «namespace».nsBind (implode []) (semanticPrimitives.v.Conv none []) (build_rec_env cml_funs env' env'.v) })] mp_tac
      \\ impl_tac >- (gvs [])
      \\ strip_tac
      \\ gvs [cml_state_preserved_def]))
  \\ hol_have (¬REVERSE (MAP Prod.fst l') = []) by_
       (CCONTR_TAC
        \\ gvs [List.length_eq_zero_iff])
  \\ namedCases_on (REVERSE (MAP Prod.fst l')) ["", "p ps"]
  \\ gvs []
  \\ hol_have (cml_param = p ∧ cml_body = Funs ps (set_up_in_refs (MAP Prod.fst l') x')) by_ (gvs [cml_fun])
  \\ gvs []
  \\ hol_have (MAP Prod.fst l' = REVERSE ps ++ [p]) by_ (gvs [List.reverse_eq_cons_iff])
  \\ hol_have (LENGTH (MAP Prod.fst l') = ps.length + 1) by_ (gvs [List.length_reverse])
  \\ hol_have (args.length = ps.length + 1) by_ (gvs [List.length_map])
  \\ hol_have (cml_vs.length = ps.length + 1) by_
       (imp_res_tac LIST_REL_LENGTH
        \\ gvs [])
  \\ hol_have (env_rel env ({ env' with v := build_rec_env cml_funs env' env'.v })) by_ (mp_tac_spec env_rel_build_rec_env [env, env_cml, env', clos_env, cml_funs] mp_tac
      \\ simp_ [])
  \\ hol_have (SNOC (LAST cml_vs) (FRONT cml_vs) = cml_vs) by_
       (irule SNOC_LAST_FRONT_ne
        \\ CCONTR_TAC
        \\ gvs [])
  \\ hol_have (∀ (y : semanticPrimitives.v) (ys : List semanticPrimitives.v), LENGTH (SNOC y ys) = LENGTH ys + 1) by_
       (Induct_on ys
        \\ gvs [SNOC])
  \\ hol_have (LENGTH (FRONT cml_vs) = LENGTH (REVERSE ps)) by_
       (hol_have (LENGTH (SNOC (LAST cml_vs) (FRONT cml_vs)) = LENGTH cml_vs) by_ (simp_ [])
        \\ gvs [List.length_reverse])
  \\ hol_have (env_rel env ({ env' with v := add_refs_to_env («namespace».nsAppend («namespace».alist_to_ns (ZIP (REVERSE ps, FRONT cml_vs))) («namespace».nsBind p (LAST cml_vs) (build_rec_env cml_funs env' env'.v))) (MAP Prod.fst l') (LENGTH t''.refs) })) by_ (mp_tac_spec env_rel_call [env, env', clos_env, cml_funs, (REVERSE ps), (MAP Prod.fst l'), (FRONT cml_vs), p, (LAST cml_vs), (LENGTH t''.refs)] mp_tac
      \\ impl_tac >- (conj_tac
          >- (first_x_assum irule)
          \\ conj_tac
          >- (first_x_assum irule)
          \\ conj_tac
          >- (first_x_assum irule)
          \\ conj_tac
          >- (first_x_assum irule)
          \\ conj_tac
          >- (gvs [])
          \\ conj_tac
          >- (gvs [])
          \\ hol_have (MAP Prod.fst (ZIP (REVERSE ps, FRONT cml_vs)) = REVERSE ps) by_ (gvs [MAP_ZIP])
          \\ rpt strip_tac
          \\ gvs [])
      \\ simp_ [])
  \\ hol_have (state_rel m (mk_locals_map (MAP Prod.fst l') (LENGTH t''.refs)) (dafny_evaluate.dec_clock { s₁ with locals := REVERSE (ZIP (REVERSE ps ++ [p], MAP some l''''')), locals_old := REVERSE (ZIP (REVERSE ps ++ [p], MAP some l''''')), heap_old := s₁.heap, locals_prev := REVERSE (ZIP (REVERSE ps ++ [p], MAP some l''''')), heap_prev := s₁.heap }) ({ t'' with clock := t''.clock - 1, refs := t''.refs ++ MAP semanticPrimitives.store_v.Refv cml_vs }) ({ env' with v := add_refs_to_env («namespace».nsAppend («namespace».alist_to_ns (ZIP (REVERSE ps, FRONT cml_vs))) («namespace».nsBind p (LAST cml_vs) (build_rec_env cml_funs env' env'.v))) (MAP Prod.fst l') (LENGTH t''.refs) })) by_ (mp_tac_spec state_rel_call [m, l, s₁, t'', env_cml, ({ env' with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP (REVERSE ps, FRONT cml_vs))) («namespace».nsBind p (LAST cml_vs) (build_rec_env cml_funs env' env'.v)) }), l', l''''', cml_vs] mp_tac
      \\ impl_tac >- (conj_tac
          >- (first_x_assum irule)
          \\ conj_tac
          >- (first_x_assum irule)
          \\ conj_tac
          >- (gvs [])
          \\ gvs [])
      \\ gvs [])
  \\ last_x_assum drule_all
  \\ rpt strip_tac
  \\ hol_have (¬t''.clock = 0 ∧ t''.clock + (ck' + ps.length) - (ps.length + 1) = t''.clock - 1 + ck' ∧ ¬t''.clock + (ck' + ps.length) < x.length ∧ x.length = ps.length + 1) by_
       (hol_have (s₁.clock = t''.clock) by_ (gvs [state_rel_def])
        \\ hol_have (x.length = ps.length + 1) by_ (gvs [])
        \\ omega)
  \\ qexists_tac (ck + (ck' + ps.length))
  \\ hol_have (evaluate.evaluate ({ t with clock := t.clock + ck + (ck' + ps.length) }) env_cml x = (({ t'' with clock := t''.clock + (ck' + ps.length) }), semanticPrimitives.Rval cml_vs)) by_ (mp_tac_spec evaluate_add_to_clock [({ t with clock := t.clock + ck }), env_cml, x, t'', (semanticPrimitives.Rval cml_vs), (ck' + ps.length)] mp_tac
      \\ simp_ [])
  \\ hol_have (semanticPrimitives.do_opapp [(semanticPrimitives.v.Recclosure env' cml_funs (strcat (implode (lit "dfy_")) m')), LAST cml_vs] = some (({ env' with v := «namespace».nsBind p (LAST cml_vs) (build_rec_env cml_funs env' env'.v) }), Funs ps (set_up_in_refs (MAP Prod.fst l') x'))) by_ (simp_ [])
  \\ hol_have (evaluate.evaluate ({ t with clock := t.clock + ck + (ck' + ps.length) }) env_cml [cml_apps (Ident («namespace».Short (strcat (implode (lit "dfy_")) m'))) x.reverse] = evaluate.evaluate ({ t'' with clock := t''.clock - 1 + ck' }) ({ env' with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP (REVERSE ps, FRONT cml_vs))) («namespace».nsBind p (LAST cml_vs) (build_rec_env cml_funs env' env'.v)) }) [(set_up_in_refs (MAP Prod.fst l') x')]) by_ (hol_have (¬x.reverse = []) by_ (gvs [])
      \\ mp_tac_spec cml_apps_apps [(x.reverse), (Ident («namespace».Short (strcat (implode (lit "dfy_")) m')))] mp_tac
      \\ simp_ []
      \\ strip_tac
      \\ mp_tac_spec semanticPrimitives.evaluate_Apps [ps, («namespace».Short (strcat (implode (lit "dfy_")) m')), (semanticPrimitives.v.Recclosure env' cml_funs (strcat (implode (lit "dfy_")) m')), ({ env' with v := «namespace».nsBind p (LAST cml_vs) (build_rec_env cml_funs env' env'.v) }), (set_up_in_refs (MAP Prod.fst l') x'), x, ({ t with clock := t.clock + ck + (ck' + ps.length) }), env_cml, ({ t'' with clock := t''.clock + (ck' + ps.length) }), cml_vs] mp_tac
      \\ simp_ [Ident])
  \\ hol_have (LIST_REL (fun n v => «namespace».nsLookup (semanticPrimitives.sem_env.v ({ env' with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP (REVERSE ps, FRONT cml_vs))) («namespace».nsBind p (LAST cml_vs) (build_rec_env cml_funs env' env'.v)) })) («namespace».Short n) = some v) (MAP Prod.fst l') cml_vs) by_ (mp_tac_spec nsappend_alist_to_ns_nsbind [(FRONT cml_vs), (REVERSE ps), p, (LAST cml_vs), (build_rec_env cml_funs env' env'.v)] mp_tac
      \\ impl_tac >- (simp_ [])
      \\ strip_tac
      \\ hol_have (∀ (y : mlstring) (ys : List mlstring), SNOC y ys = ys ++ [y]) by_ (Induct_on ys
          \\ gvs [SNOC])
      \\ hol_have (SNOC p (REVERSE ps) = MAP Prod.fst l') by_ (simp_ [])
      \\ simp_ []
      \\ irule LIST_REL_nsLookup_nsAppend
      \\ gvs [List.length_reverse])
  \\ hol_have (ALL_DISTINCT (MAP Prod.fst l')) by_ (simp_ [])
  \\ hol_have (evaluate.evaluate ({ t with clock := t.clock + (ck + (ck' + ps.length)) }) env_cml [cml_apps (Ident («namespace».Short (strcat (implode (lit "dfy_")) m'))) x.reverse] = (t''', r_cml)) by_ (hol_have (t.clock + (ck + (ck' + ps.length)) = t.clock + ck + (ck' + ps.length)) by_ (omega)
      \\ mp_tac_spec evaluate_set_up_in_refs [(MAP Prod.fst l'), cml_vs, ({ t'' with clock := t''.clock - 1 + ck' }), ({ env' with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP (REVERSE ps, FRONT cml_vs))) («namespace».nsBind p (LAST cml_vs) (build_rec_env cml_funs env' env'.v)) }), x'] mp_tac
      \\ gvs [])
  \\ qexists_tac t'''
  \\ qexists_tac r_cml
  \\ hol_have (store_preserve_all t''.refs t'''.refs) by_
       (mp_tac_spec store_preserve_all_decat [t''.refs, (MAP semanticPrimitives.store_v.Refv cml_vs), t'''.refs] mp_tac
        \\ simp_ [])
  \\ hol_have (store_preserve_all t.refs t'''.refs) by_
       (mp_tac_spec store_preserve_all_trans [t.refs, t''.refs, t'''.refs] mp_tac
        \\ simp_ [])
  \\ hol_have (st₁.clock = t'''.clock ∧ array_rel m st₁.heap t'''.refs) by_ (imp_res_tac state_rel_imp)
  \\ hol_have (locals_rel m l s₁.locals t''.refs env_cml.v) by_ (imp_res_tac state_rel_imp)
  \\ hol_have (locals_rel m l s₁.locals t'''.refs env_cml.v) by_
       (mp_tac_spec store_preserve_all_locals_rel [m, l, s₁, t'', env_cml.v, t'''] mp_tac
        \\ simp_ [])
  \\ hol_have (cml_state_preserved t t''') by_ (gvs [cml_state_preserved_def])
  \\ hol_have (state_rel m l (restore_caller st₁ s₁) t''' env_cml) by_
       (rewrite_tac [state_rel_def]
        \\ simp_ [dafny_semanticPrimitives.restore_caller])
  \\ simp_ [])

/- HOL4: helper -/
theorem correct_exp_uncompiled {ffi : Type} [Nonempty ffi] :
    ∀ (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (e : dafny_ast.exp),
      (∀ c, from_exp e ≠ Sum.inr c) →
      correct_exp (ffi := ffi) st env e := by
  hol4 ⟨⟩ (unfold correct_exp
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: helper -/
theorem correct_exps_nil {ffi : Type} [Nonempty ffi] :
    ∀ (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env),
      correct_exps (ffi := ffi) st env [] := by
  hol4 ⟨⟩ (unfold correct_exps
  \\ rpt strip_tac
  \\ qexists_tac (0)
  \\ simp_ [clock_add_zero]
  \\ gvs [map_from_exp, evaluate_exp_def, evaluate_def, cml_state_preserved_def, exps_post_rval])

/- HOL4: helper -/
theorem correct_exps_cons {ffi : Type} [Nonempty ffi] :
    ∀ (st₀ : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (e : dafny_ast.exp) (es : List dafny_ast.exp),
      (∀ (st₁ : dafny_semanticPrimitives.state) (v3 : exp_result value) (v : value),
            evaluate_exp st₀ env e = (st₁, v3) ∧ v3 = exp_result.Rval v → correct_exps (ffi := ffi) st₁ env es) ∧ correct_exp (ffi := ffi) st₀ env e →
      correct_exps (ffi := ffi) st₀ env (e :: es) := by
  hol4 ⟨⟩ (unfold correct_exps correct_exp
  \\ rpt strip_tac
  \\ gvs [map_from_exp, evaluate_exp_def, result_monad.bind_def, AllCaseEqs]
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs [exp_post_rval, exp_post_rerr]
  >- (first_x_assum drule_all
      \\ rpt strip_tac
      \\ qexists_tac (ck + ck')
      \\ rev_drule evaluate_add_to_clock
      \\ gvs []
      \\ disch_then (qspecl_then [ck'] assume_tac)
      \\ simp_ [GSYM Nat.add_assoc]
      \\ Cases_on x'
      \\ gvs [evaluate_def, exps_post_rval, cml_state_preserved_def]
      \\ irule store_preserve_all_trans
      \\ metis_tac [])
  >- (first_x_assum drule_all
      \\ rpt strip_tac
      \\ qexists_tac (ck + ck')
      \\ rev_drule evaluate_add_to_clock
      \\ gvs []
      \\ disch_then (qspecl_then [ck'] assume_tac)
      \\ simp_ [GSYM Nat.add_assoc]
      \\ Cases_on x'
      \\ gvs [evaluate_def, exps_post_rerr, cml_state_preserved_def]
      \\ irule store_preserve_all_trans
      \\ metis_tac [])
  \\ qexists_tac ck
  \\ Cases_on x'
  \\ gvs [evaluate_def, exps_post_rerr])

/- HOL4: (∀s env_dfy e_dfy s' r_dfy t env_cml e_cml m l.
     evaluate_exp s env_dfy e_dfy = (s',r_dfy) ∧ from_exp e_dfy = INR e_cml ∧ state_rel m l s t env_cml ∧
     env_rel env_dfy env_cml ∧ is_fresh_exp e_dfy ∧ r_dfy ≠ Rerr Rfail ⇒
     ∃ck t' r_cml.
       evaluate (t with clock := t.clock + ck) env_cml [e_cml] = (t',r_cml) ∧ store_preserve_all t.refs t'.refs ∧
       state_rel m l s' t' env_cml ∧ cml_state_preserved t t' ∧ exp_res_rel m r_dfy r_cml) ∧
  ∀s env_dfy es_dfy s' rs_dfy t env_cml es_cml m l.
    evaluate_exps s env_dfy es_dfy = (s',rs_dfy) ∧ map_from_exp es_dfy = INR es_cml ∧ state_rel m l s t env_cml ∧
    env_rel env_dfy env_cml ∧ EVERY (λe. is_fresh_exp e) es_dfy ∧ rs_dfy ≠ Rerr Rfail ⇒
    ∃ck t' rs_cml.
      evaluate (t with clock := t.clock + ck) env_cml es_cml = (t',rs_cml) ∧ store_preserve_all t.refs t'.refs ∧
      state_rel m l s' t' env_cml ∧ cml_state_preserved t t' ∧ exp_ress_rel m rs_dfy rs_cml -/
theorem correct_from_exp {ffi : Type} [Nonempty ffi] :
    (∀ (s : dafny_semanticPrimitives.state) (env_dfy : dafny_semanticPrimitives.sem_env) (e_dfy : dafny_ast.exp)
        (s' : dafny_semanticPrimitives.state) (r_dfy : exp_result value) (t : semanticPrimitives.state ffi)
        (env_cml : semanticPrimitives.sem_env v) (e_cml : ast.exp) (m : fmap Nat Nat) (l : fmap mlstring Nat),
        evaluate_exp s env_dfy e_dfy = (s', r_dfy) ∧
            from_exp e_dfy = Sum.inr e_cml ∧
              state_rel m l s t env_cml ∧
                env_rel env_dfy env_cml ∧
                  is_fresh_exp e_dfy ∧ ¬r_dfy = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail →
          ∃ ck t' r_cml,
            evaluate { t with clock := semanticPrimitives.state.clock t + ck } env_cml [e_cml] = (t', r_cml) ∧
              store_preserve_all (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
                state_rel m l s' t' env_cml ∧ cml_state_preserved t t' ∧ exp_res_rel m r_dfy r_cml) ∧
      ∀ (s : dafny_semanticPrimitives.state) (env_dfy : dafny_semanticPrimitives.sem_env) (es_dfy : List dafny_ast.exp)
        (s' : dafny_semanticPrimitives.state) (rs_dfy : exp_result (List value)) (t : semanticPrimitives.state ffi)
        (env_cml : semanticPrimitives.sem_env v) (es_cml : List ast.exp) (m : fmap Nat Nat) (l : fmap mlstring Nat),
        evaluate_exps s env_dfy es_dfy = (s', rs_dfy) ∧
            map_from_exp es_dfy = Sum.inr es_cml ∧
              state_rel m l s t env_cml ∧
                env_rel env_dfy env_cml ∧
                  EVERY (fun e => is_fresh_exp e) es_dfy ∧
                    ¬rs_dfy = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail →
          ∃ ck t' rs_cml,
            evaluate { t with clock := semanticPrimitives.state.clock t + ck } env_cml es_cml = (t', rs_cml) ∧
              store_preserve_all (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
                state_rel m l s' t' env_cml ∧ cml_state_preserved t t' ∧ exp_ress_rel m rs_dfy rs_cml := by
  hol4 ⟨⟩ (change ((∀ s env e, correct_exp (ffi := ffi) s env e) ∧ (∀ s env es, correct_exps (ffi := ffi) s env es))
  \\ recInduct evaluate_exp_ind
  \\ rpt conj_tac
  >- (metis_tac [correct_exp_Lit])
  >- (metis_tac [correct_exp_Var])
  >- (metis_tac [correct_exp_If])
  >- (metis_tac [correct_exp_UnOp])
  >- (metis_tac [correct_exp_BinOp])
  >- (metis_tac [correct_exp_ArrLen])
  >- (metis_tac [correct_exp_ArrSel])
  >- (metis_tac [correct_exp_FunCall])
  >- (rpt strip_tac
      \\ irule correct_exp_uncompiled
      \\ simp_ [from_exp_def])
  >- (rpt strip_tac
      \\ irule correct_exp_uncompiled
      \\ simp_ [from_exp_def])
  >- (rpt strip_tac
      \\ irule correct_exp_uncompiled
      \\ simp_ [from_exp_def])
  >- (rpt strip_tac
      \\ irule correct_exp_uncompiled
      \\ simp_ [from_exp_def])
  >- (rpt strip_tac
      \\ irule correct_exp_uncompiled
      \\ simp_ [from_exp_def])
  >- (rpt strip_tac
      \\ irule correct_exp_uncompiled
      \\ simp_ [from_exp_def])
  >- (rpt strip_tac
      \\ irule correct_exp_uncompiled
      \\ simp_ [from_exp_def])
  >- (rpt strip_tac
      \\ irule correct_exp_uncompiled
      \\ simp_ [from_exp_def])
  >- (metis_tac [correct_exps_nil])
  \\ metis_tac [correct_exps_cons])

/- HOL4: array_rel m s.heap t.refs ⇒ m ⊑ m⟨LENGTH s.heap ↦ LENGTH t.refs⟩ -/
theorem array_rel_submap {α : Type} [Nonempty α] (m : fmap Nat Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state α) :
    array_rel m (dafny_semanticPrimitives.state.heap s) (semanticPrimitives.state.refs t) →
      SUBMAP m (FUPDATE m (LENGTH (dafny_semanticPrimitives.state.heap s), LENGTH (semanticPrimitives.state.refs t))) := by
  hol4 ⟨⟩ (gvs [array_rel_def, SUBMAP_DEF, FAPPLY_FUPDATE_THM, FDOM_FUPDATE]
  \\ rpt strip_tac
  \\ first_x_assum drule
  \\ simp_ [])

/- HOL4: val_rel m dfy_v cml_v ∧ m ⊑ m' ⇒ val_rel m' dfy_v cml_v -/
theorem submap_val_rel (m : fmap Nat Nat) (dfy_v : value) (cml_v : v) (m' : fmap Nat Nat) :
    val_rel m dfy_v cml_v ∧ SUBMAP m m' → val_rel m' dfy_v cml_v := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [val_rel_cases, SUBMAP_FLOOKUP_EQN])

/- HOL4: P x y ⇒ LIST_REL P (REPLICATE n x) (REPLICATE n y) -/
theorem IMP_LIST_REL_REPLICATE {β α : Type} [Nonempty β] [Nonempty α] (P : α → β → Prop) (x : α) (y : β) (n : Nat) :
    P x y → LIST_REL P (REPLICATE n x) (REPLICATE n y) := by
  hol4 ⟨⟩ (rewrite_tac [LIST_REL_EL_EQN]
  \\ rpt strip_tac
  >- simp_ []
  \\ dep_rewrite [EL_REPLICATE]
  \\ fs []
  \\ dep_rewrite [EL_REPLICATE]
  \\ fs [])

/- HOL4: array_rel m s.heap t.refs ∧ val_rel m init_v init_cml_v ⇒
  array_rel m⟨LENGTH s.heap ↦ LENGTH t.refs⟩ (SNOC (HArr (REPLICATE (Num i) init_v) ty) s.heap) (t.refs ++ [Varray (REPLICATE (Num i) init_cml_v)]) -/
theorem array_rel_add {ffi : Type} [Nonempty ffi] (m : fmap Nat Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state ffi) (init_v : value) (init_cml_v : v) (i : Int) (ty : type) :
    array_rel m (dafny_semanticPrimitives.state.heap s) (semanticPrimitives.state.refs t) ∧ val_rel m init_v init_cml_v →
      array_rel (FUPDATE m (LENGTH (dafny_semanticPrimitives.state.heap s), LENGTH (semanticPrimitives.state.refs t)))
        (SNOC (heap_value.HArr (REPLICATE (Num i) init_v) ty) (dafny_semanticPrimitives.state.heap s))
        (APPEND (semanticPrimitives.state.refs t) [Varray (REPLICATE (Num i) init_cml_v)]) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have (SUBMAP m (FUPDATE m (LENGTH s.heap, LENGTH t.refs))) by_ (imp_res_tac array_rel_submap)
  \\ hol_have (val_rel (FUPDATE m (LENGTH s.heap, LENGTH t.refs)) init_v init_cml_v) by_
       (irule submap_val_rel
        \\ qexists_tac (m)
        \\ simp_ [])
  \\ gvs [array_rel_def]
  \\ rpt strip_tac
  \\ gvs []
  >- (simp_ [INJ_DEF, FDOM_FUPDATE, FAPPLY_FUPDATE_THM]
      \\ hol_have (∀ x, IN x (FDOM m) → FAPPLY m x < LENGTH t.refs) by_
           (rpt strip_tac
            \\ hol_have (IN (FAPPLY m x) (FRANGE m)) by_
                 (simp_ [TO_FLOOKUP, FLOOKUP_DEF]
                  \\ qexists_tac (x)
                  \\ gvs [])
            \\ res_tac)
      \\ rpt strip_tac
      \\ gvs [])
  >- (res_tac
      \\ decide_tac)
  >- (simp_ [store_lookup_def, EL_APPEND])
  >- (mp_tac_spec FRANGE_DOMSUB_SUBSET [m, LENGTH s.heap] mp_tac
      \\ simp_ [SUBSET_DEF]
      \\ rpt strip_tac
      \\ res_tac
      \\ res_tac
      \\ simp_ [])
  >- (mp_tac_spec FRANGE_DOMSUB_SUBSET [m, LENGTH s.heap] mp_tac
      \\ simp_ [SUBSET_DEF]
      \\ rpt strip_tac
      \\ res_tac
      \\ res_tac
      \\ drule store_lookup_append
      \\ simp_ [])
  \\ gvs [LLOOKUP_EQ_EL]
  \\ (rename1 (loc < Nat.succ _))
  \\ Cases_on (loc = LENGTH s.heap)
  \\ gvs []
  >- (gvs [store_lookup_def, EL_APPEND]
      \\ irule IMP_LIST_REL_REPLICATE
      \\ simp_ [])
  \\ gvs [EL_APPEND]
  \\ hol_have (loc < LENGTH s.heap) by_ gvs []
  \\ gvs []
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs []
  \\ gvs [store_lookup_def]
  \\ simp_ [EL_APPEND]
  \\ conj_tac
  >- simp_ []
  \\ irule LIST_REL_mono
  \\ first_x_assum irule_at
  \\ rpt strip_tac
  \\ irule submap_val_rel
  \\ first_x_assum irule_at
  \\ simp_ [])

/- HOL4: locals_rel m l s.locals t.refs env_cml ∧ m ⊑ m' ⇒ locals_rel m' l s.locals (t.refs ++ xs) env_cml -/
theorem locals_rel_add_array {α : Type} [Nonempty α] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state α) (env_cml : «namespace».namespace mlstring mlstring v) (m' : fmap Nat Nat) (xs : List (store_v v)) :
    locals_rel m l (dafny_semanticPrimitives.state.locals s) (semanticPrimitives.state.refs t) env_cml ∧ SUBMAP m m' →
      locals_rel m' l (dafny_semanticPrimitives.state.locals s) (APPEND (semanticPrimitives.state.refs t) xs) env_cml := by
  hol4 ⟨⟩ (gvs [locals_rel_def]
  \\ rpt strip_tac
  >- (last_x_assum drule
      \\ gvs [])
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs []
  \\ gvs [store_lookup_def, EL_APPEND]
  \\ rpt strip_tac
  >- decide_tac
  \\ irule submap_val_rel
  \\ gvs [])

/- HOL4: is_extension xs m m -/
theorem is_extension_same {β α : Type} [Nonempty β] [Nonempty α] (xs : List α) (m : fmap β Nat) :
    is_extension xs m m := by
  hol4 ⟨⟩ (simp_ [is_extension_def])
attribute [hol_ss] is_extension_same

/- HOL4: LENGTH t_refs ≤ cml_loc ⇒ is_extension t_refs m m⟨dfy_loc ↦ cml_loc⟩ -/
theorem is_extension_fupdate {β α : Type} [Nonempty β] [Nonempty α] (t_refs : List α) (cml_loc : Nat) (m : fmap β Nat) (dfy_loc : β) :
    LENGTH t_refs ≤ cml_loc → is_extension t_refs m (FUPDATE m (dfy_loc, cml_loc)) := by
  hol4 ⟨⟩ (simp_ [is_extension_def]
  \\ rpt strip_tac
  >- simp_ []
  \\ mp_tac_spec FRANGE_DOMSUB_SUBSET [m, dfy_loc] mp_tac
  \\ simp_ [SUBSET_DEF]
  \\ metis_tac [])

/- HOL4: is_extension (xs ++ ys) m m₁ ⇒ is_extension xs m m₁ -/
theorem is_extension_decat {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (xs : List α) (ys : List α) (m : fmap β Nat) (m₁ : fmap γ Nat) :
    is_extension (APPEND xs ys) m m₁ → is_extension xs m m₁ := by
  hol4 ⟨⟩ (simp_ [is_extension_def]
  \\ rpt strip_tac
  \\ res_tac
  \\ gvs [])

/- HOL4: is_extension xs m m₁ ∧ LENGTH xs' ≤ LENGTH xs ⇒ is_extension xs' m m₁ -/
theorem is_extension_weaken {β α : Type} [Nonempty β] [Nonempty α] (xs : List (store_v v)) (m : fmap α Nat) (m₁ : fmap β Nat) (xs' : List (store_v v)) :
    is_extension xs m m₁ ∧ LENGTH xs' ≤ LENGTH xs → is_extension xs' m m₁ := by
  hol4 ⟨⟩ (simp_ [is_extension_def]
  \\ rpt strip_tac
  \\ res_tac
  \\ gvs [])

/- HOL4: is_extension xs m m₁ ∧ is_extension ys m₁ m₂ ∧ LENGTH xs ≤ LENGTH ys ⇒ is_extension xs m m₂ -/
theorem is_extension_trans {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (xs : List α) (m : fmap β Nat) (m₁ : fmap Nat Nat) (ys : List (store_v v)) (m₂ : fmap γ Nat) :
    is_extension xs m m₁ ∧ is_extension ys m₁ m₂ ∧ LENGTH xs ≤ LENGTH ys → is_extension xs m m₂ := by
  hol4 ⟨⟩ (simp_ [is_extension_def]
  \\ rpt strip_tac
  \\ res_tac
  \\ gvs [])

/- HOL4: helper, the first conjunct of correct_from_exp -/
theorem correct_from_exp_fst {ffi : Type} [Nonempty ffi] :
    ∀ (s : dafny_semanticPrimitives.state) (env_dfy : dafny_semanticPrimitives.sem_env) (e_dfy : dafny_ast.exp)
        (s' : dafny_semanticPrimitives.state) (r_dfy : exp_result value) (t : semanticPrimitives.state ffi)
        (env_cml : semanticPrimitives.sem_env v) (e_cml : ast.exp) (m : fmap Nat Nat) (l : fmap mlstring Nat),
        evaluate_exp s env_dfy e_dfy = (s', r_dfy) ∧
            from_exp e_dfy = Sum.inr e_cml ∧
              state_rel m l s t env_cml ∧
                env_rel env_dfy env_cml ∧
                  is_fresh_exp e_dfy ∧ ¬r_dfy = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail →
          ∃ ck t' r_cml,
            evaluate { t with clock := semanticPrimitives.state.clock t + ck } env_cml [e_cml] = (t', r_cml) ∧
              store_preserve_all (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
                state_rel m l s' t' env_cml ∧ cml_state_preserved t t' ∧ exp_res_rel m r_dfy r_cml := correct_from_exp.1

/- HOL4: ∀s env_dfy rhs_dfy s' r_dfy t env_cml e_cml m l.
    evaluate_rhs_exp s env_dfy rhs_dfy = (s',r_dfy) ∧ from_rhs_exp rhs_dfy = INR e_cml ∧ state_rel m l s t env_cml ∧
    env_rel env_dfy env_cml ∧ is_fresh_rhs_exp rhs_dfy ∧ r_dfy ≠ Rerr Rfail ⇒
    ∃ck t' m' r_cml.
      evaluate (t with clock := t.clock + ck) env_cml [e_cml] = (t',r_cml) ∧ store_preserve_all t.refs t'.refs ∧
      state_rel m' l s' t' env_cml ∧ cml_state_preserved t t' ∧ exp_res_rel m' r_dfy r_cml ∧ m ⊑ m' ∧
      is_extension t.refs m m' -/
theorem correct_from_rhs_exp {ffi : Type} [Nonempty ffi] (s : dafny_semanticPrimitives.state) (env_dfy : dafny_semanticPrimitives.sem_env) (rhs_dfy : rhs_exp) (s' : dafny_semanticPrimitives.state) (r_dfy : exp_result value) (t : semanticPrimitives.state ffi) (env_cml : semanticPrimitives.sem_env v) (e_cml : ast.exp) (m : fmap Nat Nat) (l : fmap mlstring Nat) :
    evaluate_rhs_exp s env_dfy rhs_dfy = (s', r_dfy) ∧
        from_rhs_exp rhs_dfy = Sum.inr e_cml ∧
          state_rel m l s t env_cml ∧
            env_rel env_dfy env_cml ∧
              is_fresh_rhs_exp rhs_dfy ∧ ¬r_dfy = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail →
      ∃ ck t' m' r_cml,
        evaluate { t with clock := semanticPrimitives.state.clock t + ck } env_cml [e_cml] = (t', r_cml) ∧
          store_preserve_all (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
            state_rel m' l s' t' env_cml ∧
              cml_state_preserved t t' ∧
                exp_res_rel m' r_dfy r_cml ∧ SUBMAP m m' ∧ is_extension (semanticPrimitives.state.refs t) m m' := by
  hol4 ⟨s env_dfy rhs_dfy s' r_dfy t env_cml e_cml m l⟩ (Cases_on rhs_dfy
  \\ rpt strip_tac
  >- (gvs [evaluate_rhs_exp_def, from_rhs_exp_def, is_fresh_rhs_exp_def]
      \\ drule_all correct_from_exp_fst
      \\ disch_then (choose ck (choose t' (choose r_cml assume_tac)))
      \\ qexists_tac (ck)
      \\ qexists_tac (t')
      \\ qexists_tac (m)
      \\ qexists_tac (r_cml)
      \\ gvs [is_extension_def])
  \\ (rename1 (from_rhs_exp (rhs_exp.ArrAlloc len_e init_e ty) = _))
  \\ gvs [evaluate_rhs_exp_def, is_fresh_rhs_exp_def]
  \\ gvs [from_rhs_exp_def, oneline bind_def]
  \\ namedCases_on (from_exp len_e) ["err", "cml_len"]
  \\ gvs []
  \\ namedCases_on (from_exp init_e) ["err", "cml_init"]
  \\ gvs []
  \\ namedCases_on (evaluate_exp s env_dfy len_e) ["s₁ r"]
  \\ gvs []
  \\ hol_have (¬r = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail) by_
       ((CCONTR_TAC
         \\ pop_assum assume_tac)
        \\ gvs [])
  \\ drule_all correct_from_exp_fst
  \\ disch_then (choose ck (choose t₁ mp_tac))
  \\ rpt strip_tac
  \\ gvs []
  \\ reverse (namedCases_on (r) ["len_v", "err"])
  \\ gvs []
  >- (qexists_tac (ck)
      \\ qexists_tac (t₁)
      \\ qexists_tac (m)
      \\ gvs [cml_alloc_arr_def, evaluate_def, is_extension_def])
  \\ namedCases_on (evaluate_exp s₁ env_dfy init_e) ["s₂ r"]
  \\ gvs []
  \\ hol_have (¬r = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail) by_
       ((CCONTR_TAC
         \\ pop_assum assume_tac)
        \\ gvs [])
  \\ namedCases_on (r_cml) ["vs", "e"]
  \\ gvs []
  \\ namedCases_on (vs) ["", "cml_v rest"]
  \\ gvs []
  \\ Cases_on rest
  \\ gvs []
  \\ mp_tac_spec correct_from_exp_fst [s₁, env_dfy, init_e, s₂, r, t₁, ({ env_cml with v := «namespace».nsBind (implode (lit " len")) cml_v env_cml.v }), cml_init, m, l] mp_tac
  \\ hol_have (¬is_fresh (implode (lit " len"))) by_
       (hol_have (lit "v" = [CHR 118] ∧ lit " len" = [CHR 32, CHR 108, CHR 101, CHR 110]) by_ EVAL_TAC
        \\ gvs [is_fresh_def, isprefix_thm, explode_implode, isPREFIX]
        \\ EVAL_TAC)
  \\ impl_tac
  \\ gvs []
  >- (conj_tac
   >- (mp_tac_spec state_rel_env_push_not_fresh [m, l, s₁, t₁, env_cml, (implode (lit " len")), cml_v] mp_tac
    \\ simp_ [])
   \\ mp_tac_spec env_rel_env_change [env_cml, ({ env_cml with v := «namespace».nsBind (implode (lit " len")) cml_v env_cml.v }), env_dfy] mp_tac
   \\ impl_tac
   >- (conj_tac
    >- (rpt strip_tac
     \\ (rename1 (isPrefix (implode (lit "dfy_")) n))
     \\ hol_have (n ≠ implode (lit " len")) by_ (strip_tac
      \\ gvs [isprefix_strcat, strcat_def, concat_def])
     \\ simp_ [neq_nslookup_nsbind])
    \\ conj_tac
    >- (fs [env_rel_def]
     \\ qexists_tac (clos_env)
     \\ hol_have (¬implode (lit "int_to_string") = implode (lit " len")) by_ (EVAL_TAC
      \\ gvs [])
     \\ simp_ [neq_nslookup_nsbind])
    \\ gvs [env_rel_def, has_cons_def])
   \\ simp_ [])
  \\ disch_then (choose ck₁ (choose t₂ mp_tac))
  \\ rpt strip_tac
  \\ gvs []
  \\ hol_have (evaluate { t' with clock := t'.clock + (ck₁ + ck) } env_cml [cml_len] = ({ t₁ with clock := t₁.clock + ck₁ }, semanticPrimitives.Rval [cml_v])) by_ (mp_tac_spec evaluate_add_to_clock [({ t' with clock := t'.clock + ck }), env_cml, [cml_len], t₁, (semanticPrimitives.Rval [cml_v]), ck₁] mp_tac
   \\ gvs [Nat.add_comm, Nat.add_left_comm])
  \\ qexists_tac (ck₁ + ck)
  \\ gvs [cml_alloc_arr_def, evaluate_def, do_con_check_def]
  \\ reverse (namedCases_on (r) ["init_v", "err"])
  \\ gvs []
  >- (namedCases_on (r_cml) ["vs", "e"]
      \\ gvs []
      \\ hol_have (state_rel m l s₂ t₂ env_cml) by_
           (mp_tac_spec state_rel_env_pop_not_fresh [(implode (lit " len")), m, l, s₂, t₂, cml_v, env_cml] mp_tac
            \\ simp_ [])
      \\ hol_have (store_preserve_all t'.refs t₂.refs) by_
           (mp_tac_spec store_preserve_all_trans [t'.refs, t₁.refs, t₂.refs] mp_tac
            \\ simp_ [])
      \\ gvs []
      \\ qexists_tac (m)
      \\ gvs [cml_state_preserved_def, is_extension_def, SUBMAP_REFL])
  \\ namedCases_on (r_cml) ["vs", "e"]
  \\ gvs []
  \\ namedCases_on (vs) ["", "init_cml rest"]
  \\ gvs []
  \\ Cases_on rest
  \\ gvs []
  \\ namedCases_on (alloc_array s₂ len_v init_v ty) ["", "res"]
  \\ gvs [alloc_array_def]
  \\ Cases_on len_v
  \\ gvs [val_to_num_def]
  \\ qpat_x_assum (val_rel m (value.IntV _) _) mp_tac
  \\ simp_ [val_rel_cases]
  \\ strip_tac
  \\ gvs []
  \\ Cases_on (I < 0)
  \\ gvs []
  \\ hol_have (ABS I = I) by_ (gvs [ABS])
  \\ gvs [dafny_do_app, store_alloc_def, build_conv_def]
  \\ qexists_tac ({ t₂ with refs := APPEND t₂.refs [Varray (REPLICATE (Num I) init_cml)] })
  \\ qexists_tac (FUPDATE m (LENGTH s₂.heap, LENGTH t₂.refs))
  \\ qexists_tac (semanticPrimitives.Rval [Conv none [Litv (IntLit I), Loc True (LENGTH t₂.refs)]])
  \\ conj_tac
  >- (Cases_on (I < 0)
      \\ gvs [])
  \\ conj_tac
  >- (mp_tac_spec store_preserve_all_concat [t'.refs, t₂.refs, [Varray (REPLICATE (Num I) init_cml)]] mp_tac
      \\ mp_tac_spec store_preserve_all_trans [t'.refs, t₁.refs, t₂.refs] mp_tac
      \\ simp_ [])
  \\ hol_have (state_rel m l s₂ t₂ env_cml) by_
       (mp_tac_spec state_rel_env_pop_not_fresh [(implode (lit " len")), m, l, s₂, t₂, (Litv (IntLit I)), env_cml] mp_tac
        \\ simp_ [])
  \\ conj_tac
  >- (gvs [state_rel_def]
      \\ conj_tac
      >- (mp_tac_spec array_rel_add [m, s₂, t₂, init_v, init_cml, I, ty] mp_tac
          \\ gvs [SNOC_APPEND])
      \\ mp_tac_spec array_rel_submap [m, s₂, t₂] mp_tac
      \\ mp_tac_spec locals_rel_add_array [m, l, s₂, t₂, env_cml.v, (FUPDATE m (LENGTH s₂.heap, LENGTH t₂.refs)), [Varray (REPLICATE (Num I) init_cml)]] mp_tac
      \\ gvs [])
  \\ conj_tac
  >- (gvs [cml_state_preserved_def])
  \\ conj_tac
  >- (hol_have (int_of_num (Num I) = I) by_ (gvs [INT_OF_NUM])
      \\ gvs [FLOOKUP_UPDATE])
  \\ conj_tac
  >- (mp_tac_spec array_rel_submap [m, s₂, t₂] mp_tac
      \\ gvs [state_rel_def])
  \\ mp_tac_spec is_extension_fupdate [t'.refs, (LENGTH t₂.refs), m, (LENGTH s₂.heap)] mp_tac
  \\ imp_res_tac store_preserve_all_length
  \\ gvs [])

/- HOL4: ∀s env_dfy rhss_dfy s' r_dfy t env_cml es_cml m l.
    evaluate_rhs_exps s env_dfy rhss_dfy = (s',r_dfy) ∧ result_mmap from_rhs_exp rhss_dfy = INR es_cml ∧
    state_rel m l s t env_cml ∧ env_rel env_dfy env_cml ∧ EVERY (λrhs. is_fresh_rhs_exp rhs) rhss_dfy ∧
    r_dfy ≠ Rerr Rfail ⇒
    ∃ck t' m' r_cml.
      evaluate (t with clock := t.clock + ck) env_cml es_cml = (t',r_cml) ∧ store_preserve_all t.refs t'.refs ∧
      state_rel m' l s' t' env_cml ∧ cml_state_preserved t t' ∧ exp_ress_rel m' r_dfy r_cml ∧ m ⊑ m' ∧
      is_extension t.refs m m' -/
theorem correct_map_from_rhs_exp {ffi : Type} [Nonempty ffi] (s : dafny_semanticPrimitives.state) (env_dfy : dafny_semanticPrimitives.sem_env) (rhss_dfy : List rhs_exp) (s' : dafny_semanticPrimitives.state) (r_dfy : exp_result (List value)) (t : semanticPrimitives.state ffi) (env_cml : semanticPrimitives.sem_env v) (es_cml : List ast.exp) (m : fmap Nat Nat) (l : fmap mlstring Nat) :
    evaluate_rhs_exps s env_dfy rhss_dfy = (s', r_dfy) ∧
        result_mmap from_rhs_exp rhss_dfy = Sum.inr es_cml ∧
          state_rel m l s t env_cml ∧
            env_rel env_dfy env_cml ∧
              EVERY (fun rhs => is_fresh_rhs_exp rhs) rhss_dfy ∧
                ¬r_dfy = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail →
      ∃ ck t' m' r_cml,
        evaluate { t with clock := semanticPrimitives.state.clock t + ck } env_cml es_cml = (t', r_cml) ∧
          store_preserve_all (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
            state_rel m' l s' t' env_cml ∧
              cml_state_preserved t t' ∧
                exp_ress_rel m' r_dfy r_cml ∧ SUBMAP m m' ∧ is_extension (semanticPrimitives.state.refs t) m m' := by
  hol4 ⟨s env_dfy rhss_dfy s' r_dfy t env_cml es_cml m l⟩ (Induct_on rhss_dfy
  \\ rpt strip_tac
  >- (gvs [evaluate_rhs_exps_def, result_mmap_def]
      \\ qexists_tac (0)
      \\ qexists_tac (m)
      \\ gvs [evaluate_def, cml_state_preserved_def, store_preserve_all_def, store_preserve_def, is_extension_def, SUBMAP_REFL])
  \\ (rename1 (rhs_dfy::rhss_dfy))
  \\ gvs [evaluate_rhs_exps_def]
  \\ namedCases_on (evaluate_rhs_exp s env_dfy rhs_dfy) ["s₁ r"]
  \\ gvs []
  \\ hol_have (¬r = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail) by_
       ((CCONTR_TAC
         \\ pop_assum assume_tac)
        \\ gvs [])
  \\ gvs [result_mmap_def, oneline bind_def]
  \\ namedCases_on (from_rhs_exp rhs_dfy) ["err", "e_cml"]
  \\ gvs []
  \\ namedCases_on (result_mmap from_rhs_exp rhss_dfy) ["err", "es_rest"]
  \\ gvs []
  \\ mp_tac_spec correct_from_rhs_exp [s, env_dfy, rhs_dfy, s₁, r, t, env_cml, e_cml, m, l] mp_tac
  \\ impl_tac
  \\ gvs []
  \\ disch_then (choose ck (choose t₁ (choose m₁ mp_tac)))
  \\ rpt strip_tac
  \\ reverse (namedCases_on (r) ["rhs_v", "err"])
  \\ gvs []
  >- (namedCases_on (r_cml) ["vs", "e"]
      \\ gvs []
      \\ qexists_tac (ck)
      \\ qexists_tac (t₁)
      \\ qexists_tac (m₁)
      \\ qexists_tac (semanticPrimitives.Rerr e)
      \\ simp_ [Once evaluate_cons]
      \\ gvs []
      \\ every_case_tac
      \\ gvs [])
  \\ namedCases_on (r_cml) ["vs", "e"]
  \\ gvs []
  \\ namedCases_on (vs) ["", "cml_v rest"]
  \\ gvs []
  \\ Cases_on rest
  \\ gvs []
  \\ namedCases_on (evaluate_rhs_exps s₁ env_dfy rhss_dfy) ["s₂ r"]
  \\ gvs []
  \\ hol_have (¬r = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail) by_
       ((CCONTR_TAC
         \\ pop_assum assume_tac)
        \\ gvs [])
  \\ first_x_assum (qspecl_then [s₁, env_dfy, s₂, r, t₁, env_cml, m₁, l] mp_tac)
  \\ impl_tac
  \\ gvs []
  \\ disch_then (choose ck' (choose t₂ (choose m₂ mp_tac)))
  \\ rpt strip_tac
  \\ hol_have (evaluate { t with clock := t.clock + (ck + ck') } env_cml [e_cml] = ({ t₁ with clock := t₁.clock + ck' }, semanticPrimitives.Rval [cml_v])) by_ (mp_tac_spec evaluate_add_to_clock [({ t with clock := t.clock + ck }), env_cml, [e_cml], t₁, (semanticPrimitives.Rval [cml_v]), ck'] mp_tac
   \\ gvs [Nat.add_assoc])
  \\ qexists_tac (ck + ck')
  \\ simp_ [Once evaluate_cons]
  \\ gvs []
  \\ hol_have (store_preserve_all t.refs t₂.refs) by_
       (mp_tac_spec store_preserve_all_trans [t.refs, t₁.refs, t₂.refs] mp_tac
        \\ simp_ [])
  \\ hol_have (is_extension t.refs m m₂) by_
       (mp_tac_spec is_extension_trans [t.refs, m, m₁, t₁.refs, m₂] mp_tac
        \\ imp_res_tac store_preserve_all_length
        \\ simp_ [])
  \\ hol_have (SUBMAP m m₂) by_ (imp_res_tac SUBMAP_TRANS)
  \\ reverse (namedCases_on (r) ["rhss_v", "err"])
  \\ gvs []
  \\ namedCases_on (r_cml) ["vs2", "e2"]
  \\ gvs []
  \\ qexists_tac (m₂)
  \\ gvs [cml_state_preserved_def]
  \\ irule submap_val_rel
  \\ qexists_tac (m₁)
  \\ gvs [])

/- HOL4: base_at_most base xs❲loc ↦ store_v❳ l ⇔ base_at_most base xs l -/
theorem base_at_most_lupdate {α : Type} [Nonempty α] (base : Nat) (store_v : α) (loc : Nat) (xs : List α) (l : fmap mlstring Nat) :
    base_at_most base (LUPDATE store_v loc xs) l = base_at_most base xs l := by
  hol4 ⟨⟩ (gvs [base_at_most_def])
attribute [hol_ss] base_at_most_lupdate

/- HOL4: store_preserve m base t.refs t'.refs ∧ base_at_most base t.refs l ⇒ base_at_most base t'.refs l -/
theorem store_preserve_base_at_most {β α : Type} [Nonempty β] [Nonempty α] (m : Nat → Prop) (base : Nat) (t : semanticPrimitives.state α) (t' : semanticPrimitives.state β) (l : fmap mlstring Nat) :
    store_preserve m base (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
        base_at_most base (semanticPrimitives.state.refs t) l →
      base_at_most base (semanticPrimitives.state.refs t') l := by
  hol4 ⟨⟩ (gvs [base_at_most_def, store_preserve_def])

/- HOL4: base_at_most base t_refs l ⇒ base_at_most base (t_refs ++ xs) l⟨n ↦ LENGTH t_refs⟩ -/
theorem locals_above_extend {α : Type} [Nonempty α] (base : Nat) (t_refs : List α) (l : fmap mlstring Nat) (xs : List α) (n : mlstring) :
    base_at_most base t_refs l → base_at_most base (APPEND t_refs xs) (FUPDATE l (n, LENGTH t_refs)) := by
  hol4 ⟨⟩ (gvs [base_at_most_def]
  \\ rpt strip_tac
  \\ gvs []
  \\ mp_tac_spec FRANGE_DOMSUB_SUBSET [l, n] mp_tac
  \\ simp_ [SUBSET_DEF]
  \\ rpt strip_tac
  \\ res_tac
  \\ res_tac)

/- HOL4: ∀xs vs env refs acc. LENGTH xs = LENGTH vs ⇒ pmatch_list env refs (MAP Pvar xs) vs acc = Match (ZIP (REVERSE xs,REVERSE vs) ++ acc) -/
theorem pmatch_list_MAP_Pvar (xs : List mlstring) (vs : List v) (env : «namespace».namespace mlstring mlstring (Nat × stamp)) (refs : List (store_v v)) (acc : List (mlstring × v)) :
    LENGTH xs = LENGTH vs → pmatch_list env refs (MAP Pvar xs) vs acc = Match (APPEND (ZIP (REVERSE xs, REVERSE vs)) acc) := by
  hol4 ⟨xs vs env refs acc⟩ (Induct
  \\ Cases_on vs
  \\ gvs [pmatch_def]
  \\ rewrite_tac [GSYM SNOC_APPEND]
  \\ rpt strip_tac
  \\ dep_rewrite [ZIP_SNOC]
  \\ gvs [])

/- HOL4: FLOOKUP l var = SOME loc ∧ base_at_most base t.refs l ∧ store_preserve m base t.refs❲loc ↦ store_v❳ t'.refs ⇒ store_preserve m base t.refs t'.refs -/
theorem store_preserve_lupdate_local {β α : Type} [Nonempty β] [Nonempty α] (l : fmap mlstring Nat) (var : mlstring) (loc : Nat) (base : Nat) (t : semanticPrimitives.state α) (m : Nat → Prop) (store_v : semanticPrimitives.store_v v) (t' : semanticPrimitives.state β) :
    FLOOKUP l var = some loc ∧
        base_at_most base (semanticPrimitives.state.refs t) l ∧
          store_preserve m base (LUPDATE store_v loc (semanticPrimitives.state.refs t))
            (semanticPrimitives.state.refs t') →
      store_preserve m base (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') := by
  hol4 ⟨⟩ (gvs [store_preserve_def]
  \\ rpt strip_tac
  \\ last_x_assum drule
  \\ simp_ []
  \\ (rename1 (store_lookup i _ = some v))
  \\ disch_then (qspecl_then [v] mp_tac)
  \\ impl_tac
  \\ gvs []
  \\ gvs [store_lookup_def, base_at_most_def, EL_LUPDATE]
  \\ qsuff_tac (i ≠ loc)
  \\ gvs []
  \\ (drule FINITE_MAP_LOOKUP_RANGE
      \\ disch_then assume_tac)
  \\ first_x_assum (also drule (plain disch_then assume_tac))
  \\ decide_tac)

/- HOL4: store_preserve m base t.refs❲loc ↦ store_v❳ t'.refs ∧ loc ∈ m ⇒ store_preserve m base t.refs t'.refs -/
theorem store_preserve_lupdate_array {β α : Type} [Nonempty β] [Nonempty α] (m : Nat → Prop) (base : Nat) (store_v : semanticPrimitives.store_v v) (loc : Nat) (t : semanticPrimitives.state α) (t' : semanticPrimitives.state β) :
    store_preserve m base (LUPDATE store_v loc (semanticPrimitives.state.refs t)) (semanticPrimitives.state.refs t') ∧
        IN loc m →
      store_preserve m base (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') := by
  hol4 ⟨⟩ (gvs [store_preserve_def]
  \\ rpt strip_tac
  \\ gvs [store_lookup_def, EL_LUPDATE]
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: update_array s (ArrV len loc ty) (IntV idx) val = SOME s' ⇒
  s'.clock = s.clock ∧ s'.locals = s.locals ∧ LENGTH s'.heap = LENGTH s.heap ∧ ∀loc'. loc' ≠ loc ⇒ LLOOKUP s'.heap loc' = LLOOKUP s.heap loc' -/
theorem update_array_some_eqs (s : dafny_semanticPrimitives.state) (len : Nat) (loc : Nat) (ty : type) (idx : Int) (val : value) (s' : dafny_semanticPrimitives.state) :
    update_array s (value.ArrV len loc ty) (value.IntV idx) val = some s' →
      dafny_semanticPrimitives.state.clock s' = dafny_semanticPrimitives.state.clock s ∧
        dafny_semanticPrimitives.state.locals s' = dafny_semanticPrimitives.state.locals s ∧
          LENGTH (dafny_semanticPrimitives.state.heap s') = LENGTH (dafny_semanticPrimitives.state.heap s) ∧
            ∀ (loc' : Nat),
              ¬loc' = loc →
                oEL loc' (dafny_semanticPrimitives.state.heap s') = oEL loc' (dafny_semanticPrimitives.state.heap s) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [update_array_def, LLOOKUP_LUPDATE, AllCaseEqs])

/- HOL4: update_array s arr_v idx_v rhs_v = SOME s' ⇒
  ∃len loc ty idx arr ty'.
    arr_v = ArrV len loc ty ∧ idx_v = IntV idx ∧ 0 ≤ idx ∧ LLOOKUP s.heap loc = SOME (HArr arr ty') ∧ Num idx < LENGTH arr ∧
    LLOOKUP s'.heap loc = SOME (HArr arr❲Num idx ↦ rhs_v❳ ty') -/
theorem update_array_some_llookup (s : dafny_semanticPrimitives.state) (arr_v : value) (idx_v : value) (rhs_v : value) (s' : dafny_semanticPrimitives.state) :
    update_array s arr_v idx_v rhs_v = some s' →
      ∃ len loc ty idx arr ty',
        arr_v = value.ArrV len loc ty ∧
          idx_v = value.IntV idx ∧
            int_of_num 0 ≤ idx ∧
              oEL loc (dafny_semanticPrimitives.state.heap s) = some (heap_value.HArr arr ty') ∧
                Num idx < LENGTH arr ∧
                  oEL loc (dafny_semanticPrimitives.state.heap s') =
                    some (heap_value.HArr (LUPDATE rhs_v (Num idx) arr) ty') := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [update_array_def, oneline val_to_num_def, LLOOKUP_LUPDATE, AllCaseEqs]
  \\ gvs [LLOOKUP_EQ_EL]
  \\ decide_tac)

/- HOL4: helper -/
theorem EVERY2_LUPDATE_same {α β : Type} (P : α → β → Prop) (l1 : List α) (l2 : List β) (v1 : α) (v2 : β) (n : Nat) :
    P v1 v2 ∧ LIST_REL P l1 l2 → LIST_REL P (LUPDATE v1 n l1) (LUPDATE v2 n l2) := by
  intro h
  induction l1 generalizing l2 n <;> cases l2 <;> cases n <;> simp_all [LIST_REL, LUPDATE]

/- HOL4: update_array s (ArrV arr_len loc ty) (IntV idx) v = SOME s' ∧ FLOOKUP m loc = SOME loc_cml ∧ store_lookup loc_cml t.refs = SOME (Varray varr) ∧
  LLOOKUP s'.heap loc = SOME (HArr harr❲Num idx ↦ v❳ ty') ∧ LIST_REL (val_rel m) harr varr ∧ val_rel m v v_cml ∧ state_rel m l s t env_cml ⇒
  state_rel m l s' (t with refs := t.refs❲loc_cml ↦ Varray varr❲Num idx ↦ v_cml❳❳) env_cml -/
theorem update_array_state_rel {α : Type} [Nonempty α] (s : dafny_semanticPrimitives.state) (arr_len : Nat) (loc : Nat) (ty : type) (idx : Int) (v : value) (s' : dafny_semanticPrimitives.state) (m : fmap Nat Nat) (loc_cml : Nat) (t : semanticPrimitives.state α) (varr : List semanticPrimitives.v) (harr : List value) (ty' : type) (v_cml : semanticPrimitives.v) (l : fmap mlstring Nat) (env_cml : semanticPrimitives.sem_env semanticPrimitives.v) :
    update_array s (value.ArrV arr_len loc ty) (value.IntV idx) v = some s' ∧
        FLOOKUP m loc = some loc_cml ∧
          store_lookup loc_cml (semanticPrimitives.state.refs t) = some (Varray varr) ∧
            oEL loc (dafny_semanticPrimitives.state.heap s') = some (heap_value.HArr (LUPDATE v (Num idx) harr) ty') ∧
              LIST_REL (val_rel m) harr varr ∧ val_rel m v v_cml ∧ state_rel m l s t env_cml →
      state_rel m l s'
        { t with refs := LUPDATE (Varray (LUPDATE v_cml (Num idx) varr)) loc_cml (semanticPrimitives.state.refs t) }
        env_cml := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [state_rel_def]
  \\ mp_tac_spec update_array_some_eqs [s, arr_len, loc, ty, idx, v, s'] mp_tac
  \\ gvs []
  \\ rpt strip_tac
  >- (gvs [array_rel_def]
      \\ conj_tac
      >- (rpt strip_tac
          \\ qpat_x_assum (∀ _, FRANGE m _ → _) (also drule (plain disch_then assume_tac))
          \\ gvs [store_lookup_def, EL_LUPDATE]
          \\ CASE_TAC
          \\ gvs [])
      \\ qx_gen_tac loc'
      \\ rpt strip_tac
      \\ gvs []
      \\ Cases_on (loc' = loc)
      \\ gvs []
      >- (gvs [store_lookup_def, EL_LUPDATE]
          \\ irule EVERY2_LUPDATE_same
          \\ gvs [])
      \\ first_x_assum drule
      \\ rpt strip_tac
      \\ gvs []
      \\ first_x_assum drule
      \\ rpt strip_tac
      \\ gvs []
      \\ gvs [store_lookup_def, EL_LUPDATE]
      \\ CASE_TAC
      \\ gvs [INJ_DEF, FLOOKUP_DEF])
  \\ gvs [locals_rel_def]
  \\ rpt strip_tac
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs []
  \\ gvs [store_lookup_def, EL_LUPDATE]
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: ∀s_locals var val new_locals.
    update_local_aux s_locals var val = SOME new_locals ⇒
    ALOOKUP new_locals var = SOME (SOME val) ∧ (∃ov. ALOOKUP s_locals var = SOME ov) ∧ ∀var'. var' ≠ var ⇒ ALOOKUP new_locals var' = ALOOKUP s_locals var' -/
theorem update_local_aux_some {β α : Type} [Nonempty β] [Nonempty α] (s_locals : List (α × Option β)) (var : α) (val : β) (new_locals : List (α × Option β)) :
    update_local_aux s_locals var val = some new_locals →
      ALOOKUP new_locals var = some (some val) ∧
        (∃ ov, ALOOKUP s_locals var = some ov) ∧
          ∀ (var' : α), ¬var' = var → ALOOKUP new_locals var' = ALOOKUP s_locals var' := by
  hol4 ⟨s_locals var val new_locals⟩ (Induct_on s_locals
  >- gvs [update_local_aux_def]
  \\ (qx_gen_tac h
      \\ qx_gen_tac var
      \\ qx_gen_tac val
      \\ qx_gen_tac new_locals)
  \\ namedCases_on (h) ["x w"]
  \\ rpt strip_tac
  \\ Cases_on (x = var)
  \\ gvs [update_local_aux_def, AllCaseEqs]
  \\ TRY (last_x_assum drule
          \\ rpt strip_tac
          \\ gvs [])
  \\ metis_tac [])

/- HOL4: state_rel m l s t env_cml ∧ ALOOKUP s.locals var = SOME ov ∧ is_fresh var ⇒
  ∃loc cml_v. FLOOKUP l var = SOME loc ∧ store_lookup loc t.refs = SOME (Refv cml_v) ∧ nsLookup env_cml.v (Short var) = SOME (Loc T loc) -/
theorem lookup_locals_some {α : Type} [Nonempty α] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state α) (env_cml : semanticPrimitives.sem_env v) (var : mlstring) (ov : Option value) :
    state_rel m l s t env_cml ∧ ALOOKUP (dafny_semanticPrimitives.state.locals s) var = some ov ∧ is_fresh var →
      ∃ loc cml_v,
        FLOOKUP l var = some loc ∧
          store_lookup loc (semanticPrimitives.state.refs t) = some (Refv cml_v) ∧
            «namespace».nsLookup (semanticPrimitives.sem_env.v env_cml) («namespace».Short var) = some (Loc True loc) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [state_rel_def, locals_rel_def]
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: update_local s var val = SOME s' ⇒ s'.clock = s.clock ∧ s'.heap = s.heap -/
theorem update_local_some_eqs (s : dafny_semanticPrimitives.state) (var : mlstring) (val : value) (s' : dafny_semanticPrimitives.state) :
    update_local s var val = some s' →
      dafny_semanticPrimitives.state.clock s' = dafny_semanticPrimitives.state.clock s ∧
        dafny_semanticPrimitives.state.heap s' = dafny_semanticPrimitives.state.heap s := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [update_local_def, AllCaseEqs])

/- HOL4: update_local s var val = SOME s' ⇒
  ALOOKUP s'.locals var = SOME (SOME val) ∧ (∃ov. ALOOKUP s.locals var = SOME ov) ∧ ∀var'. var' ≠ var ⇒ ALOOKUP s'.locals var' = ALOOKUP s.locals var' -/
theorem update_local_some_alookup (s : dafny_semanticPrimitives.state) (var : mlstring) (val : value) (s' : dafny_semanticPrimitives.state) :
    update_local s var val = some s' →
      ALOOKUP (dafny_semanticPrimitives.state.locals s') var = some (some val) ∧
        (∃ ov, ALOOKUP (dafny_semanticPrimitives.state.locals s) var = some ov) ∧
          ∀ (var' : mlstring),
            ¬var' = var →
              ALOOKUP (dafny_semanticPrimitives.state.locals s') var' =
                ALOOKUP (dafny_semanticPrimitives.state.locals s) var' := by
  hol4 ⟨⟩ (strip_tac
  \\ irule update_local_aux_some
  \\ gvs [update_local_def, AllCaseEqs])

/- HOL4: update_local s var new_v_dfy = SOME s' ∧ is_fresh var ∧ state_rel m l s t env_cml ∧ FLOOKUP l var = SOME loc ∧
  store_lookup loc t.refs = SOME (Refv old_v_cml) ∧ nsLookup env_cml.v (Short var) = SOME (Loc T loc) ∧ val_rel m new_v_dfy new_v_cml ⇒
  state_rel m l s' (t with refs := t.refs❲loc ↦ Refv new_v_cml❳) env_cml -/
theorem update_local_state_rel {α : Type} [Nonempty α] (s : dafny_semanticPrimitives.state) (var : mlstring) (new_v_dfy : value) (s' : dafny_semanticPrimitives.state) (m : fmap Nat Nat) (l : fmap mlstring Nat) (t : semanticPrimitives.state α) (env_cml : semanticPrimitives.sem_env v) (loc : Nat) (old_v_cml : v) (new_v_cml : v) :
    update_local s var new_v_dfy = some s' ∧
        is_fresh var ∧
          state_rel m l s t env_cml ∧
            FLOOKUP l var = some loc ∧
              store_lookup loc (semanticPrimitives.state.refs t) = some (Refv old_v_cml) ∧
                «namespace».nsLookup (semanticPrimitives.sem_env.v env_cml) («namespace».Short var) =
                    some (Loc True loc) ∧
                  val_rel m new_v_dfy new_v_cml →
      state_rel m l s' { t with refs := LUPDATE (Refv new_v_cml) loc (semanticPrimitives.state.refs t) } env_cml := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ imp_res_tac update_local_some_alookup
  \\ gvs []
  \\ gvs [state_rel_def]
  \\ imp_res_tac update_local_some_eqs
  \\ gvs []
  \\ rpt strip_tac
  >~ [(array_rel _ _ _)]
  >- (gvs [array_rel_def]
      \\ rpt strip_tac
      \\ first_x_assum drule
      \\ rpt strip_tac
      \\ gvs [store_lookup_def, EL_LUPDATE]
      \\ CASE_TAC
      \\ gvs [])
  \\ gvs [locals_rel_def]
  \\ (qx_gen_tac var')
  \\ rpt strip_tac
  \\ gvs []
  \\ Cases_on (var' ≠ var)
  \\ gvs []
  >- (first_x_assum drule
      \\ rpt strip_tac
      \\ gvs []
      \\ first_x_assum drule_all
      \\ rpt strip_tac
      \\ gvs []
      \\ gvs [store_lookup_def, EL_LUPDATE]
      \\ CASE_TAC
      >- (gvs [INJ_DEF, FLOOKUP_DEF])
      \\ gvs [])
  \\ gvs [store_lookup_def, EL_LUPDATE])

/- HOL4: store_preserve (FRANGE m) base t_refs t₁_refs ∧ store_preserve (FRANGE m₁) base t₁_refs t₂_refs ∧ is_extension t_refs m m₁ ⇒
  store_preserve (FRANGE m) base t_refs t₂_refs -/
theorem store_preserve_trans (m : fmap Nat Nat) (base : Nat) (t_refs : List (store_v v)) (t₁_refs : List (store_v v)) (m₁ : fmap Nat Nat) (t₂_refs : List (store_v v)) :
    store_preserve (FRANGE m) base t_refs t₁_refs ∧
        store_preserve (FRANGE m₁) base t₁_refs t₂_refs ∧ is_extension t_refs m m₁ →
      store_preserve (FRANGE m) base t_refs t₂_refs := by
  hol4 ⟨⟩ (simp_ [store_preserve_def, is_extension_def]
  \\ rpt strip_tac
  >- decide_tac
  \\ last_x_assum (also drule_all (plain disch_then assume_tac))
  \\ Cases_on (IN i (FRANGE m₁))
  \\ gvs []
  \\ first_x_assum drule
  \\ strip_tac
  \\ gvs [store_lookup_def])

/- HOL4: ∀s env_dfy lhss rhs_vs s' r_dfy names asss_cml cml_vs m l t env_cml base.
    assign_values s env_dfy lhss rhs_vs = (s',r_dfy) ∧ result_mmap2 assign_single lhss (MAP (Var ∘ Short) names) = INR asss_cml ∧ state_rel m l s t env_cml ∧
    env_rel env_dfy env_cml ∧ LIST_REL (val_rel m) rhs_vs cml_vs ∧ LIST_REL (λn v. nsLookup env_cml.v (Short n) = SOME v) names cml_vs ∧
    EVERY (λlhs. is_fresh_lhs_exp lhs) lhss ∧ EVERY (λn. « arr» ≠ n) names ∧ base_at_most base t.refs l ∧ r_dfy ≠ Rstop (Serr Rfail) ⇒
    ∃ck t' r_cml.
      evaluate (t with clock := t.clock + ck) env_cml [Seqs asss_cml] = (t',r_cml) ∧ store_preserve (FRANGE m) base t.refs t'.refs ∧
      state_rel m l s' t' env_cml ∧ cml_state_preserved t t' ∧ stmt_res_rel r_dfy r_cml -/
theorem evaluate_assign_values {ffi : Type} [Nonempty ffi] (s : dafny_semanticPrimitives.state) (env_dfy : dafny_semanticPrimitives.sem_env) (lhss : List lhs_exp) (rhs_vs : List value) (s' : dafny_semanticPrimitives.state) (r_dfy : stmt_result) (names : List mlstring) (asss_cml : List ast.exp) (cml_vs : List v) (m : fmap Nat Nat) (l : fmap mlstring Nat) (t : semanticPrimitives.state ffi) (env_cml : semanticPrimitives.sem_env v) (base : Nat) :
    assign_values s env_dfy lhss rhs_vs = (s', r_dfy) ∧
        result_mmap2 assign_single lhss (MAP (Ident ∘ «namespace».Short) names) = Sum.inr asss_cml ∧
          state_rel m l s t env_cml ∧
            env_rel env_dfy env_cml ∧
              LIST_REL (val_rel m) rhs_vs cml_vs ∧
                LIST_REL
                    (fun n v =>
                      «namespace».nsLookup (semanticPrimitives.sem_env.v env_cml) («namespace».Short n) = some v)
                    names cml_vs ∧
                  EVERY (fun lhs => is_fresh_lhs_exp lhs) lhss ∧
                    EVERY (fun n => ¬implode (lit " arr") = n) names ∧
                      base_at_most base (semanticPrimitives.state.refs t) l ∧
                        ¬r_dfy = stmt_result.Rstop (stop.Serr dafny_semanticPrimitives.error_result.Rfail) →
      ∃ ck t' r_cml,
        evaluate { t with clock := semanticPrimitives.state.clock t + ck } env_cml [Seqs asss_cml] = (t', r_cml) ∧
          store_preserve (FRANGE m) base (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
            state_rel m l s' t' env_cml ∧ cml_state_preserved t t' ∧ stmt_res_rel r_dfy r_cml := by
  hol4 ⟨s env_dfy lhss rhs_vs s' r_dfy names asss_cml cml_vs m l t env_cml base⟩ (Induct_on lhss
  \\ Cases_on rhs_vs
  \\ gvs [assign_values_def]
  \\ rpt strip_tac
  >- (gvs [result_mmap2_def, Seqs_def, evaluate_def, do_con_check_def, build_conv_def]
      \\ qexists_tac (0)
      \\ gvs [cml_state_preserved_def])
  \\ Cases_on cml_vs
  \\ gvs [LIST_REL]
  \\ Cases_on names
  \\ gvs [LIST_REL, result_mmap2_def, oneline bind_def]
  \\ (rename1 (result_mmap2 _ _ (MAP _ names_rest))
      \\ rename1 (nsLookup env_cml.v (Short name) = some rhs_v_cml))
  \\ (rename1 (val_rel m rhs_v _)
      \\ rename1 (LIST_REL (val_rel m) rhs_vs_rest _)
      \\ rename1 (state_rel _ _ _ t _))
  \\ namedCases_on (h) ["var", "arr idx"]
  \\ gvs [assign_single_def]
  \\ namedCases_on (result_mmap2 assign_single lhss (MAP (Ident ∘ «namespace».Short) names_rest)) ["err", "ass_rest_cml'"]
  \\ TRY (namedCases_on (from_exp arr) ["e", "cml_arr"])
  \\ TRY (namedCases_on (from_exp idx) ["e", "cml_idx"])
  \\ gvs [oneline bind_def]
  \\ gvs [assign_value_def]
  \\ gvs [Seqs_def, evaluate_def]
  >- (namedCases_on (update_local s var rhs_v) ["", "s₁"]
   \\ gvs []
   \\ imp_res_tac update_local_some_alookup
   \\ gvs []
   \\ imp_res_tac lookup_locals_some
      \\ gvs []
   \\ gvs [evaluate_def, dafny_do_app, store_assign_def, store_lookup_def, store_v_same_type_def]
   \\ (rename1 (LUPDATE (Refv rhs_v_cml) loc_cml _))
   \\ first_x_assum (qspecl_then [s₁, env_dfy, rhs_vs_rest, s', r_dfy, names_rest, ass_rest_cml', t'', m, l, ({ t with refs := LUPDATE (Refv rhs_v_cml) loc_cml t.refs }), env_cml, base] mp_tac)
   \\ impl_tac
   >- (gvs []
    \\ mp_tac_spec update_local_state_rel [s, var, rhs_v, s₁, m, l, t, env_cml, loc_cml, cml_v, rhs_v_cml] mp_tac
    \\ gvs [store_lookup_def])
   \\ gvs []
   \\ disch_then (choose ck (choose t' mp_tac))
   \\ rpt strip_tac
   \\ qexists_tac (ck)
   \\ qexists_tac (t')
   \\ qexists_tac (r_cml)
   \\ gvs [cml_state_preserved_def]
   \\ conj_tac
   >- (Cases_on env_cml
    \\ gvs [])
   \\ irule store_preserve_lupdate_local
   \\ qexists_tac (l)
   \\ qexists_tac (var)
   \\ qexists_tac (loc_cml)
   \\ gvs [])
  \\ namedCases_on (evaluate_exp s env_dfy arr) ["s₁ r"]
  \\ gvs []
  \\ hol_have (¬r = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail) by_
       ((CCONTR_TAC
         \\ pop_assum assume_tac)
        \\ gvs [])
  \\ drule_all correct_from_exp_fst
  \\ disch_then (choose ck (choose t₁ mp_tac))
  \\ rpt strip_tac
  \\ gvs []
  \\ reverse (namedCases_on (r) ["arr_v", "err"])
  \\ gvs []
  >- (qexists_tac (ck)
      \\ gvs [evaluate_def, store_preserve_all_def, store_preserve_def, store_lookup_def])
  \\ namedCases_on (evaluate_exp s₁ env_dfy idx) ["s₂ r"]
  \\ gvs []
  \\ hol_have (¬r = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail) by_
       ((CCONTR_TAC
         \\ pop_assum assume_tac)
        \\ gvs [])
  \\ namedCases_on (r_cml) ["vs", "e"]
  \\ gvs []
  \\ namedCases_on (vs) ["", "cml_v rest"]
  \\ gvs []
  \\ Cases_on rest
  \\ gvs []
  \\ mp_tac_spec correct_from_exp_fst [s₁, env_dfy, idx, s₂, r, t₁, ({ env_cml with v := «namespace».nsBind (implode (lit " arr")) cml_v env_cml.v }), cml_idx, m, l] mp_tac
  \\ hol_have (¬is_fresh (implode (lit " arr"))) by_
       (hol_have (lit "v" = [CHR 118] ∧ lit " arr" = [CHR 32, CHR 97, CHR 114, CHR 114]) by_ EVAL_TAC
        \\ gvs [is_fresh_def, isprefix_thm, explode_implode, isPREFIX]
        \\ EVAL_TAC)
  \\ impl_tac
  \\ gvs []
  >- (conj_tac
   >- (mp_tac_spec state_rel_env_push_not_fresh [m, l, s₁, t₁, env_cml, (implode (lit " arr")), cml_v] mp_tac
    \\ simp_ [])
   \\ mp_tac_spec env_rel_env_change [env_cml, ({ env_cml with v := «namespace».nsBind (implode (lit " arr")) cml_v env_cml.v }), env_dfy] mp_tac
   \\ impl_tac
   >- (conj_tac
    >- (rpt strip_tac
     \\ (rename1 (isPrefix (implode (lit "dfy_")) n))
     \\ hol_have (n ≠ implode (lit " arr")) by_ (strip_tac
      \\ gvs [isprefix_strcat, strcat_def, concat_def])
     \\ simp_ [neq_nslookup_nsbind])
    \\ conj_tac
    >- (fs [env_rel_def]
     \\ qexists_tac (clos_env)
     \\ hol_have (¬implode (lit "int_to_string") = implode (lit " arr")) by_ (EVAL_TAC
      \\ gvs [])
     \\ simp_ [neq_nslookup_nsbind])
    \\ gvs [env_rel_def, has_cons_def])
   \\ simp_ [])
  \\ disch_then (choose ck₁ (choose t₂ mp_tac))
  \\ rpt strip_tac
  \\ gvs []
  \\ reverse (namedCases_on (r) ["idx_v", "err"])
  \\ gvs []
  >- (namedCases_on (r_cml) ["vs", "e_cml"]
   \\ gvs []
   \\ hol_have (evaluate { t with clock := t.clock + (ck₁ + ck) } env_cml [cml_arr] = ({ t₁ with clock := t₁.clock + ck₁ }, semanticPrimitives.Rval [cml_v])) by_ (mp_tac_spec evaluate_add_to_clock [({ t with clock := t.clock + ck }), env_cml, [cml_arr], t₁, (semanticPrimitives.Rval [cml_v]), ck₁] mp_tac
    \\ gvs [Nat.add_comm, Nat.add_left_comm])
   \\ qexists_tac (ck₁ + ck)
   \\ hol_have (¬name = implode (lit " arr")) by_ (strip_tac
    \\ gvs [])
   \\ gvs [evaluate_def, neq_nslookup_nsbind]
   \\ gvs []
   \\ hol_have (state_rel m l s₂ t₂ env_cml) by_ (mp_tac_spec state_rel_env_pop_not_fresh [(implode (lit " arr")), m, l, s₂, t₂, cml_v, env_cml] mp_tac
    \\ simp_ [])
   \\ hol_have (store_preserve (FRANGE m) base t.refs t₂.refs) by_ (mp_tac_spec store_preserve_all_weaken [t.refs, t₂.refs, (FRANGE m), base] mp_tac
    \\ mp_tac_spec store_preserve_all_trans [t.refs, t₁.refs, t₂.refs] mp_tac
    \\ simp_ [])
   \\ gvs [cml_state_preserved_def]
   \\ every_case_tac
   \\ gvs [])
  \\ namedCases_on (r_cml) ["vs", "e"]
  \\ gvs []
  \\ namedCases_on (vs) ["", "idx_cml rest"]
  \\ gvs []
  \\ Cases_on rest
  \\ gvs []
  \\ namedCases_on (update_array s₂ arr_v idx_v rhs_v) ["", "s₃"]
  \\ gvs []
  \\ imp_res_tac update_array_some_llookup
  \\ gvs []
  \\ gvs []
  \\ qpat_x_assum (val_rel m (value.ArrV _ _ _) _) mp_tac
  \\ qpat_x_assum (val_rel m (value.IntV _) _) mp_tac
  \\ simp_ [val_rel_cases]
  \\ rpt strip_tac
  \\ gvs []
  \\ drule_all state_rel_llookup
  \\ disch_then (choose varr assume_tac)
  \\ gvs []
  \\ first_x_assum (qspecl_then [s₃, env_dfy, rhs_vs_rest, s', r_dfy, names_rest, ass_rest_cml', t'', m, l, ({ t₂ with refs := LUPDATE (Varray (LUPDATE rhs_v_cml (Num idx') cml_arr')) x t₂.refs }), env_cml, base] mp_tac)
  \\ impl_tac
  \\ gvs []
  >- (imp_res_tac state_rel_env_pop_not_fresh
      \\ mp_tac_spec update_array_state_rel [s₂, len, loc, ty, idx', rhs_v, s₃, m, x, t₂, cml_arr', arr', ty', rhs_v_cml, l, env_cml] mp_tac
      \\ gvs [base_at_most_def, store_preserve_all_def, store_preserve_def])
  \\ disch_then (choose ck₂ (choose t₃ mp_tac))
  \\ rpt strip_tac
  \\ gvs []
  \\ qexists_tac (ck + ck₁ + ck₂)
  \\ with_thm evaluate_add_to_clock rev_dxrule
  \\ gvs []
  \\ disch_then (qspecl_then [ck₁ + ck₂] assume_tac)
  \\ with_thm evaluate_add_to_clock rev_dxrule
  \\ gvs []
  \\ disch_then (qspecl_then [ck₂] assume_tac)
  \\ gvs [Nat.add_assoc]
  \\ hol_have (¬name = implode (lit " arr")) by_
       (strip_tac
        \\ gvs [])
  \\ simp_ [evaluate_def, neq_nslookup_nsbind]
  \\ gvs [cml_get_arr_data_def, cml_tup_select_def, cml_tup_case_def]
  \\ dep_rewrite [Pstuple_Tuple]
  \\ gvs []
  \\ simp_ [evaluate_def, can_pmatch_all_def, pmatch_def, pat_bindings_def, cml_tup_vname_def, num_to_str_11, dafny_do_app, neq_nslookup_nsbind]
  \\ hol_have (¬(idx' < 0)) by_ decide_tac
  \\ gvs []
  \\ hol_have (Num idx' < LENGTH cml_arr') by_
       (drule LIST_REL_LENGTH
        \\ gvs [])
  \\ gvs []
  \\ gvs [store_assign_def, store_lookup_def, store_v_same_type_def]
  \\ gvs [cml_state_preserved_def]
  \\ hol_have (¬(LENGTH cml_arr' ≤ Num idx')) by_ decide_tac
  \\ hol_have (ABS idx' = idx') by_ (gvs [ABS])
  \\ qexists_tac (t₃)
  \\ qexists_tac (r_cml)
  \\ conj_tac
  >- (Cases_on (idx' < 0)
      \\ gvs [])
  \\ gvs []
  \\ mp_tac_spec store_preserve_trans [m, base, t.refs, t₂.refs, m, t₃.refs] mp_tac
  \\ impl_tac
  >- (conj_tac
      >- (mp_tac_spec store_preserve_all_weaken [t.refs, t₂.refs, (FRANGE m), base] mp_tac
          \\ mp_tac_spec store_preserve_all_trans [t.refs, t₁.refs, t₂.refs] mp_tac
          \\ simp_ [])
      \\ conj_tac
      >- (mp_tac_spec store_preserve_lupdate_array [(FRANGE m), base, (Varray (LUPDATE rhs_v_cml (Num idx') cml_arr')), x, t₂, t₃] mp_tac
          \\ imp_res_tac FINITE_MAP_LOOKUP_RANGE
          \\ simp_ [])
      \\ simp_ [is_extension_def])
  \\ simp_ [])

/- HOL4: cml_tup_vname n ≠ « arr» -/
theorem cml_tup_vname_neq_arr (n : Nat) : ¬cml_tup_vname n = implode (lit " arr") := by
  hol4 ⟨⟩ (simp_ [cml_tup_vname_def]
  \\ Cases_on (num_to_str n)
  \\ imp_res_tac num_to_str_imp_cons
  \\ gvs [strcat_def, concat_def, implode_def, explode_def]
  \\ strip_tac
  \\ hol_have (lit " arr" = lit " " ++ [CHR 97, CHR 114, CHR 114]) by_ EVAL_TAC
  \\ gvs []
  \\ qpat_x_assum (ORD (CHR 97) ≤ 57) mp_tac
  \\ EVAL_TAC)

/- HOL4: ALL_DISTINCT (GENLIST (λn. cml_tup_vname n) len) -/
theorem all_distinct_genlist_cml_tup_vname (len : Nat) :
    ALL_DISTINCT (GENLIST (fun n => cml_tup_vname n) len) := by
  hol4 ⟨⟩ (simp_ [ALL_DISTINCT_GENLIST, cml_tup_vname_def, num_to_str_11])

/- HOL4: ∀xs. pats_bindings (MAP Pvar xs) = REVERSE xs -/
theorem pats_bindings_MAP_Pvar (xs : List mlstring) : pats_bindings (MAP Pvar xs) = REVERSE xs := by
  hol4 ⟨xs⟩ (Induct
  \\ gvs [pat_bindings_def])

/- HOL4: state_rel m l s t (env with v := nsBind «» v₀ (nsBind (loop_name lvl) v₁ env.v)) ⇒ state_rel m l s t env -/
theorem state_rel_pop_env_while {α : Type} [Nonempty α] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state α) (v₀ : v) (lvl : Nat) (v₁ : v) (env : semanticPrimitives.sem_env v) :
    state_rel m l s t
        { env with
          v :=
            «namespace».nsBind (implode []) v₀
              («namespace».nsBind (loop_name lvl) v₁ (semanticPrimitives.sem_env.v env)) } →
      state_rel m l s t env := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ irule state_rel_env_pop_not_fresh
  \\ qexists_tac (loop_name lvl)
  \\ conj_tac
  >- gvs [loop_name_def, is_fresh_def, isprefix_thm]
  \\ qexists_tac (v₁)
  \\ irule state_rel_env_pop_not_fresh
  \\ qexists_tac (implode [])
  \\ conj_tac
  >- (hol_have (lit "v" = [CHR 118]) by_ EVAL_TAC
      \\ gvs [is_fresh_def, isprefix_thm, explode_implode, isPREFIX])
  \\ qexists_tac (v₀)
  \\ gvs [])

/- HOL4: ∀s env ns e.
    evaluate s env [cml_new_refs ns e] =
    evaluate (s with refs := s.refs ++ REPLICATE (LENGTH ns) (Refv (Litv (IntLit 0)))) (env with v := add_refs_to_env env.v ns (LENGTH s.refs)) [e] -/
theorem evaluate_cml_new_refs {α : Type} [Nonempty α] (s : semanticPrimitives.state α) (env : semanticPrimitives.sem_env v) (ns : List mlstring) (e : ast.exp) :
    evaluate s env [cml_new_refs ns e] =
      evaluate
        { s with
          refs := APPEND (semanticPrimitives.state.refs s) (REPLICATE (LENGTH ns) (Refv (Litv (IntLit (int_of_num 0))))) }
        { env with v := add_refs_to_env (semanticPrimitives.sem_env.v env) ns (LENGTH (semanticPrimitives.state.refs s)) }
        [e] := by
  hol4 ⟨s env ns e⟩ (Induct_on ns
  \\ rpt strip_tac
  >- (gvs [cml_new_refs_def, add_refs_to_env_def, enumerate_from_def, semanticPrimitives.state_component_equality])
  \\ gvs [cml_new_refs_def, evaluate_def, dafny_do_app, store_alloc_def]
  \\ gvs [add_refs_to_env_cons, APPEND_ASSOC_CONS])

/- HOL4: ¬MEM x (MAP FST l) ⇒ FLOOKUP (m |++ l) x = FLOOKUP m x -/
theorem NOT_MEM_FLOOKUP_UPDATE_LIST {β α : Type} [Nonempty β] [Nonempty α] (x : α) (l : List (α × β)) (m : fmap α β) :
    ¬MEM x (MAP Prod.fst l) → FLOOKUP (FUPDATE_LIST m l) x = FLOOKUP m x := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [flookup_fupdate_list, AllCaseEqs]
  \\ disj1_tac
  \\ gvs [ALOOKUP_NONE, MAP_REVERSE])

/- HOL4: helper -/
theorem IS_SOME_EX {α : Type} (o : Option α) : IS_SOME o = ∃ x, o = some x := by cases o <;> simp [IS_SOME]

/- HOL4: helper -/
theorem MEM_enumerate_from {α : Type} [Nonempty α] (vars : List α) (off : Nat) (x : α) (i : Nat) :
    MEM (x, i) (REVERSE (enumerate_from off vars)) → ∃ n, n < LENGTH vars ∧ x = EL n vars ∧ i = off + n := by
  rw [show REVERSE (enumerate_from off vars) = (enumerate_from off vars).reverse from rfl, MEM, List.mem_reverse]
  induction vars generalizing off with
  | nil => simp [enumerate_from, MAPi]
  | cons a t ih =>
    rw [enumerate_from_cons, List.mem_cons]
    rintro (h | h)
    · injection h with h1 h2; exact ⟨0, Nat.succ_pos _, h1, h2⟩
    · obtain ⟨n, hn, e, q⟩ := ih (off + 1) h
      exact ⟨n + 1, Nat.succ_lt_succ hn, e, by omega⟩

/- HOL4: helper -/
theorem FLOOKUP_FAPPLY {α β : Type} [Nonempty β] (f : fmap α β) (x : α) (y : β) : FLOOKUP f x = some y → FAPPLY f x = y := by
  rw [Hol4Facts.FLOOKUP_DEF]; split <;> simp

/- HOL4: helper -/
theorem FLOOKUP_enumerate_cases {α : Type} [Nonempty α] (l : fmap α Nat) (vars : List α) (off : Nat) (k : α) (v : Nat) :
    FLOOKUP (FUPDATE_LIST l (enumerate_from off vars)) k = some v →
      (∃ n, n < LENGTH vars ∧ k = EL n vars ∧ v = off + n) ∨ FLOOKUP l k = some v := by
  rw [Hol4Facts.flookup_update_list_some]
  rintro (h | ⟨_, h⟩)
  · exact Or.inl (MEM_enumerate_from _ _ _ _ (Hol4Facts.ALOOKUP_MEM _ _ _ h))
  · exact Or.inr h

/- HOL4: locals_rel m l s_locals t_refs env_v ∧ ALL_DISTINCT vars ∧ (∀v. MEM v vars ⇒ ¬MEM v (MAP FST s_locals)) ⇒
  locals_rel m (l |++ enumerate_from (LENGTH t_refs) vars) (REVERSE (ZIP (vars,REPLICATE (LENGTH vars) NONE)) ++ s_locals)
    (t_refs ++ REPLICATE (LENGTH vars) (Refv init)) (add_refs_to_env env_v vars (LENGTH t_refs)) -/
theorem locals_rel_decl_uninit_vars (m : fmap Nat Nat) (l : fmap mlstring Nat) (s_locals : List (mlstring × Option value)) (t_refs : List (store_v v)) (env_v : «namespace».namespace mlstring mlstring v) (vars : List mlstring) (init : v) :
    (locals_rel m l s_locals t_refs env_v ∧
        ALL_DISTINCT vars ∧ ∀ (v : mlstring), MEM v vars → ¬MEM v (MAP Prod.fst s_locals)) →
      locals_rel m (FUPDATE_LIST l (enumerate_from (LENGTH t_refs) vars))
        (APPEND (REVERSE (ZIP (vars, REPLICATE (LENGTH vars) none))) s_locals)
        (APPEND t_refs (REPLICATE (LENGTH vars) (Refv init))) (add_refs_to_env env_v vars (LENGTH t_refs)) := by
  hol4 ⟨⟩ (gvs [locals_rel_def, ALL_DISTINCT_APPEND]
  \\ rpt strip_tac
  >- (simp_ [INJ_DEF, TO_FLOOKUP]
      \\ hol_have (∀ k i, FLOOKUP l k = some i → i < LENGTH t_refs) by_
           (rpt strip_tac
            \\ first_x_assum irule
            \\ simp_ [TO_FLOOKUP]
            \\ first_x_assum irule_at)
      \\ rpt strip_tac
      \\ gvs [IS_SOME_EX]
      \\ imp_res_tac FLOOKUP_FAPPLY
      \\ qpat_x_assum (FLOOKUP (FUPDATE_LIST _ _) x = _) assume_tac
      \\ drule FLOOKUP_enumerate_cases
      \\ strip_tac
      \\ qpat_x_assum (FLOOKUP (FUPDATE_LIST _ _) y = _) assume_tac
      \\ drule FLOOKUP_enumerate_cases
      \\ strip_tac
      \\ res_tac
      \\ gvs []
      \\ gvs [FLOOKUP_DEF]
      \\ qpat_x_assum (INJ _ _ _) mp_tac
      \\ simp_ [INJ_DEF]
      \\ strip_tac
      \\ first_x_assum irule
      \\ gvs [])
  >- (pop_mp
      \\ simp_ [TO_FLOOKUP, flookup_update_list_some]
      \\ rpt strip_tac
      \\ imp_res_tac ALOOKUP_MEM
      \\ imp_res_tac MEM_enumerate_from
      \\ gvs []
      \\ (rename1 (FLOOKUP _ _ = some i))
      \\ hol_have (IN i (FRANGE l)) by_
           (simp_ [TO_FLOOKUP]
            \\ first_x_assum irule_at)
      \\ last_x_assum drule
      \\ simp_ [])
  \\ qmatch_asmsub_abbrev_tac (ZIP (vars, nones))
  \\ hol_have (LENGTH nones = LENGTH vars) by_
       (unabbrev nones
        \\ gvs [])
  \\ hol_have (ALL_DISTINCT (MAP Prod.fst (ZIP (vars, nones)))) by_ gvs [REVERSE_ZIP, MAP_ZIP]
  \\ gvs [ALOOKUP_APPEND, AllCaseEqs]
  >- (first_x_assum drule_all
      \\ rpt strip_tac
      \\ gvs []
      \\ (rename1 (FLOOKUP _ var = _))
      \\ hol_have (MEM var (MAP Prod.fst s_locals)) by_
           ((CCONTR_TAC
             \\ pop_assum assume_tac)
            \\ gvs [ALOOKUP_NONE])
      \\ dep_rewrite [NOT_MEM_FLOOKUP_UPDATE_LIST]
      \\ gvs []
      \\ strip_tac
      >- ((CCONTR_TAC
           \\ pop_assum assume_tac)
          \\ gvs [])
      \\ gvs [store_lookup_def, EL_APPEND]
      \\ dep_rewrite [not_mem_nslookup_add_refs_to_env]
      \\ gvs []
      \\ rpt strip_tac
      \\ gvs [])
  \\ qpat_x_assum (ALOOKUP (REVERSE _) _ = _) mp_tac
  \\ dep_rewrite [alookup_distinct_reverse]
  \\ simp_ []
  \\ strip_tac
  \\ drule ALOOKUP_find_index_SOME
  \\ disch_then (choose i assume_tac)
  \\ gvs [MAP_ZIP, find_index_ALL_DISTINCT_EL_eq, flookup_update_list_some]
  \\ dep_rewrite [alookup_distinct_reverse, ALOOKUP_enumerate_from]
  \\ gvs [FST_enumerate_from, store_lookup_def, EL_APPEND, EL_REPLICATE, EL_ZIP, nsLookup_add_refs_to_env]
  \\ hol_have (i' < LENGTH vars) by_
       (qpat_x_assum (i' < _) mp_tac
        \\ simp_ [LENGTH_ZIP])
  \\ gvs [nsLookup_add_refs_to_env, EL_REPLICATE, EL_ZIP])

/- HOL4: locals_rel m l s.locals t.refs env_v ∧ ¬MEM n (MAP FST s.locals) ⇒
  locals_rel m l⟨n ↦ LENGTH t.refs⟩ ((n,NONE)::s.locals) (t.refs ++ [Refv (Litv (IntLit 0))]) (nsBind n (Loc T (LENGTH t.refs)) env_v) -/
theorem locals_rel_decl_uninit_var {α : Type} [Nonempty α] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state α) (env_v : «namespace».namespace mlstring mlstring v) (n : mlstring) :
    locals_rel m l (dafny_semanticPrimitives.state.locals s) (semanticPrimitives.state.refs t) env_v ∧
        ¬MEM n (MAP Prod.fst (dafny_semanticPrimitives.state.locals s)) →
      locals_rel m (FUPDATE l (n, LENGTH (semanticPrimitives.state.refs t)))
        ((n, none) :: dafny_semanticPrimitives.state.locals s)
        (APPEND (semanticPrimitives.state.refs t) [Refv (Litv (IntLit (int_of_num 0)))])
        («namespace».nsBind n (Loc True (LENGTH (semanticPrimitives.state.refs t))) env_v) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec locals_rel_decl_uninit_vars [m, l, dafny_semanticPrimitives.state.locals s, t.refs, env_v, [n], Litv (IntLit 0)] mp_tac
  \\ gvs [enumerate_from_def, MAPi, add_refs_to_env_def, FUPDATE_LIST_THM, REPLICATE, ZIP])

/- HOL4: ALL_DISTINCT (MAP FST outs) ⇒
  locals_rel m (mk_locals_map (MAP FST outs) (LENGTH t_refs)) (REVERSE (ZIP (MAP FST outs,REPLICATE (LENGTH outs) NONE)))
    (t_refs ++ REPLICATE (LENGTH outs) (Refv (Litv (IntLit 0)))) (add_refs_to_env env_v (MAP FST outs) (LENGTH t_refs)) -/
theorem locals_rel_mk_locals_map_outs {α : Type} [Nonempty α] (outs : List (mlstring × α)) (m : fmap Nat Nat) (t_refs : List (store_v v)) (env_v : «namespace».namespace mlstring mlstring v) :
    ALL_DISTINCT (MAP Prod.fst outs) →
      locals_rel m (mk_locals_map (MAP Prod.fst outs) (LENGTH t_refs))
        (REVERSE (ZIP (MAP Prod.fst outs, REPLICATE (LENGTH outs) none)))
        (APPEND t_refs (REPLICATE (LENGTH outs) (Refv (Litv (IntLit (int_of_num 0))))))
        (add_refs_to_env env_v (MAP Prod.fst outs) (LENGTH t_refs)) := by
  hol4 ⟨⟩ (gvs [mk_locals_map_def]
  \\ hol_have (locals_rel m FEMPTY [] t_refs env_v) by_
       (gvs [locals_rel_def, INJ_DEF, TO_FLOOKUP]
        \\ simp_ [FLOOKUP, FEMPTY])
  \\ drule locals_rel_decl_uninit_vars
  \\ gvs []
  \\ disch_then (qspecl_then [MAP Prod.fst outs, Litv (IntLit 0)] mp_tac)
  \\ gvs [MAP_MAP_o])

/- HOL4: ALL_DISTINCT (MAP FST ins) ∧ LIST_REL (val_rel m) in_vs in_vs_cml ∧ LENGTH in_vs = LENGTH ins ⇒
  locals_rel m (mk_locals_map (MAP FST ins) (LENGTH t_refs)) (REVERSE (ZIP (MAP FST ins,MAP SOME in_vs))) (t_refs ++ MAP Refv in_vs_cml)
    (add_refs_to_env env_v (MAP FST ins) (LENGTH t_refs)) -/
theorem locals_rel_mk_locals_map_ins {α : Type} [Nonempty α] (ins : List (mlstring × α)) (m : fmap Nat Nat) (in_vs : List value) (in_vs_cml : List v) (t_refs : List (store_v v)) (env_v : «namespace».namespace mlstring mlstring v) :
    ALL_DISTINCT (MAP Prod.fst ins) ∧ LIST_REL (val_rel m) in_vs in_vs_cml ∧ LENGTH in_vs = LENGTH ins →
      locals_rel m (mk_locals_map (MAP Prod.fst ins) (LENGTH t_refs)) (REVERSE (ZIP (MAP Prod.fst ins, MAP some in_vs)))
        (APPEND t_refs (MAP Refv in_vs_cml)) (add_refs_to_env env_v (MAP Prod.fst ins) (LENGTH t_refs)) := by
  hol4 ⟨⟩ (gvs [locals_rel_def]
  \\ rpt strip_tac
  \\ imp_res_tac LIST_REL_LENGTH
  >- (irule inj_mk_locals_map)
  >- (imp_res_tac FRANGE_mk_locals_map
      \\ gvs [])
  \\ qpat_x_assum (ALOOKUP _ _ = _) mp_tac
  \\ dep_rewrite [alookup_distinct_reverse]
  \\ gvs [MAP_ZIP]
  \\ rpt strip_tac
  \\ drule ALOOKUP_find_index_SOME
  \\ disch_then (choose i assume_tac)
  \\ gvs []
  \\ gvs [MAP_ZIP, find_index_ALL_DISTINCT_EL_eq, flookup_update_list_some]
  \\ dep_rewrite [FLOOKUP_mk_locals_map]
  \\ gvs []
  \\ gvs [store_lookup_def, EL_APPEND, EL_MAP, EL_ZIP]
  \\ drule nsLookup_add_refs_to_env
  \\ gvs []
  \\ disch_then drule
  \\ gvs [EL_MAP, MAP_MAP_o]
  \\ disch_then kall_tac
  \\ gvs [LIST_REL_EL_EQN])

/- HOL4: ALL_DISTINCT (MAP FST ins ++ MAP FST outs) ∧ LIST_REL (val_rel m) in_vs cml_vs ∧ LENGTH in_vs = LENGTH ins ⇒
  locals_rel m (mk_locals_map (MAP FST ins ++ MAP FST outs) (LENGTH t.refs))
    (REVERSE (ZIP (MAP FST ins,MAP SOME in_vs) ++ ZIP (MAP FST outs,REPLICATE (LENGTH outs) NONE)))
    (t.refs ++ MAP Refv cml_vs ++ REPLICATE (LENGTH outs) (Refv (Litv (IntLit 0))))
    (add_refs_to_env (add_refs_to_env env.v (MAP FST ins) (LENGTH t.refs)) (MAP FST outs) (LENGTH t.refs + LENGTH cml_vs)) -/
theorem locals_mk_locals_map_ins_outs {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (ins : List (mlstring × α)) (outs : List (mlstring × β)) (m : fmap Nat Nat) (in_vs : List value) (cml_vs : List v) (t : semanticPrimitives.state γ) (env : semanticPrimitives.sem_env v) :
    ALL_DISTINCT (APPEND (MAP Prod.fst ins) (MAP Prod.fst outs)) ∧
        LIST_REL (val_rel m) in_vs cml_vs ∧ LENGTH in_vs = LENGTH ins →
      locals_rel m
        (mk_locals_map (APPEND (MAP Prod.fst ins) (MAP Prod.fst outs)) (LENGTH (semanticPrimitives.state.refs t)))
        (REVERSE
          (APPEND (ZIP (MAP Prod.fst ins, MAP some in_vs)) (ZIP (MAP Prod.fst outs, REPLICATE (LENGTH outs) none))))
        (APPEND (APPEND (semanticPrimitives.state.refs t) (MAP Refv cml_vs))
          (REPLICATE (LENGTH outs) (Refv (Litv (IntLit (int_of_num 0))))))
        (add_refs_to_env
          (add_refs_to_env (semanticPrimitives.sem_env.v env) (MAP Prod.fst ins)
            (LENGTH (semanticPrimitives.state.refs t)))
          (MAP Prod.fst outs) (LENGTH (semanticPrimitives.state.refs t) + LENGTH cml_vs)) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [ALL_DISTINCT_APPEND]
  \\ mp_tac_spec locals_rel_mk_locals_map_ins [ins, m, in_vs, cml_vs, t.refs, env.v] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ mp_tac_spec locals_rel_decl_uninit_vars [m, (mk_locals_map (MAP Prod.fst ins) (LENGTH t.refs)), (REVERSE (ZIP (MAP Prod.fst ins, MAP some in_vs))), (APPEND t.refs (MAP Refv cml_vs)), (add_refs_to_env env.v (MAP Prod.fst ins) (LENGTH t.refs)), (MAP Prod.fst outs), Litv (IntLit 0)] mp_tac
  \\ hol_have (LENGTH cml_vs = LENGTH in_vs) by_
       (imp_res_tac LIST_REL_LENGTH
        \\ gvs [])
  \\ gvs [mk_locals_map_append, REVERSE_ZIP, MAP_ZIP])

/- HOL4: locals_rel m l s.locals t.refs env_cml ∧ m ⊑ m' ⇒ locals_rel m' l s.locals t.refs env_cml -/
theorem locals_rel_submap {α : Type} [Nonempty α] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state α) (env_cml : «namespace».namespace mlstring mlstring v) (m' : fmap Nat Nat) :
    locals_rel m l (dafny_semanticPrimitives.state.locals s) (semanticPrimitives.state.refs t) env_cml ∧ SUBMAP m m' →
      locals_rel m' l (dafny_semanticPrimitives.state.locals s) (semanticPrimitives.state.refs t) env_cml := by
  hol4 ⟨⟩ (gvs [locals_rel_def]
  \\ rpt strip_tac
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs []
  \\ rpt strip_tac
  \\ irule submap_val_rel
  \\ first_x_assum irule_at
  \\ gvs [])

/- HOL4: read_local s.locals var = SOME val ∧ state_rel m l s t env ∧ is_fresh var ⇒
  ∃val_cml. evaluate t env [cml_read_var var] = (t,Rval [val_cml]) ∧ val_rel m val val_cml -/
theorem evaluate_cml_read_var {ffi : Type} [Nonempty ffi] (s : dafny_semanticPrimitives.state) (var : mlstring) (val : value) (m : fmap Nat Nat) (l : fmap mlstring Nat) (t : semanticPrimitives.state ffi) (env : semanticPrimitives.sem_env v) :
    read_local (dafny_semanticPrimitives.state.locals s) var = some val ∧ state_rel m l s t env ∧ is_fresh var →
      ∃ val_cml, evaluate t env [cml_read_var var] = (t, semanticPrimitives.Rval [val_cml]) ∧ val_rel m val val_cml := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule_all read_local_some_imp
  \\ rpt strip_tac
  \\ gvs [evaluate_def, cml_read_var_def, dafny_do_app])

/- HOL4: ∀s vars vals m l t env.
    OPT_MMAP (read_local s.locals) vars = SOME vals ∧ state_rel m l s t env ∧ EVERY (λv. is_fresh v) vars ⇒
    ∃val_cmls. evaluate t env (REVERSE (MAP cml_read_var vars)) = (t,Rval val_cmls) ∧ LIST_REL (val_rel m) vals (REVERSE val_cmls) -/
theorem evaluate_map_cml_read_var {ffi : Type} [Nonempty ffi] (s : dafny_semanticPrimitives.state) (vars : List mlstring) (vals : List value) (m : fmap Nat Nat) (l : fmap mlstring Nat) (t : semanticPrimitives.state ffi) (env : semanticPrimitives.sem_env v) :
    OPT_MMAP (read_local (dafny_semanticPrimitives.state.locals s)) vars = some vals ∧
        state_rel m l s t env ∧ EVERY (fun v => is_fresh v) vars →
      ∃ val_cmls,
        evaluate t env (REVERSE (MAP cml_read_var vars)) = (t, semanticPrimitives.Rval val_cmls) ∧
          LIST_REL (val_rel m) vals (REVERSE val_cmls) := by
  hol4 ⟨s vars vals m l t env⟩ (Induct_on vars
  >- gvs [OPT_MMAP, evaluate_def]
  \\ rpt strip_tac
  \\ gvs [OPT_MMAP, OPTION_BIND, AllCaseEqs]
  \\ imp_res_tac read_local_some_imp
  \\ last_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs [evaluate_append, cml_read_var_def, evaluate_def, dafny_do_app, store_lookup_def])

/- HOL4: locals_rel m l s₁.locals t.refs env_cml.v ∧ array_rel m xs t.refs ∧ store_preserve (FRANGE m) (LENGTH t.refs) t.refs t₂.refs ⇒
  locals_rel m l s₁.locals t₂.refs env_cml.v -/
theorem locals_rel_array_rel_store_preserve_imp {ffi : Type} [Nonempty ffi] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s₁ : dafny_semanticPrimitives.state) (t : semanticPrimitives.state ffi) (env_cml : semanticPrimitives.sem_env v) (xs : List heap_value) (t₂ : semanticPrimitives.state ffi) :
    locals_rel m l (dafny_semanticPrimitives.state.locals s₁) (semanticPrimitives.state.refs t)
          (semanticPrimitives.sem_env.v env_cml) ∧
        array_rel m xs (semanticPrimitives.state.refs t) ∧
          store_preserve (FRANGE m) (LENGTH (semanticPrimitives.state.refs t)) (semanticPrimitives.state.refs t)
            (semanticPrimitives.state.refs t₂) →
      locals_rel m l (dafny_semanticPrimitives.state.locals s₁) (semanticPrimitives.state.refs t₂)
        (semanticPrimitives.sem_env.v env_cml) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ (drule store_preserve_length
      \\ disch_then assume_tac)
  \\ gvs [locals_rel_def, array_rel_def, store_preserve_def]
  \\ rpt strip_tac
  \\ gvs []
  >- (res_tac
      \\ decide_tac)
  \\ last_x_assum (also drule_all (plain disch_then assume_tac))
  \\ gvs []
  \\ (rename1 (store_lookup loc))
  \\ hol_have (¬ IN loc (FRANGE m)) by_
       ((CCONTR_TAC
         \\ pop_assum assume_tac)
        \\ gvs []
        \\ qpat_x_assum (∀ _, FRANGE m _ → _) (also drule (plain disch_then assume_tac))
        \\ gvs [])
  \\ gvs [store_lookup_def])

/- HOL4: state_rel m l s t env ∧ state_rel m' l' s' t' env' ∧ store_preserve (FRANGE m) (LENGTH t.refs) t.refs t'.refs ∧ m ⊑ m' ⇒
  state_rel m' l (restore_caller s' s) t' env -/
theorem state_rel_restore_caller1 {ffi : Type} [Nonempty ffi] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state ffi) (env : semanticPrimitives.sem_env v) (m' : fmap Nat Nat) (l' : fmap mlstring Nat) (s' : dafny_semanticPrimitives.state) (t' : semanticPrimitives.state ffi) (env' : semanticPrimitives.sem_env v) :
    state_rel m l s t env ∧
        state_rel m' l' s' t' env' ∧
          store_preserve (FRANGE m) (LENGTH (semanticPrimitives.state.refs t)) (semanticPrimitives.state.refs t)
              (semanticPrimitives.state.refs t') ∧
            SUBMAP m m' →
      state_rel m' l (restore_caller s' s) t' env := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [restore_caller_def, state_rel_def]
  \\ irule locals_rel_submap
  \\ first_x_assum irule_at
  \\ irule locals_rel_array_rel_store_preserve_imp
  \\ first_x_assum irule_at
  \\ simp_ [])

/- HOL4: GENLIST (λx. f (g x)) len = MAP f (GENLIST (λx. g x) len) -/
theorem GENLIST_lambda_MAP {β α : Type} [Nonempty β] [Nonempty α] (f : β → α) (g : Nat → β) (len : Nat) :
    GENLIST (fun x => f (g x)) len = MAP f (GENLIST (fun x => g x) len) := by
  hol4 ⟨⟩ (gvs [MAP_GENLIST, o_DEF])

/- HOL4: GENLIST (λn. Pvar (cml_tup_vname n)) len = MAP Pvar (GENLIST (λn. cml_tup_vname n) len) -/
theorem GENLIST_MAP_Pvar (len : Nat) :
    GENLIST (fun n => Pvar (cml_tup_vname n)) len = MAP Pvar (GENLIST (fun n => cml_tup_vname n) len) := by
  hol4 ⟨⟩ (gvs [GENLIST_lambda_MAP])

/- HOL4: ∀env vars vals t. LIST_REL (λn v. nsLookup env.v (Short n) = SOME v) vars vals ⇒ evaluate t env (MAP (Var ∘ Short) vars) = (t,Rval vals) -/
theorem evaluate_map_var_short {ffi : Type} [Nonempty ffi] (env : semanticPrimitives.sem_env v) (vars : List mlstring) (vals : List v) (t : semanticPrimitives.state ffi) :
    LIST_REL (fun n v => «namespace».nsLookup (semanticPrimitives.sem_env.v env) («namespace».Short n) = some v) vars
        vals →
      evaluate t env (MAP (Ident ∘ «namespace».Short) vars) = (t, semanticPrimitives.Rval vals) := by
  hol4 ⟨env vars vals t⟩ (Induct_on vars
  \\ Cases_on vals
  \\ gvs []
  \\ rpt strip_tac
  \\ last_x_assum drule
  \\ gvs []
  \\ simp_ [Once evaluate_cons]
  \\ gvs [evaluate_def])

/- HOL4: ∀xs st env s1 s2 vs ck.
    evaluate st env xs = (s1,Rval vs) ∧ LENGTH xs = SUC (LENGTH ns) ∧ nsLookup env.v n = SOME clos_v ∧ do_opapp [clos_v; LAST vs] = SOME (env1,Funs ns e) ⇒
    evaluate (st with clock := st.clock + ck) env [Apps (Var n) (REVERSE xs)] =
    if s1.clock + ck < LENGTH xs then (s1 with clock := 0,Rerr (Rabort Rtimeout_error))
    else evaluate (s1 with clock := s1.clock + ck − LENGTH xs) (env1 with v := nsAppend (alist_to_ns (ZIP (REVERSE ns,FRONT vs))) env1.v) [e] -/
theorem evaluate_Apps_with_clock {α ffi : Type} [Nonempty α] [Nonempty ffi] (ns : List mlstring) (n : «namespace».id mlstring mlstring) (clos_v : v) (env1 : semanticPrimitives.sem_env v) (e : ast.exp) (xs : List ast.exp) (st : semanticPrimitives.state ffi) (env : semanticPrimitives.sem_env v) (s1 : semanticPrimitives.state ffi) (s2 : α) (vs : List v) (ck : Nat) :
    evaluate st env xs = (s1, semanticPrimitives.Rval vs) ∧
        LENGTH xs = Nat.succ (LENGTH ns) ∧
          «namespace».nsLookup (semanticPrimitives.sem_env.v env) n = some clos_v ∧
            do_opapp [clos_v, LAST vs] = some (env1, Funs ns e) →
      evaluate { st with clock := semanticPrimitives.state.clock st + ck } env [Apps (Ident n) (REVERSE xs)] =
        if semanticPrimitives.state.clock s1 + ck < LENGTH xs then
          ({ s1 with clock := 0 }, semanticPrimitives.Rerr (Rabort Rtimeout_error))
        else
          evaluate { s1 with clock := semanticPrimitives.state.clock s1 + ck - LENGTH xs }
            { env1 with
              v :=
                «namespace».nsAppend («namespace».alist_to_ns (ZIP (REVERSE ns, FRONT vs)))
                  (semanticPrimitives.sem_env.v env1) }
            [e] := by
  hol4 ⟨xs st env s1 s2 vs ck⟩ (rpt strip_tac
  \\ drule evaluate_add_to_clock
  \\ gvs []
  \\ disch_then (qspecl_then [ck] assume_tac)
  \\ qpat_x_assum (evaluate st env xs = _) kall_tac
  \\ drule_all evaluate_Apps
  \\ gvs [])

/- HOL4: ∀xs ys ns. nsAppend (alist_to_ns (xs ++ ys)) ns = nsAppend (alist_to_ns xs) (nsAppend (alist_to_ns ys) ns) -/
theorem nsappend_alist_to_ns_concat {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (xs : List (α × β)) (ys : List (α × β)) (ns : «namespace».namespace γ α β) :
    «namespace».nsAppend («namespace».alist_to_ns (APPEND xs ys)) ns =
      «namespace».nsAppend («namespace».alist_to_ns xs) («namespace».nsAppend («namespace».alist_to_ns ys) ns) := by
  hol4 ⟨xs ys ns⟩ (gvs [])

/- HOL4: is_fresh n ⇒ n ≠ cml_tup_vname i -/
theorem is_fresh_cml_tup_vname_neq (n : mlstring) (i : Nat) : is_fresh n → ¬n = cml_tup_vname i := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [is_fresh_def, isprefix_thm, cml_tup_vname_def])

/- HOL4: isPrefix «dfy_» n ⇒ n ≠ cml_tup_vname i -/
theorem dfy_pfx_cml_tup_vname_neq (n : mlstring) (i : Nat) :
    isPrefix (implode (lit "dfy_")) n → ¬n = cml_tup_vname i := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [cml_tup_vname_def, isprefix_thm])

/- HOL4: is_fresh n ⇒ n ≠ cml_tup_vname i -/
theorem is_fresh_neq_cml_tup_vname (n : mlstring) (i : Nat) : is_fresh n → ¬n = cml_tup_vname i := by
  hol4 ⟨⟩ (simp_ [cml_tup_vname_def, is_fresh_def, isprefix_thm])

/- HOL4: ∀n. is_fresh n ⇒ ¬MEM n (GENLIST (λn. cml_tup_vname n) len) -/
theorem is_fresh_not_mem_genlist (len : Nat) (n : mlstring) :
    is_fresh n → ¬MEM n (GENLIST (fun n => cml_tup_vname n) len) := by
  hol4 ⟨n⟩ (rpt strip_tac
  \\ gvs [MEM_GENLIST, cml_tup_vname_def, is_fresh_def, isprefix_thm])

/- HOL4: ∀n. isPrefix «dfy_» n ⇒ ¬MEM n (GENLIST (λn. cml_tup_vname n) len) -/
theorem dfy_pfx_not_mem_genlist (len : Nat) (n : mlstring) :
    isPrefix (implode (lit "dfy_")) n → ¬MEM n (GENLIST (fun n => cml_tup_vname n) len) := by
  hol4 ⟨n⟩ (rpt strip_tac
  \\ gvs [MEM_GENLIST, cml_tup_vname_def, is_fresh_def, isprefix_thm])

/- HOL4: ∀len. ¬MEM cml_int_to_string_name (GENLIST (λn. cml_tup_vname n) len) -/
theorem int_to_string_not_mem_genlist (len : Nat) :
    ¬MEM cml_int_to_string_name (GENLIST (fun n => cml_tup_vname n) len) := by
  hol4 ⟨len⟩ (gvs [MEM_GENLIST, cml_tup_vname_def, strcat_def, concat_def])

/- HOL4: xs ≠ [] ⇒ MEM (LAST xs) xs -/
theorem MEM_LAST {α : Type} [Nonempty α] (xs : List α) : ¬xs = [] → MEM (LAST xs) xs := by
  hol4 ⟨⟩ (Induct_on xs
  \\ gvs []
  \\ Cases_on xs
  \\ gvs [])

/- HOL4: store_preserve m base xs ys ⇒ store_preserve m base xs (ys ++ zs) -/
theorem store_preserve_append {α : Type} [Nonempty α] (m : Nat → Prop) (base : Nat) (xs : List (store_v α)) (ys : List (store_v α)) (zs : List (store_v α)) :
    store_preserve m base xs ys → store_preserve m base xs (APPEND ys zs) := by
  hol4 ⟨⟩ (simp_ [store_preserve_def]
  \\ rpt strip_tac
  >- decide_tac
  \\ irule store_lookup_append
  \\ simp_ [])

/- HOL4: state_rel m l s t env ⇒ state_rel m l s (t with refs := t.refs ++ xs) env -/
theorem state_rel_refs_append {α : Type} [Nonempty α] (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state α) (env : semanticPrimitives.sem_env v) (xs : List (store_v v)) :
    state_rel m l s t env → state_rel m l s { t with refs := APPEND (semanticPrimitives.state.refs t) xs } env := by
  hol4 ⟨⟩ (simp_ [state_rel_def]
  \\ rpt strip_tac
  >- simp_ []
  >- (drule_all array_rel_append
      \\ simp_ [])
  \\ gvs [locals_rel_def]
  \\ rpt strip_tac
  >- (res_tac
      \\ decide_tac)
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ simp_ []
  \\ (rename1 (store_lookup _ _ = some (Refv cml_v)))
  \\ qexists_tac (cml_v)
  \\ conj_tac
  >- (irule store_lookup_append
      \\ simp_ [])
  \\ simp_ [])

/- HOL4: is_fresh n ⇒ n ≠ cml_int_to_string_name -/
theorem is_fresh_not_int_to_string (n : mlstring) : is_fresh n → ¬n = cml_int_to_string_name := by
  hol4 ⟨⟩ (simp_ [is_fresh_def, isprefix_thm]
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: store_preserve (FRANGE m₁) base t.refs t₁.refs ∧ is_extension t.refs m m₁ ∧ m ⊑ m₁ ⇒ store_preserve (FRANGE m) base t.refs t₁.refs -/
theorem store_preserve_is_extension {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (m₁ : fmap α Nat) (base : Nat) (t : semanticPrimitives.state β) (t₁ : semanticPrimitives.state γ) (m : fmap α Nat) :
    store_preserve (FRANGE m₁) base (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t₁) ∧
        is_extension (semanticPrimitives.state.refs t) m m₁ ∧ SUBMAP m m₁ →
      store_preserve (FRANGE m) base (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t₁) := by
  hol4 ⟨⟩ (simp_ [is_extension_def, store_preserve_def]
  \\ rpt strip_tac
  >- decide_tac
  \\ Cases_on (IN i (FRANGE m₁))
  \\ gvs []
  \\ first_x_assum (also drule (plain disch_then assume_tac))
  \\ gvs []
  \\ gvs [store_lookup_def])

/- HOL4: isPrefix «dfy_» n₁ ∧ isPrefix «v» n₂ ⇒ n₁ ≠ n₂ -/
theorem isPrefix_dfy_v_neq (n₁ : mlstring) (n₂ : mlstring) :
    isPrefix (implode (lit "dfy_")) n₁ ∧ isPrefix (implode (lit "v")) n₂ → ¬n₁ = n₂ := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [isprefix_strcat, strcat_def, concat_def])

/- HOL4: helper, `correct_from_stmt[Skip]` -/
/-- what `correct_from_stmt` says about one statement -/
def from_stmt_ok (ffi : Type) [Nonempty ffi] (s : dafny_semanticPrimitives.state) (env_dfy : dafny_semanticPrimitives.sem_env) (stmt_dfy : statement) : Prop :=
  ∀ (s' : dafny_semanticPrimitives.state) (r_dfy : stmt_result) (lvl : Nat) (t : semanticPrimitives.state ffi) (env_cml : semanticPrimitives.sem_env v) (e_cml : ast.exp) (m : fmap Nat Nat) (l : fmap mlstring Nat) (base : Nat),
    evaluate_stmt s env_dfy stmt_dfy = (s', r_dfy) ∧
        from_stmt stmt_dfy lvl = Sum.inr e_cml ∧
          state_rel m l s t env_cml ∧
            base_at_most base (semanticPrimitives.state.refs t) l ∧
              env_rel env_dfy env_cml ∧
                is_fresh_stmt stmt_dfy ∧
                  no_shadow (LIST_TO_SET (MAP Prod.fst (dafny_semanticPrimitives.state.locals s))) stmt_dfy ∧
                    no_assert_stmt stmt_dfy ∧
                      ¬r_dfy = stmt_result.Rstop (stop.Serr dafny_semanticPrimitives.error_result.Rfail) →
      ∃ ck t' m' r_cml,
        evaluate { t with clock := semanticPrimitives.state.clock t + ck } env_cml [e_cml] = (t', r_cml) ∧
          store_preserve (FRANGE m) base (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
            state_rel m' l s' t' env_cml ∧
              cml_state_preserved t t' ∧
                SUBMAP m m' ∧ is_extension (semanticPrimitives.state.refs t) m m' ∧ stmt_res_rel r_dfy r_cml

theorem correct_from_stmt_Skip {ffi : Type} [Nonempty ffi] (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) :
    from_stmt_ok ffi st env (statement.Skip) := by
  hol4 ⟨⟩ (unfold from_stmt_ok
  \\ rpt strip_tac
  \\ gvs [evaluate_stmt_def, from_stmt_def, evaluate_def, do_con_check_def, build_conv_def]
  \\ qexists_tac (0)
  \\ qexists_tac (m)
  \\ rewrite_tac [clock_add_zero]
  \\ gvs [store_preserve_same, is_extension_same, cml_state_preserved_refl])

/- HOL4: helper, `correct_from_stmt[Assert]` -/
theorem correct_from_stmt_Assert {ffi : Type} [Nonempty ffi] (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (e : dafny_ast.exp) :
    from_stmt_ok ffi st env (statement.Assert e) := by
  hol4 ⟨⟩ (unfold from_stmt_ok
  \\ rpt strip_tac
  \\ gvs [no_assert_stmt_def])

/- HOL4: helper, `correct_from_stmt[Then]` -/
theorem correct_from_stmt_Then {ffi : Type} [Nonempty ffi] (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (stmt₁ stmt₂ : statement) :
    (∀ (st₁ : dafny_semanticPrimitives.state) (v1 : stmt_result), evaluate_stmt st env stmt₁ = (st₁, v1) ∧ v1 = stmt_result.Rcont → from_stmt_ok ffi st₁ env stmt₂) →
    from_stmt_ok ffi st env stmt₁ →
    from_stmt_ok ffi st env (statement.Then stmt₁ stmt₂) := by
  hol4 ⟨⟩ (unfold from_stmt_ok
  \\ rpt strip_tac
  \\ gvs [evaluate_stmt_def, from_stmt_def, oneline bind_def, AllCaseEqs, no_assert_stmt_def, is_fresh_stmt_def, no_shadow_def]
  >- (qpat_x_assum (∀ _ _ _ _ _ _ _, from_stmt stmt₁ _ = _ ∧ _ → _) (qspecl_then [lvl, t, env_cml, x, m, l, base] mp_tac)
      \\ impl_tac
      >- (gvs [])
      \\ strip_tac
      \\ (rename1 (evaluate_stmt st env stmt₁ = (s₁, _)))
      \\ (namedCases_on r_cml ["vs", "err"])
      \\ gvs [stmt_res_rel_simp]
      \\ mp_tac_spec no_shadow_evaluate_stmt [st, stmt₂, env, stmt₁, s₁, stmt_result.Rcont] mp_tac
      \\ impl_tac
      >- (gvs [])
      \\ strip_tac
      \\ drule_all store_preserve_base_at_most
      \\ strip_tac
      \\ qpat_x_assum (∀ _ _ _ _ _ _ _, from_stmt stmt₂ _ = _ ∧ _ → _) (qspecl_then [lvl, t', env_cml, x', m', l, base] mp_tac)
      \\ impl_tac
      >- (gvs [])
      \\ strip_tac
      \\ (rename1 (evaluate _ env_cml [x'] = (t₂, r₂)))
      \\ rev_drule evaluate_add_to_clock
      \\ gvs []
      \\ disch_then (qspecl_then [ck'] assume_tac)
      \\ qexists_tac (ck + ck')
      \\ simp_ [evaluate_def, GSYM Nat.add_assoc]
      \\ gvs [nsOptBind_none_simp]
      \\ qexists_tac (t₂)
      \\ qexists_tac (m'')
      \\ qexists_tac (r₂)
      \\ imp_res_tac store_preserve_length
      \\ drule_all is_extension_trans
      \\ drule_all store_preserve_trans
      \\ drule_all SUBMAP_TRANS
      \\ rpt strip_tac
      \\ gvs [cml_state_preserved_def])
  \\ qpat_x_assum (∀ _ _ _ _ _ _ _, from_stmt stmt₁ _ = _ ∧ _ → _) (qspecl_then [lvl, t, env_cml, x, m, l, base] mp_tac)
  \\ impl_tac
  >- (gvs [])
  \\ strip_tac
  \\ qexists_tac (ck)
  \\ (namedCases_on r_cml ["vs", "err"])
  \\ gvs [evaluate_def, stmt_res_rel_simp])

/- HOL4: helper, `correct_from_stmt[If]` -/
theorem correct_from_stmt_If {ffi : Type} [Nonempty ffi] (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (tst : dafny_ast.exp) (thn els : statement) :
    (∀ (st₁ : dafny_semanticPrimitives.state) (v1 : exp_result value) (tst' : value) (branch : statement), evaluate_exp st env tst = (st₁, v1) ∧ v1 = exp_result.Rval tst' ∧ dafny_semanticPrimitives.do_cond tst' thn els = some branch → from_stmt_ok ffi st₁ env branch) →
    from_stmt_ok ffi st env (statement.If tst thn els) := by
  hol4 ⟨⟩ (unfold from_stmt_ok
  \\ rpt strip_tac
  \\ gvs [evaluate_stmt_def, from_stmt_def, oneline bind_def, AllCaseEqs, no_assert_stmt_def, is_fresh_stmt_def, no_shadow_def]
  >- ((rename1 (do_cond dfy_v thn els = some branch))
      \\ mp_tac_spec correct_from_exp_fst [st, env, tst, st₁, exp_result.Rval dfy_v, t, env_cml, x, m, l] mp_tac
      \\ impl_tac
      >- (gvs [])
      \\ strip_tac
      \\ (namedCases_on dfy_v ["i", "b", "s", "len loc ty"])
      \\ gvs [do_cond_def, exp_res_rel_rval, val_rel_BoolV]
      \\ (namedCases_on r_cml ["vs", "er"])
      \\ gvs []
      \\ (namedCases_on vs ["", "w rest"])
      \\ gvs []
      \\ (namedCases_on rest ["", "z zs"])
      \\ gvs [val_rel_BoolV]
      \\ mp_tac_spec no_shadow_evaluate_exp [st, (if b then thn else els), env, tst, st₁, exp_result.Rval (value.BoolV b)] mp_tac
      \\ impl_tac
      >- (Cases_on b
          \\ gvs [])
      \\ strip_tac
      \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, FRANGE m, base] mp_tac
      \\ impl_tac
      >- (gvs [])
      \\ strip_tac
      \\ drule_all store_preserve_base_at_most
      \\ strip_tac
      \\ first_x_assum (qspecl_then [lvl, t', env_cml, (if b then x' else x''), m, l, base] mp_tac)
      \\ impl_tac
      >- (Cases_on b
          \\ gvs [])
      \\ strip_tac
      \\ rev_drule evaluate_add_to_clock
      \\ gvs []
      \\ disch_then (qspecl_then [ck'] assume_tac)
      \\ qexists_tac (ck + ck')
      \\ simp_ [evaluate_def, GSYM Nat.add_assoc]
      \\ gvs [semanticPrimitives.do_if_def, semanticPrimitives.Boolv_def]
      \\ mp_tac_spec store_preserve_trans [m, base, t.refs, t'.refs, m, t''.refs] mp_tac
      \\ impl_tac
      >- (simp_ [is_extension_same]
          \\ irule store_preserve_all_weaken
          \\ simp_ [])
      \\ strip_tac
      \\ mp_tac_spec is_extension_weaken [t'.refs, m, m', t.refs] mp_tac
      \\ impl_tac
      >- (imp_res_tac store_preserve_all_length
          \\ simp_ [])
      \\ strip_tac
      \\ Cases_on b
      \\ gvs [cml_state_preserved_def]
      \\ qexists_tac (m')
      \\ gvs [])
  \\ mp_tac_spec correct_from_exp_fst [st, env, tst, st₁, exp_result.Rerr err, t, env_cml, x, m, l] mp_tac
  \\ impl_tac
  >- (gvs [])
  \\ strip_tac
  \\ (namedCases_on r_cml ["vs", "er"])
  \\ gvs []
  \\ qexists_tac (ck)
  \\ simp_ [evaluate_def]
  \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, FRANGE m, base] mp_tac
  \\ impl_tac
  >- (gvs [])
  \\ strip_tac
  \\ conj_tac
  >- (simp_ [])
  \\ qexists_tac (m)
  \\ (Cases_on err)
  \\ (Cases_on er)
  \\ gvs [is_extension_same])

/- HOL4: helper, `correct_from_stmt[Dec]` -/
theorem correct_from_stmt_Dec {ffi : Type} [Nonempty ffi] (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) («local» : mlstring × type) (scope : statement) :
    from_stmt_ok ffi (dafny_semanticPrimitives.declare_local st (Prod.fst «local»)) env scope →
    from_stmt_ok ffi st env (statement.Dec «local» scope) := by
  hol4 ⟨⟩ (unfold from_stmt_ok
  \\ rpt strip_tac
  \\ (namedCases_on «local» ["n ty"])
  \\ gvs [evaluate_stmt_def, from_stmt_def, oneline bind_def, AllCaseEqs, no_assert_stmt_def, is_fresh_stmt_def, no_shadow_def, declare_local_def, pop_locals_def, safe_drop_def]
  \\ drule evaluate_stmt_locals
  \\ strip_tac
  \\ (namedCases_on (dafny_semanticPrimitives.state.locals st₁) ["", "hd tl"])
  \\ gvs []
  \\ (namedCases_on hd ["n' nv"])
  \\ gvs []
  \\ first_x_assum (qspecl_then [lvl, { t with refs := APPEND t.refs [Refv (Litv (IntLit (int_of_num 0)))] }, { env_cml with v := «namespace».nsBind n' (Loc True (LENGTH t.refs)) env_cml.v }, x, m, FUPDATE l (n', LENGTH t.refs), base] mp_tac)
  \\ impl_tac
  >- (qpat_x_assum (state_rel m l _ t env_cml) mp_tac
      \\ rewrite_tac [state_rel_def]
      \\ strip_tac
      \\ mp_tac_spec array_rel_append [m, st.heap, t.refs, [Refv (Litv (IntLit (int_of_num 0)))]] mp_tac
      \\ impl_tac
      >- (gvs [])
      \\ strip_tac
      \\ mp_tac_spec locals_rel_decl_uninit_var [m, l, st, t, env_cml.v, n'] mp_tac
      \\ impl_tac
      >- (gvs [])
      \\ strip_tac
      \\ conj_tac
      >- (simp_ [])
      \\ conj_tac
      >- (rewrite_tac [state_rel_def]
          \\ gvs [])
      \\ conj_tac
      >- (irule locals_above_extend
          \\ qpat_x_assum (base_at_most _ _ _) mp_tac
          \\ gvs [base_at_most_def])
      \\ irule env_rel_env_change
      \\ qexists_tac (env_cml)
      \\ drule is_fresh_not_int_to_string
      \\ strip_tac
      \\ conj_tac
      >- (rpt strip_tac
          \\ hol_have (n ≠ n') by_ (rpt strip_tac
                                    \\ gvs [is_fresh_def]
                                    \\ imp_res_tac isPrefix_dfy_v_neq
                                    \\ gvs [])
          \\ simp_ [nsLookup_nsBind_neq])
      \\ conj_tac
      >- (hol_have (n' ≠ implode (lit "int_to_string")) by_ (gvs [cml_int_to_string_name_def])
          \\ simp_ [nsLookup_nsBind_neq]
          \\ qpat_x_assum (env_rel env env_cml) mp_tac
          \\ rewrite_tac [env_rel_def]
          \\ strip_tac
          \\ metis_tac [])
      \\ qpat_x_assum (env_rel env env_cml) mp_tac
      \\ simp_ [env_rel_def])
  \\ strip_tac
  \\ qexists_tac (ck)
  \\ gvs [cml_new_refs_def, evaluate_def, dafny_do_app, semanticPrimitives.store_alloc_def, nsOptBind_some_simp, cml_state_preserved_def]
  \\ drule store_preserve_decat
  \\ drule is_extension_decat
  \\ rpt strip_tac
  >- (simp_ [])
  \\ qexists_tac (m')
  \\ gvs [state_rel_def, locals_rel_def]
  \\ conj_tac
  >- (rpt strip_tac
      \\ qpat_x_assum (∀ _, FRANGE l _ → _) drule
      \\ decide_tac)
  \\ rpt strip_tac
  \\ hol_have (n' ≠ var) by_ (rpt strip_tac
                              \\ gvs [GSYM ALOOKUP_NONE])
  \\ qpat_x_assum (∀ _ _, ALOOKUP st.locals _ = _ ∧ _ → _) kall_tac
  \\ first_x_assum (qspecl_then [var, dfy_ov] mp_tac)
  \\ gvs [nsLookup_nsBind_neq])

/- HOL4: helper -/
theorem evaluate_Stuple_reverse_Rerr {ffi : Type} [Nonempty ffi] (s s' : semanticPrimitives.state ffi) (env : semanticPrimitives.sem_env v) (es : List ast.exp) (err : semanticPrimitives.error_result v) :
    evaluate s env es = (s', semanticPrimitives.Rerr err) → evaluate s env [Stuple es.reverse] = (s', semanticPrimitives.Rerr err) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ (namedCases_on es ["", "h es"])
  >- (gvs [evaluate_def])
  \\ (namedCases_on es ["", "h' es"])
  >- (gvs [Stuple_def])
  \\ simp_ [Stuple_Tuple, evaluate_def]
  \\ gvs [do_con_check_def, build_conv_def])

/- HOL4: helper -/
theorem evaluate_par_match {ffi : Type} [Nonempty ffi] (s s' : semanticPrimitives.state ffi) (env : semanticPrimitives.sem_env v) (es : List ast.exp) (vs : List v) (names : List mlstring) (e : ast.exp) :
    evaluate s env es = (s', semanticPrimitives.Rval vs) ∧ names.length = es.length ∧ ALL_DISTINCT names →
      evaluate s env [ast.Mat (Stuple es.reverse) [(Pstuple (List.map Pvar names).reverse, e)]] =
        evaluate s' { env with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP (names, vs))) env.v } [e] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have (vs.length = es.length) by_
       (imp_res_tac evaluate_length
        \\ gvs [])
  \\ (Cases_on (es.length = 1))
  >- (gvs [LENGTH_EQ_1, Stuple_def, Pstuple_def, evaluate_def, can_pmatch_all_def, pmatch_def, pat_bindings_def])
  \\ hol_have (¬names.length = 1 ∧ ¬vs.length = 1) by_ (gvs [])
  \\ simp_ [Stuple_Tuple, Pstuple_Tuple, evaluate_def]
  \\ gvs [do_con_check_def, build_conv_def, can_pmatch_all_def, pmatch_def, pat_bindings_def, GSYM List.map_reverse, pats_bindings_MAP_Pvar, pmatch_list_MAP_Pvar])

/- HOL4: helper, `correct_from_stmt[Assign]` -/
theorem correct_from_stmt_Assign {ffi : Type} [Nonempty ffi] (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (ass : List (lhs_exp × rhs_exp)) :
    from_stmt_ok ffi st env (statement.Assign ass) := by
  hol4 ⟨⟩ (unfold from_stmt_ok
  \\ rpt strip_tac
  \\ gvs [evaluate_stmt_def]
  \\ qabbrev_tac rhss = (MAP Prod.snd ass)
  \\ qabbrev_tac lhss = (MAP Prod.fst ass)
  \\ namedCases_on (evaluate_rhs_exps st env rhss) ["s₁ r"]
  \\ gvs []
  \\ gvs [from_stmt_def, par_assign_def, oneline bind_def, AllCaseEqs, no_assert_stmt_def, is_fresh_stmt_def, no_shadow_def]
  \\ imp_res_tac result_mmap_len
  \\ gvs []
  >- (mp_tac_spec correct_map_from_rhs_exp [st, env, MAP Prod.snd ass, s₁, exp_result.Rval in_vs, t, env_cml, x, m, l] mp_tac
    \\ (impl_tac
      >- (gvs [is_fresh_rhs_exp]))
    \\ strip_tac
    \\ (namedCases_on r_cml ["vs", "er"])
    \\ gvs [exp_ress_rel_def]
    \\ qabbrev_tac names = (GENLIST (fun n => cml_tup_vname n) x.length)
    \\ qabbrev_tac env1 = ({ env_cml with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP (names, vs))) env_cml.v })
    \\ hol_have (names.length = x.length ∧ ALL_DISTINCT names ∧ EVERY (fun n => ¬implode (lit " arr") = n) names) by_ (unabbrev names
      \\ simp_ [all_distinct_genlist_cml_tup_vname, EVERY_GENLIST]
      \\ metis_tac [cml_tup_vname_neq_arr])
    \\ hol_have (vs.length = x.length) by_ (imp_res_tac evaluate_length
      \\ gvs [])
    \\ hol_have ((∀ n, isPrefix (implode (lit "dfy_")) n ∨ is_fresh n → ¬MEM n names) ∧ ¬MEM cml_int_to_string_name names) by_ (unabbrev names
      \\ conj_tac
      >- (rpt strip_tac
        >- (gvs [MEM_GENLIST]
          \\ metis_tac [dfy_pfx_cml_tup_vname_neq])
        \\ irule is_fresh_not_mem_genlist
        \\ simp_ [])
      \\ metis_tac [int_to_string_not_mem_genlist])
    \\ hol_have (∀ n, ¬MEM n names → «namespace».nsLookup env1.v («namespace».Short n) = «namespace».nsLookup env_cml.v («namespace».Short n)) by_ (rpt strip_tac
      \\ unabbrev env1
      \\ simp_ []
      \\ irule not_mem_nslookup_nsappend_alist
      \\ gvs [MAP_ZIP])
    \\ hol_have (env_rel env env1) by_ (irule env_rel_env_change
      \\ qexists_tac (env_cml)
      \\ conj_tac
      >- (metis_tac [])
      \\ hol_have («namespace».nsLookup env1.v («namespace».Short (implode (lit "int_to_string"))) = «namespace».nsLookup env_cml.v («namespace».Short (implode (lit "int_to_string"))) ∧ env1.c = env_cml.c) by_ (gvs [cml_int_to_string_name_def]
        \\ unabbrev env1
        \\ simp_ [])
      \\ qpat_x_assum (env_rel env env_cml) mp_tac
      \\ simp_ [env_rel_def])
    \\ hol_have (state_rel m' l s₁ t' env1) by_ (irule state_rel_env_change
      \\ qexists_tac (env_cml)
      \\ simp_ []
      \\ metis_tac [])
    \\ hol_have (base_at_most base t'.refs l) by_ (gvs [base_at_most_def, store_preserve_all_def, store_preserve_def])
    \\ mp_tac_spec evaluate_assign_values [s₁, env, MAP Prod.fst ass, in_vs, s', r_dfy, names, x', vs, m', l, t', env1, base] mp_tac
    \\ (impl_tac
      >- (gvs [is_fresh_lhs_exp]
        \\ unabbrev env1
        \\ simp_ []
        \\ irule LIST_REL_nsLookup_nsAppend
        \\ gvs []))
    \\ strip_tac
    \\ mp_tac_spec evaluate_add_to_clock [{ t with clock := t.clock + ck }, env_cml, x, t', semanticPrimitives.Rval vs, ck'] mp_tac
    \\ (impl_tac
      >- (simp_ []))
    \\ strip_tac
    \\ mp_tac_spec evaluate_par_match [{ t with clock := t.clock + ck + ck' }, { t' with clock := t'.clock + ck' }, env_cml, x, vs, names, Seqs x']  mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, FRANGE m, base] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec store_preserve_trans [m, base, t.refs, t'.refs, m', t''.refs] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ qexists_tac (ck + ck')
    \\ qexists_tac (t'')
    \\ qexists_tac (m')
    \\ qexists_tac (r_cml)
    \\ gvs [cml_state_preserved_def]
    \\ conj_tac
    >- (gvs [Nat.add_assoc])
    \\ mp_tac_spec state_rel_env_change [{ env_cml with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP (GENLIST (fun n => cml_tup_vname n) ass.length, vs))) env_cml.v }, env_cml, m', l, s', t''] mp_tac
    \\ (impl_tac
      >- (conj_tac
        >- (rpt strip_tac
          \\ hol_have (¬MEM n (GENLIST (fun n => cml_tup_vname n) ass.length)) by_ (irule is_fresh_not_mem_genlist
            \\ simp_ [])
          \\ irule not_mem_nslookup_nsappend_alist
          \\ gvs [MAP_ZIP])
        \\ gvs []))
    \\ simp_ [])
  >- (mp_tac_spec correct_map_from_rhs_exp [st, env, MAP Prod.snd ass, s₁, exp_result.Rerr err, t, env_cml, x, m, l] mp_tac
    \\ (impl_tac
      >- (gvs [is_fresh_rhs_exp]))
    \\ strip_tac
    \\ (namedCases_on r_cml ["vs", "er"])
    \\ gvs [exp_ress_rel_def]
    \\ qexists_tac (ck)
    \\ qexists_tac (t')
    \\ qexists_tac (m')
    \\ qexists_tac (semanticPrimitives.Rerr er)
    \\ hol_have (evaluate { t with clock := t.clock + ck } env_cml [Stuple x.reverse] = (t', semanticPrimitives.Rerr er)) by_ (irule evaluate_Stuple_reverse_Rerr
      \\ gvs [])
    \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, FRANGE m, base] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ gvs [evaluate_def, stmt_res_rel_def]
    \\ every_case_tac
    \\ gvs []))

/- HOL4: helper, `correct_from_stmt[While]` -/
theorem correct_from_stmt_While {ffi : Type} [Nonempty ffi] (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (grd : dafny_ast.exp) (invs decrs mods : List dafny_ast.exp) (body : statement) :
    (∀ (st₁ : dafny_semanticPrimitives.state) (v2 : exp_result value) (guard_v : value) (st₂ : dafny_semanticPrimitives.state) (v1 : stmt_result),
        ¬dafny_semanticPrimitives.state.clock st = 0 ∧ evaluate_exp (dafny_evaluate.dec_clock st) env grd = (st₁, v2) ∧ v2 = exp_result.Rval guard_v ∧ ¬guard_v = value.BoolV False ∧ guard_v = value.BoolV True ∧ evaluate_stmt st₁ env body = (st₂, v1) ∧ v1 = stmt_result.Rcont →
          from_stmt_ok ffi st₂ env (dafny_evaluate.STOP (statement.While grd invs decrs mods body))) →
    (∀ (st₁ : dafny_semanticPrimitives.state) (v2 : exp_result value) (guard_v : value),
        ¬dafny_semanticPrimitives.state.clock st = 0 ∧ evaluate_exp (dafny_evaluate.dec_clock st) env grd = (st₁, v2) ∧ v2 = exp_result.Rval guard_v ∧ ¬guard_v = value.BoolV False ∧ guard_v = value.BoolV True →
          from_stmt_ok ffi st₁ env body) →
    from_stmt_ok ffi st env (statement.While grd invs decrs mods body) := by
  hol4 ⟨⟩ (unfold from_stmt_ok
  \\ rpt strip_tac
  \\ gvs [evaluate_stmt_def, from_stmt_def, oneline bind_def, AllCaseEqs, no_assert_stmt_def, is_fresh_stmt_def, no_shadow_def]
  >- (hol_have (t.clock = 0) by_ (gvs [state_rel_def])
      \\ qexists_tac (0)
      \\ gvs [clock_add_zero, evaluate_def, cml_fapp_def, cml_apps_def, Apps_def, mk_id_def, do_con_check_def, build_conv_def, build_rec_env_def, do_opapp_def, semanticPrimitives.find_recfun_def]
      \\ qexists_tac (m)
      \\ qpat_x_assum (state_rel m l _ t env_cml) mp_tac
      \\ gvs [state_rel_def, cml_state_preserved_def, is_extension_same])
  \\ hol_have (∃ a b c d, lit "dfy_" = CHR 100 :: a ∧ lit "v" = CHR 118 :: b ∧ lit "int_to_string" = CHR 105 :: c ∧ lit " w" = CHR 32 :: d) by_
       (qexists_tac (TL (lit "dfy_"))
        \\ qexists_tac (TL (lit "v"))
        \\ qexists_tac (TL (lit "int_to_string"))
        \\ qexists_tac (TL (lit " w"))
        \\ EVAL_TAC)
  \\ (rpt strip_tac)
  \\ hol_have (CHR 100 ≠ CHR 32 ∧ CHR 118 ≠ CHR 32 ∧ CHR 105 ≠ CHR 32) by_ (EVAL_TAC)
  \\ hol_have (∀ n, isPrefix (implode (lit "dfy_")) n ∨ is_fresh n ∨ n = implode (lit "int_to_string") → n ≠ implode [] ∧ n ≠ loop_name lvl) by_
       (rpt strip_tac
        \\ gvs [is_fresh_def, isprefix_thm, loop_name_def, strcat_def, concat_def, implode_def, isPREFIX])
  \\ qabbrev_tac env1 = ({ env_cml with v := «namespace».nsBind (implode []) (Conv none []) («namespace».nsBind (loop_name lvl) (Recclosure env_cml [(loop_name lvl, implode [], ast.If x (ast.Let none x' (dafny_to_cakeml.cml_fapp [] (loop_name lvl) [Con none []])) (Con none []))] (loop_name lvl)) env_cml.v) })
  \\ hol_have (env_rel env env1) by_
       (irule env_rel_env_change
        \\ qexists_tac (env_cml)
        \\ unabbrev env1
        \\ conj_tac
        >- (rpt strip_tac
            \\ hol_have (n ≠ implode [] ∧ n ≠ loop_name lvl) by_ (metis_tac [])
            \\ simp_ [nsLookup_nsBind_neq])
        \\ hol_have (implode (lit "int_to_string") ≠ implode [] ∧ implode (lit "int_to_string") ≠ loop_name lvl) by_ (metis_tac [])
        \\ qpat_x_assum (env_rel env env_cml) mp_tac
        \\ simp_ [env_rel_def, nsLookup_nsBind_neq])
  \\ hol_have (state_rel m l (dafny_evaluate.dec_clock st) (evaluate.dec_clock t) env1) by_
       (qpat_x_assum (state_rel m l st t env_cml) mp_tac
        \\ simp_ [state_rel_def, dafny_evaluate.dec_clock_def, evaluate.dec_clock_def]
        \\ strip_tac
        \\ conj_tac
        >- (gvs [])
        \\ conj_tac
        >- (gvs [array_rel_def])
        \\ irule locals_rel_env_change
        \\ qexists_tac (env_cml.v)
        \\ unabbrev env1
        \\ conj_tac
        >- (rpt strip_tac
            \\ hol_have (n ≠ implode [] ∧ n ≠ loop_name lvl) by_ (metis_tac [])
            \\ simp_ [nsLookup_nsBind_neq])
        \\ simp_ [])
  \\ hol_have (t.clock ≠ 0) by_ (gvs [state_rel_def])
  >- (mp_tac_spec correct_from_exp_fst [dafny_evaluate.dec_clock st, env, grd, st₁, exp_result.Rval (value.BoolV False), evaluate.dec_clock t, env1, x, m, l] mp_tac
      \\ impl_tac
      >- (gvs [])
      \\ strip_tac
      \\ (namedCases_on r_cml ["vs", "er"])
      \\ gvs []
      \\ (namedCases_on vs ["", "w rest"])
      \\ gvs []
      \\ (namedCases_on rest ["", "z zs"])
      \\ gvs [val_rel_BoolV]
      \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, FRANGE m, base] mp_tac
      \\ (impl_tac
          >- (gvs [store_preserve_all_def, evaluate.dec_clock_def]))
      \\ strip_tac
      \\ mp_tac_spec state_rel_pop_env_while [m, l, st₁, t', Conv none [], lvl, Recclosure env_cml [(loop_name lvl, implode [], ast.If x (ast.Let none x' (dafny_to_cakeml.cml_fapp [] (loop_name lvl) [Con none []])) (Con none []))] (loop_name lvl), env_cml] mp_tac
      \\ (impl_tac
          >- (unabbrev env1
              \\ simp_ []))
      \\ strip_tac
      \\ qexists_tac (ck)
      \\ hol_have (t.clock + ck ≠ 0 ∧ t.clock + ck - 1 = (evaluate.dec_clock t).clock + ck) by_
           (gvs [evaluate.dec_clock_def]
            \\ decide_tac)
      \\ unabbrev env1
      \\ gvs [evaluate_def, cml_fapp_def, cml_apps_def, Apps_def, mk_id_def, do_con_check_def, build_conv_def, build_rec_env_def, do_opapp_def, semanticPrimitives.find_recfun_def, evaluate.dec_clock_def, semanticPrimitives.do_if_def, semanticPrimitives.Boolv_def]
      \\ qexists_tac (m)
      \\ gvs [cml_state_preserved_def, is_extension_same])
  >- (mp_tac_spec correct_from_exp_fst [dafny_evaluate.dec_clock st, env, grd, st₁, exp_result.Rval (value.BoolV True), evaluate.dec_clock t, env1, x, m, l] mp_tac
   \\ impl_tac
   >- (gvs [])
   \\ strip_tac
   \\ (namedCases_on r_cml ["vs", "er"])
   \\ gvs []
   \\ (namedCases_on vs ["", "w rest"])
   \\ gvs []
   \\ (namedCases_on rest ["", "z zs"])
   \\ gvs [val_rel_BoolV]
   \\ mp_tac_spec no_shadow_evaluate_exp [dafny_evaluate.dec_clock st, body, env, grd, st₁, exp_result.Rval (value.BoolV True)] mp_tac
   \\ (impl_tac
    >- (gvs [dafny_evaluate.dec_clock_def]))
   \\ strip_tac
   \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, FRANGE m, base] mp_tac
   \\ (impl_tac
    >- (gvs [evaluate.dec_clock_def]))
   \\ strip_tac
   \\ drule_all store_preserve_base_at_most
   \\ strip_tac
   \\ qpat_x_assum (∀ _ _ _ _ _ _ _, from_stmt body _ = _ ∧ _ → _) (qspecl_then [lvl + 1, t', ({ env_cml with v := «namespace».nsBind (implode []) (Conv none []) («namespace».nsBind (loop_name lvl) (Recclosure env_cml [(loop_name lvl, implode [], ast.If x (ast.Let none x' (dafny_to_cakeml.cml_fapp [] (loop_name lvl) [Con none []])) (Con none []))] (loop_name lvl)) env_cml.v) }), x', m, l, base] mp_tac)
   \\ impl_tac
   >- (gvs [])
   \\ strip_tac
   \\ (namedCases_on r_cml ["vs", "er"])
   \\ gvs []
   \\ mp_tac_spec state_rel_pop_env_while [m', l, st₁', t'', Conv none [], lvl, Recclosure env_cml [(loop_name lvl, implode [], ast.If x (ast.Let none x' (dafny_to_cakeml.cml_fapp [] (loop_name lvl) [Con none []])) (Con none []))] (loop_name lvl), env_cml] mp_tac
   \\ (impl_tac
    >- (gvs []))
   \\ strip_tac
   \\ mp_tac_spec no_shadow_evaluate_stmt [st₁, body, env, body, st₁', stmt_result.Rcont] mp_tac
   \\ (impl_tac
    >- (gvs []))
   \\ strip_tac
   \\ mp_tac_spec store_preserve_base_at_most [FRANGE m, base, t', t'', l] mp_tac
   \\ (impl_tac
    >- (gvs []))
   \\ strip_tac
   \\ qpat_x_assum (∀ _ _ _ _ _ _ _, from_stmt (dafny_evaluate.STOP _) _ = _ ∧ _ → _) (qspecl_then [lvl, t'', env_cml, ast.Letrec [(loop_name lvl, implode [], ast.If x (ast.Let none x' (dafny_to_cakeml.cml_fapp [] (loop_name lvl) [Con none []])) (Con none []))] (dafny_to_cakeml.cml_fapp [] (loop_name lvl) [Con none []]), m', l, base] mp_tac)
   \\ impl_tac
   >- (gvs [dafny_evaluate.STOP, from_stmt_def, oneline bind_def, no_assert_stmt_def, is_fresh_stmt_def, no_shadow_def])
   \\ strip_tac
   \\ mp_tac_spec store_preserve_trans [m, base, t.refs, t'.refs, m, t''.refs] mp_tac
   \\ (impl_tac
    >- (gvs [is_extension_same]))
   \\ strip_tac
   \\ mp_tac_spec is_extension_weaken [t'.refs, m, m', t.refs] mp_tac
   \\ (impl_tac
    >- (imp_res_tac store_preserve_all_length
     \\ gvs [evaluate.dec_clock_def]))
   \\ strip_tac
   \\ mp_tac_spec store_preserve_trans [m, base, t.refs, t''.refs, m', t'''.refs] mp_tac
   \\ (impl_tac
    >- (gvs []))
   \\ strip_tac
   \\ mp_tac_spec is_extension_trans [t.refs, m, m', t''.refs, m''] mp_tac
   \\ (impl_tac
    >- (imp_res_tac store_preserve_length
     \\ gvs []))
   \\ strip_tac
   \\ drule_all SUBMAP_TRANS
   \\ strip_tac
   \\ rev_dxrule evaluate_add_to_clock
   \\ gvs []
   \\ disch_then (qspecl_then [ck' + ck''] assume_tac)
   \\ rev_dxrule evaluate_add_to_clock
   \\ gvs []
   \\ disch_then (qspecl_then [ck''] assume_tac)
   \\ qexists_tac (ck + ck' + ck'')
   \\ hol_have (t.clock + (ck + ck' + ck'') ≠ 0 ∧ t.clock + (ck + ck' + ck'') - 1 = (evaluate.dec_clock t).clock + ck + (ck' + ck'')) by_ (gvs [evaluate.dec_clock_def]
    \\ decide_tac)
   \\ gvs [evaluate_def, cml_fapp_def, cml_apps_def, Apps_def, mk_id_def, do_con_check_def, build_conv_def, build_rec_env_def, do_opapp_def, semanticPrimitives.find_recfun_def, evaluate.dec_clock_def, semanticPrimitives.do_if_def, semanticPrimitives.Boolv_def]
   \\ simp_ [GSYM Nat.add_assoc]
   \\ hol_have (implode [] ≠ loop_name lvl) by_ (simp_ [loop_name_def, strcat_def, concat_def, implode_def])
   \\ gvs [nsLookup_nsBind_eq, nsLookup_nsBind_ne]
   \\ gvs [semanticPrimitives.find_recfun_def, build_rec_env_def, do_opapp_def, evaluate_def, cml_fapp_def, cml_apps_def, Apps_def, mk_id_def, do_con_check_def, build_conv_def, nsLookup_nsBind_eq, semanticPrimitives.do_if_def, semanticPrimitives.Boolv_def]
   \\ qexists_tac (m'') \\ gvs [cml_state_preserved_def])
  >- (mp_tac_spec correct_from_exp_fst [dafny_evaluate.dec_clock st, env, grd, st₁, exp_result.Rval (value.BoolV True), evaluate.dec_clock t, env1, x, m, l] mp_tac
   \\ impl_tac
   >- (gvs [])
   \\ strip_tac
   \\ (namedCases_on r_cml ["vs", "er"])
   \\ gvs []
   \\ (namedCases_on vs ["", "w rest"])
   \\ gvs []
   \\ (namedCases_on rest ["", "z zs"])
   \\ gvs [val_rel_BoolV]
   \\ mp_tac_spec no_shadow_evaluate_exp [dafny_evaluate.dec_clock st, body, env, grd, st₁, exp_result.Rval (value.BoolV True)] mp_tac
   \\ (impl_tac
    >- (gvs [dafny_evaluate.dec_clock_def]))
   \\ strip_tac
   \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, FRANGE m, base] mp_tac
   \\ (impl_tac
    >- (gvs [evaluate.dec_clock_def]))
   \\ strip_tac
   \\ drule_all store_preserve_base_at_most
   \\ strip_tac
   \\ qpat_x_assum (∀ _ _ _ _ _ _ _, from_stmt body _ = _ ∧ _ → _) (qspecl_then [lvl + 1, t', ({ env_cml with v := «namespace».nsBind (implode []) (Conv none []) («namespace».nsBind (loop_name lvl) (Recclosure env_cml [(loop_name lvl, implode [], ast.If x (ast.Let none x' (dafny_to_cakeml.cml_fapp [] (loop_name lvl) [Con none []])) (Con none []))] (loop_name lvl)) env_cml.v) }), x', m, l, base] mp_tac)
   \\ impl_tac
   >- (gvs [])
   \\ strip_tac
   \\ (namedCases_on r_cml ["vs", "er"])
   \\ gvs []
   \\ mp_tac_spec store_preserve_trans [m, base, t.refs, t'.refs, m, t''.refs] mp_tac
   \\ (impl_tac
    >- (gvs [is_extension_same]))
   \\ strip_tac
   \\ mp_tac_spec state_rel_pop_env_while [m', l, st₁', t'', Conv none [], lvl, Recclosure env_cml [(loop_name lvl, implode [], ast.If x (ast.Let none x' (dafny_to_cakeml.cml_fapp [] (loop_name lvl) [Con none []])) (Con none []))] (loop_name lvl), env_cml] mp_tac
   \\ (impl_tac
    >- (gvs []))
   \\ strip_tac
   \\ mp_tac_spec is_extension_weaken [t'.refs, m, m', t.refs] mp_tac
   \\ (impl_tac
    >- (imp_res_tac store_preserve_all_length
     \\ gvs [evaluate.dec_clock_def]))
   \\ strip_tac
   \\ rev_drule evaluate_add_to_clock
   \\ gvs []
   \\ disch_then (qspecl_then [ck'] assume_tac)
   \\ qexists_tac (ck + ck')
   \\ hol_have (t.clock + (ck + ck') ≠ 0 ∧ t.clock + (ck + ck') - 1 = (evaluate.dec_clock t).clock + ck + ck') by_ (gvs [evaluate.dec_clock_def]
    \\ decide_tac)
   \\ gvs [evaluate_def, cml_fapp_def, cml_apps_def, Apps_def, mk_id_def, do_con_check_def, build_conv_def, build_rec_env_def, do_opapp_def, semanticPrimitives.find_recfun_def, evaluate.dec_clock_def, semanticPrimitives.do_if_def, semanticPrimitives.Boolv_def]
   \\ qexists_tac (m')
   \\ gvs [cml_state_preserved_def])
  \\ mp_tac_spec correct_from_exp_fst [dafny_evaluate.dec_clock st, env, grd, st₁, exp_result.Rerr err, evaluate.dec_clock t, env1, x, m, l] mp_tac
  \\ impl_tac
  >- (gvs [])
  \\ strip_tac
  \\ (namedCases_on r_cml ["vs", "er"])
  \\ gvs []
  \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, FRANGE m, base] mp_tac
  \\ (impl_tac
      >- (gvs [store_preserve_all_def, evaluate.dec_clock_def]))
  \\ strip_tac
  \\ mp_tac_spec state_rel_pop_env_while [m, l, st₁, t', Conv none [], lvl, Recclosure env_cml [(loop_name lvl, implode [], ast.If x (ast.Let none x' (dafny_to_cakeml.cml_fapp [] (loop_name lvl) [Con none []])) (Con none []))] (loop_name lvl), env_cml] mp_tac
  \\ (impl_tac
      >- (unabbrev env1
          \\ simp_ []))
  \\ strip_tac
  \\ qexists_tac (ck)
  \\ hol_have (t.clock + ck ≠ 0 ∧ t.clock + ck - 1 = (evaluate.dec_clock t).clock + ck) by_
       (gvs [evaluate.dec_clock_def]
        \\ decide_tac)
  \\ unabbrev env1
  \\ gvs [evaluate_def, cml_fapp_def, cml_apps_def, Apps_def, mk_id_def, do_con_check_def, build_conv_def, build_rec_env_def, do_opapp_def, semanticPrimitives.find_recfun_def, evaluate.dec_clock_def]
  \\ qexists_tac (m)
  \\ (Cases_on err)
  \\ (Cases_on er)
  \\ gvs [cml_state_preserved_def, is_extension_same])

/- HOL4: helper, `correct_from_stmt[Print]` -/
theorem correct_from_stmt_Print {ffi : Type} [Nonempty ffi] (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (e : dafny_ast.exp) (ty : type) :
    from_stmt_ok ffi st env (statement.Print e ty) := by
  hol4 ⟨⟩ (unfold from_stmt_ok
  \\ rpt strip_tac
  \\ gvs [evaluate_stmt_def, from_stmt_def, oneline bind_def, AllCaseEqs, is_fresh_stmt_def]
  >- ((rename1 (evaluate_exp st env e = (st₁, exp_result.Rval dfy_v)))
   \\ mp_tac_spec correct_from_exp_fst [st, env, e, st₁, exp_result.Rval dfy_v, t, env_cml, x, m, l] mp_tac
   \\ impl_tac
   >- (gvs [])
   \\ strip_tac
   \\ (namedCases_on r_cml ["vs", "er"])
   \\ gvs []
   \\ (namedCases_on vs ["", "w rest"])
   \\ gvs []
   \\ (namedCases_on rest ["", "z zs"])
   \\ gvs []
   \\ (Cases_on ty)
   \\ (Cases_on dfy_v)
   \\ gvs [to_string_def, val_rel_BoolV, val_rel_IntV, val_rel_StrV]
   \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, FRANGE m, base] mp_tac
   \\ (impl_tac
    >- (gvs []))
   \\ strip_tac
   \\ mp_tac_spec store_preserve_append [FRANGE m, base, t.refs, t'.refs, [semanticPrimitives.store_v.W8array (REPLICATE (Num (ABS 0)) (n2w 0))]] mp_tac
   \\ (impl_tac
    >- (gvs []))
   \\ strip_tac
   \\ mp_tac_spec state_rel_refs_append [m, l, st₁, t', env_cml, [semanticPrimitives.store_v.W8array (REPLICATE (Num (ABS 0)) (n2w 0))]] mp_tac
   \\ (impl_tac
    >- (gvs [state_rel_def, array_rel_def, locals_rel_def]))
   \\ strip_tac
   >- (qexists_tac (ck)
    \\ Cases_on f
    \\ gvs [evaluate_def, semanticPrimitives.do_if_def, semanticPrimitives.Boolv_def, semanticPrimitives.do_con_check_def, dafny_do_app, semanticPrimitives.store_alloc_def, semanticPrimitives.store_lookup_def, semanticPrimitives.store_assign_def, semanticPrimitives.store_v_same_type_def, ffi.call_FFI, EL_LENGTH_APPEND, LUPDATE_LENGTH]
    \\ qexists_tac (m)
    \\ gvs [cml_state_preserved_def, is_extension_same])
   >- (qpat_x_assum (env_rel env env_cml) mp_tac
    \\ rewrite_tac [env_rel_def]
    \\ strip_tac
    \\ (rename1 (value.IntV i))
    \\ mp_tac_spec cml_int_to_string_correct [{ t with clock := t.clock + ck }, env_cml, x, t', i, clos_env] mp_tac
    \\ impl_tac
    >- (gvs [cml_int_to_string_name_def])
    \\ strip_tac
    \\ qexists_tac (ck + ck')
    \\ gvs [GSYM Nat.add_assoc]
    \\ simp_ [evaluate_def, cml_fapp_def, cml_apps_def, Apps_def, mk_id_def, «namespace».mk_id]
    \\ gvs [evaluate_def, semanticPrimitives.do_con_check_def, dafny_do_app, semanticPrimitives.store_alloc_def, semanticPrimitives.store_lookup_def, semanticPrimitives.store_assign_def, semanticPrimitives.store_v_same_type_def, ffi.call_FFI, EL_LENGTH_APPEND, LUPDATE_LENGTH]
    \\ qexists_tac (m)
    \\ gvs [cml_state_preserved_def, is_extension_same])
   \\ qexists_tac (ck)
   \\ gvs [to_string_def]
   \\ gvs [evaluate_def, semanticPrimitives.do_con_check_def, dafny_do_app, semanticPrimitives.store_alloc_def, semanticPrimitives.store_lookup_def, semanticPrimitives.store_assign_def, semanticPrimitives.store_v_same_type_def, ffi.call_FFI, EL_LENGTH_APPEND, LUPDATE_LENGTH]
   \\ qexists_tac (m)
   \\ gvs [cml_state_preserved_def, is_extension_same])
  \\ mp_tac_spec correct_from_exp_fst [st, env, e, st₁, exp_result.Rerr err, t, env_cml, x, m, l] mp_tac
  \\ impl_tac
  >- (gvs [])
  \\ strip_tac
  \\ (namedCases_on r_cml ["vs", "er"])
  \\ gvs []
  \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, FRANGE m, base] mp_tac
  \\ (impl_tac
      >- (gvs []))
  \\ strip_tac
  \\ qexists_tac (ck)
  \\ (Cases_on ty)
  \\ gvs [to_string_def, evaluate_def, cml_fapp_def, cml_apps_def, Apps_def, mk_id_def]
  \\ qexists_tac (m)
  \\ (Cases_on err)
  \\ (Cases_on er)
  \\ gvs [is_extension_same])

/- HOL4: helper, the second conjunct of correct_from_exp -/
theorem correct_from_exp_snd {ffi : Type} [Nonempty ffi] :
    ∀ (s : dafny_semanticPrimitives.state) (env_dfy : dafny_semanticPrimitives.sem_env) (es_dfy : List dafny_ast.exp)
        (s' : dafny_semanticPrimitives.state) (rs_dfy : exp_result (List value)) (t : semanticPrimitives.state ffi)
        (env_cml : semanticPrimitives.sem_env v) (es_cml : List ast.exp) (m : fmap Nat Nat) (l : fmap mlstring Nat),
        evaluate_exps s env_dfy es_dfy = (s', rs_dfy) ∧
            map_from_exp es_dfy = Sum.inr es_cml ∧
              state_rel m l s t env_cml ∧
                env_rel env_dfy env_cml ∧
                  EVERY (fun e => is_fresh_exp e) es_dfy ∧
                    ¬rs_dfy = exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail →
          ∃ ck t' rs_cml,
            evaluate { t with clock := semanticPrimitives.state.clock t + ck } env_cml es_cml = (t', rs_cml) ∧
              store_preserve_all (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
                state_rel m l s' t' env_cml ∧ cml_state_preserved t t' ∧ exp_ress_rel m rs_dfy rs_cml := correct_from_exp.2

/- HOL4: helper -/
theorem FRONT_APPEND_LAST {α : Type} [Nonempty α] (l : List α) :
    l ≠ [] → FRONT l ++ [LAST l] = l ∧ (FRONT l).length = l.length - 1 := by
  hol4 ⟨⟩ (Induct_on l
  >- (simp_ [])
  \\ (namedCases_on l ["", "b l'"])
  \\ gvs [FRONT, LAST])

/- HOL4: helper, the call of a compiled method, used by correct_from_stmt[MetCall] -/
theorem evaluate_method_call {ffi : Type} [Nonempty ffi] (t t' : semanticPrimitives.state ffi) (env_cml env' : semanticPrimitives.sem_env v) (x : List ast.exp) (cml_vs : List v) (ck : Nat) (name cml_param : mlstring) (cml_body body0 : ast.exp) (cml_funs : List (mlstring × mlstring × ast.exp)) (params : List mlstring) :
    evaluate { t with clock := t.clock + ck } env_cml x = (t', semanticPrimitives.Rval cml_vs) ∧ x.length = params.length ∧ ALL_DISTINCT params ∧
      «namespace».nsLookup env_cml.v («namespace».Short name) = some (Recclosure env' cml_funs name) ∧
      ALL_DISTINCT (MAP (fun (f, (_, _)) => f) cml_funs) ∧ find_recfun name cml_funs = some (cml_param, cml_body) ∧
      cml_fun params.reverse (set_up_in_refs params body0) = (cml_param, cml_body) ∧ t'.clock ≠ 0 →
    ∃ ck' call_v,
      (∀ n, ¬MEM n params → n ≠ implode [] → «namespace».nsLookup call_v («namespace».Short n) = «namespace».nsLookup (build_rec_env cml_funs env' env'.v) («namespace».Short n)) ∧
      ∀ k, evaluate { t with clock := t.clock + ck' + k } env_cml [cml_apps (Ident («namespace».Short name)) x.reverse] =
        evaluate { t' with clock := t'.clock - 1 + k, refs := APPEND t'.refs (MAP Refv cml_vs) } { env' with v := add_refs_to_env call_v params (LENGTH t'.refs) } [body0] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have (cml_vs.length = x.length) by_
       (imp_res_tac evaluate_length
        \\ gvs [])
  \\ (namedCases_on params.reverse ["", "p ps"])
  >- (gvs [cml_fun_def, set_up_in_refs_def]
      \\ qexists_tac (ck)
      \\ qexists_tac («namespace».nsBind (implode []) (Conv none []) (build_rec_env cml_funs env' env'.v))
      \\ conj_tac
      >- (rpt strip_tac
          \\ simp_ [nsLookup_nsBind_neq])
      \\ strip_tac
      \\ hol_have (¬((t.clock = 0 ∧ ck = 0) ∧ k = 0) ∧ t.clock + ck + k - 1 = t.clock + ck - 1 + k) by_
           (conj_tac
            >- (strip_tac
                \\ gvs [])
            \\ decide_tac)
      \\ gvs [cml_apps_def, evaluate_def, do_con_check_def, build_conv_def, do_opapp_def, add_refs_to_env_def, enumerate_from, evaluate.dec_clock_def])
  \\ hol_have (List.length params.reverse = List.length (p :: ps)) by_ (gvs [])
  \\ hol_have (params = ps.reverse ++ [p]) by_ (metis_tac [List.reverse_reverse, List.reverse_cons])
  \\ hol_have (x.length = Nat.succ ps.length) by_ (gvs [])
  \\ hol_have (¬x = []) by_ (strip_tac
                             \\ gvs [])
  \\ gvs [cml_fun_def]
  \\ qexists_tac (ck + ps.length)
  \\ qexists_tac («namespace».nsAppend («namespace».alist_to_ns (ZIP (ps.reverse, FRONT cml_vs))) («namespace».nsBind p (LAST cml_vs) (build_rec_env cml_funs env' env'.v)))
  \\ conj_tac
  >- (rpt strip_tac
      \\ hol_have (¬MEM n (MAP Prod.fst (ZIP (ps.reverse, FRONT cml_vs)))) by_
           (mp_tac_spec FRONT_APPEND_LAST [cml_vs] mp_tac
            \\ (impl_tac
                >- (strip_tac
                    \\ gvs []))
            \\ strip_tac
            \\ gvs [MAP_ZIP])
      \\ gvs [not_mem_nslookup_nsappend_alist, nsLookup_nsBind_neq])
  \\ strip_tac
  \\ mp_tac_spec evaluate_Apps_with_clock [ps, «namespace».Short name, Recclosure env' cml_funs name, { env' with v := «namespace».nsBind p (LAST cml_vs) (build_rec_env cml_funs env' env'.v) }, set_up_in_refs (ps.reverse ++ [p]) body0, x, { t with clock := t.clock + ck }, env_cml, t', cml_vs, ps.length + k] mp_tac
  \\ (impl_tac
      >- (gvs [do_opapp_def]))
  \\ strip_tac
  \\ hol_have (cml_apps (Ident («namespace».Short name)) x.reverse = Apps (Ident («namespace».Short name)) x.reverse) by_
       (irule cml_apps_apps
        \\ gvs [])
  \\ hol_have (FRONT cml_vs ++ [LAST cml_vs] = cml_vs ∧ List.length (FRONT cml_vs) = List.length ps) by_
       (mp_tac_spec FRONT_APPEND_LAST [cml_vs] mp_tac
        \\ (impl_tac
            >- (strip_tac
                \\ gvs []))
        \\ gvs [])
  \\ hol_have (¬(t'.clock + (ps.length + k) < x.length) ∧ t'.clock + (ps.length + k) - x.length = t'.clock - 1 + k ∧ t.clock + (ck + ps.length) + k = t.clock + ck + (ps.length + k) ∧ cml_vs ≠ []) by_
       (conj_tac
        >- (decide_tac)
        \\ conj_tac
        >- (decide_tac)
        \\ conj_tac
        >- (decide_tac)
        \\ strip_tac
        \\ gvs [])
  \\ hol_have («namespace».nsAppend («namespace».alist_to_ns (ZIP (ps.reverse, FRONT cml_vs))) («namespace».nsBind p (LAST cml_vs) (build_rec_env cml_funs env' env'.v)) = «namespace».nsAppend («namespace».alist_to_ns (ZIP (ps.reverse ++ [p], cml_vs))) (build_rec_env cml_funs env' env'.v)) by_
       (mp_tac_spec nsappend_alist_to_ns_nsbind [FRONT cml_vs, ps.reverse, p, LAST cml_vs, build_rec_env cml_funs env' env'.v] mp_tac
        \\ (impl_tac
            >- (gvs []))
        \\ gvs [SNOC_APPEND])
  \\ mp_tac_spec evaluate_set_up_in_refs [ps.reverse ++ [p], cml_vs, { t' with clock := t'.clock - 1 + k }, { env' with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP (ps.reverse ++ [p], cml_vs))) (build_rec_env cml_funs env' env'.v) }, body0] mp_tac
  \\ (impl_tac
      >- (conj_tac
          >- (simp_ []
              \\ irule LIST_REL_nsLookup_nsAppend
              \\ gvs [])
          \\ gvs []))
  \\ strip_tac
  \\ gvs []
  \\ trace_state)

/- HOL4: helper -/
theorem evaluate_tup_match {ffi : Type} [Nonempty ffi] (s s₁ : semanticPrimitives.state ffi) (env env₁ : semanticPrimitives.sem_env v) (e b : ast.exp) (es : List ast.exp) (vs : List v) (names : List mlstring) :
    evaluate s env [e] = evaluate s₁ env₁ [Stuple es] ∧ evaluate s₁ env₁ es.reverse = (s₁, semanticPrimitives.Rval vs) ∧ names.length = es.length ∧ ALL_DISTINCT names →
      evaluate s env [ast.Mat e [(Pstuple (List.map Pvar names), b)]] =
        evaluate s₁ { env with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP (names.reverse, vs))) env.v } [b] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have (vs.length = es.length) by_
       (imp_res_tac evaluate_length
        \\ gvs [])
  \\ (Cases_on (es.length = 1))
  >- (gvs [LENGTH_EQ_1, Stuple_def, Pstuple_def, evaluate_def, can_pmatch_all_def, pmatch_def, pat_bindings_def])
  \\ hol_have (¬names.length = 1) by_ (gvs [])
  \\ gvs [Stuple_Tuple, Pstuple_Tuple, evaluate_def, do_con_check_def, build_conv_def, can_pmatch_all_def, pmatch_def, pat_bindings_def, GSYM List.map_reverse, pats_bindings_MAP_Pvar, pmatch_list_MAP_Pvar])

/- HOL4: helper, `correct_from_stmt[MetCall]` -/
theorem correct_from_stmt_MetCall {ffi : Type} [Nonempty ffi] (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (lhss : List lhs_exp) (name : mlstring) (args : List dafny_ast.exp) :
    (∀ (v4 : member_decl) (v : mlstring) (ins : List (mlstring × type)) (v5 v6 v7 v8 : List dafny_ast.exp) (outs : List (mlstring × type)) (v10 : List dafny_ast.exp) (body : statement) (in_ns out_ns : List mlstring) (st₁ : dafny_semanticPrimitives.state) (v3 : exp_result (List value)) (in_vs : List value) (st₂ : dafny_semanticPrimitives.state),
        get_member name (dafny_semanticPrimitives.sem_env.prog env) = some v4 ∧ v4 = member_decl.Method v ins v5 v6 v7 v8 outs v10 body ∧ in_ns = MAP Prod.fst ins ∧ out_ns = MAP Prod.fst outs ∧ evaluate_exps st env args = (st₁, v3) ∧ v3 = exp_result.Rval in_vs ∧ dafny_semanticPrimitives.set_up_call st₁ in_ns in_vs out_ns = some st₂ ∧ ¬dafny_semanticPrimitives.state.clock st₂ = 0 →
          from_stmt_ok ffi (dafny_evaluate.dec_clock st₂) env body) →
    from_stmt_ok ffi st env (statement.MetCall lhss name args) := by
  hol4 ⟨⟩ (unfold from_stmt_ok
  \\ rpt strip_tac
  \\ gvs [evaluate_stmt_def]
  \\ namedCases_on (dafny_evaluate.get_member name env.prog) ["", "member"]
  \\ gvs []
  \\ (namedCases_on member ["mname ins reqs ens rds decrs outs mods body", "fname fins rett freqs fens frds fbody"])
  \\ gvs []
  \\ mp_tac_spec env_rel_nsLookup [env, env_cml, name, member_decl.Method mname ins reqs ens rds decrs outs mods body] mp_tac
  \\ (impl_tac
      >- (gvs []))
  \\ strip_tac
  \\ imp_res_tac get_member_some_met_name
  \\ gvs [from_stmt_def, oneline bind_def, AllCaseEqs, no_assert_stmt_def, is_fresh_stmt_def, no_shadow_def]
  \\ gvs [cml_fapp_def, mk_id_def, cml_tup_case_def]
  \\ imp_res_tac map_from_exp_len
  \\ gvs []
  \\ namedCases_on (evaluate_exps st env args) ["s₁ r"]
  \\ gvs []
  >- (mp_tac_spec correct_from_exp_snd [st, env, args, s₁, exp_result.Rval in_vs, t, env_cml, x, m, l] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ (namedCases_on rs_cml ["cml_vs", "er"])
    \\ gvs [exp_ress_rel_def]
    \\ mp_tac_spec callable_rel_inversion [env.prog, mname, reclos] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ drule_all find_recfun_some
    \\ strip_tac
    \\ imp_res_tac evaluate_exps_length
    \\ gvs [set_up_call_def, safe_zip_def, AllCaseEqs, from_member_decl_def, set_up_cml_fun_def, oneline bind_def]
    \\ hol_have (t'.clock = 0) by_ (gvs [state_rel_def, restore_caller_def])
    \\ (namedCases_on args ["", "arg args'"])
    >- (gvs [map_from_exp_def, cml_fun_def, set_up_in_refs_def, evaluate_exp_def]
      \\ hol_have (t.clock = 0) by_ (gvs [state_rel_def])
      \\ qexists_tac (0)
      \\ qexists_tac (t)
      \\ qexists_tac (m)
      \\ qexists_tac (semanticPrimitives.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error))
      \\ hol_have (do_opapp [Recclosure env' cml_funs (strcat (implode (lit "dfy_")) mname), Conv none []] = some ({ env' with v := «namespace».nsBind (implode []) (Conv none []) (build_rec_env cml_funs env' env'.v) }, cml_new_refs (List.map Prod.fst outs) (x''.Handle [(Pcon (some («namespace».mk_id [] (implode (lit "Return")))) [], Stuple (List.map cml_read_var (List.map Prod.fst outs)))]))) by_ (gvs [do_opapp_def])
      \\ hol_have ({ t with clock := 0 } = t) by_ (namedCases_on t ["c0 r0 f0 ns0 es0 ev0 po0 eo0"]
      \\ gvs [])
      \\ gvs [clock_add_zero, cml_apps_def, evaluate_def, do_con_check_def, build_conv_def, stmt_res_rel_def, SUBMAP_REFL, is_extension_same, store_preserve_same, cml_state_preserved_refl, restore_caller_def]
      \\ gvs [state_rel_def])
    \\ hol_have (¬x = []) by_ (strip_tac
      \\ gvs [])
    \\ (namedCases_on ((List.map Prod.fst ins).reverse) ["", "p ps"])
    >- (gvs [])
    \\ hol_have (List.map Prod.fst ins = ps.reverse ++ [p]) by_ (metis_tac [List.reverse_reverse, List.reverse_cons])
    \\ hol_have (List.length (List.map Prod.fst ins).reverse = List.length (p :: ps)) by_ (gvs [])
    \\ hol_have (x.length = Nat.succ ps.length) by_ (metis_tac [List.length_cons])
    \\ gvs [cml_fun_def]
    \\ mp_tac_spec evaluate_Apps_with_clock [ps, «namespace».Short (strcat (implode (lit "dfy_")) mname), Recclosure env' cml_funs (strcat (implode (lit "dfy_")) mname), { env' with v := «namespace».nsBind p (LAST cml_vs) (build_rec_env cml_funs env' env'.v) }, set_up_in_refs (List.map Prod.fst ins) (cml_new_refs (List.map Prod.fst outs) (x''.Handle [(Pcon (some («namespace».mk_id [] (implode (lit "Return")))) [], Stuple (List.map cml_read_var (List.map Prod.fst outs)))])), x, { t with clock := t.clock + ck }, env_cml, t', cml_vs, ps.length] mp_tac
    \\ (impl_tac
      >- (gvs [do_opapp_def]
        \\ metis_tac []))
    \\ strip_tac
    \\ qexists_tac (ck + ps.length)
    \\ qexists_tac (t')
    \\ qexists_tac (m)
    \\ qexists_tac (semanticPrimitives.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error))
    \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, (FRANGE m), base] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ hol_have ({ t' with clock := 0 } = t') by_ (namedCases_on t' ["c1 r1 f1 ns1 es1 ev1 po1 eo1"]
      \\ gvs [])
    \\ gvs [cml_apps_apps, evaluate_def, stmt_res_rel_def, SUBMAP_REFL, is_extension_same, restore_caller_def, Nat.add_assoc]
    \\ gvs [state_rel_def])
  >- (mp_tac_spec correct_from_exp_snd [st, env, args, s₁, exp_result.Rval in_vs, t, env_cml, x, m, l] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ (namedCases_on rs_cml ["cml_vs", "er"])
    \\ gvs [exp_ress_rel_def]
    \\ mp_tac_spec callable_rel_inversion [env.prog, mname, reclos] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ drule_all find_recfun_some
    \\ strip_tac
    \\ imp_res_tac evaluate_exps_length
    \\ gvs [set_up_call_def, safe_zip_def, AllCaseEqs, from_member_decl_def, set_up_cml_fun_def, oneline bind_def]
    \\ hol_have (t'.clock ≠ 0) by_ (gvs [state_rel_def, restore_caller_def])
    \\ mp_tac_spec evaluate_method_call [t, t', env_cml, env', x, cml_vs, ck, strcat (implode (lit "dfy_")) mname, cml_param, cml_body, cml_new_refs (List.map Prod.fst outs) (x''.Handle [(Pcon (some («namespace».mk_id [] (implode (lit "Return")))) [], Stuple (List.map cml_read_var (List.map Prod.fst outs)))]), cml_funs, List.map Prod.fst ins] mp_tac
    \\ (impl_tac
      >- (gvs [ALL_DISTINCT_APPEND]
        \\ metis_tac []))
    \\ strip_tac
    \\ hol_have (∃ a b c, lit "dfy_" = CHR 100 :: a ∧ lit "v" = CHR 118 :: b ∧ lit "int_to_string" = CHR 105 :: c) by_ (qexists_tac (TL (lit "dfy_"))
      \\ qexists_tac (TL (lit "v"))
      \\ qexists_tac (TL (lit "int_to_string"))
      \\ EVAL_TAC)
    \\ (rpt strip_tac)
    \\ hol_have (CHR 100 ≠ CHR 118 ∧ CHR 105 ≠ CHR 118 ∧ CHR 118 ≠ CHR 100 ∧ CHR 118 ≠ CHR 105) by_ (EVAL_TAC)
    \\ hol_have (∀ n, isPrefix (implode (lit "dfy_")) n ∨ n = implode (lit "int_to_string") → ¬MEM n (List.map Prod.fst ins) ∧ ¬MEM n (List.map Prod.fst outs) ∧ n ≠ implode []) by_ (rpt strip_tac
      \\ hol_have (¬is_fresh n ∧ n ≠ implode []) by_ (gvs [is_fresh_def, isprefix_thm, implode_def]
        \\ (namedCases_on (mlstring.explode n) ["", "ch chs"])
        \\ gvs [isPREFIX]
        \\ strip_tac
        \\ gvs [explode_implode])
      \\ gvs [EVERY_MEM]
      \\ metis_tac [])
    \\ hol_have (∀ n, isPrefix (implode (lit "dfy_")) n ∨ n = implode (lit "int_to_string") → «namespace».nsLookup ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) }).v («namespace».Short n) = «namespace».nsLookup (build_rec_env cml_funs env' env'.v) («namespace».Short n)) by_ (rpt strip_tac
      \\ simp_ [not_mem_nslookup_add_refs_to_env])
    \\ hol_have (env_rel env ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) })) by_ (qpat_x_assum (env_rel env env_cml) mp_tac
      \\ simp_ [env_rel_def, cml_int_to_string_name_def]
      \\ strip_tac
      \\ conj_tac
      >- (mp_tac_spec nslookup_build_rec_env_int_to_string [env.prog, cml_funs, env', clos_env] mp_tac
        \\ (impl_tac
          >- (gvs []))
        \\ strip_tac
        \\ qexists_tac (clos_env)
        \\ gvs [cml_int_to_string_name_def])
      \\ rpt strip_tac
      \\ first_x_assum drule
      \\ strip_tac
      \\ hol_have (isPrefix (implode (lit "dfy_")) (strcat (implode (lit "dfy_")) name)) by_ (simp_ [isprefix_thm, strcat_def, concat_def, implode_def])
      \\ mp_tac_spec nslookup_build_rec_env_reclos [name, env.prog, member, cml_funs, env', clos_env, env'.v] mp_tac
      \\ (impl_tac
        >- (gvs []))
      \\ strip_tac
      \\ gvs [])
    \\ hol_have (state_rel m (mk_locals_map (APPEND (List.map Prod.fst ins) (List.map Prod.fst outs)) (LENGTH t'.refs)) (dafny_evaluate.dec_clock { s₁ with locals := (APPEND (ZIP (List.map Prod.fst outs, REPLICATE (LENGTH outs) none)).reverse (ZIP (List.map Prod.fst ins, List.map some in_vs)).reverse), locals_old := (APPEND (ZIP (List.map Prod.fst outs, REPLICATE (LENGTH outs) none)).reverse (ZIP (List.map Prod.fst ins, List.map some in_vs)).reverse), locals_prev := (APPEND (ZIP (List.map Prod.fst outs, REPLICATE (LENGTH outs) none)).reverse (ZIP (List.map Prod.fst ins, List.map some in_vs)).reverse), heap_old := s₁.heap, heap_prev := s₁.heap }) ({ t' with clock := t'.clock - 1, refs := (APPEND (APPEND t'.refs (MAP Refv cml_vs)) (REPLICATE (LENGTH outs) (Refv (Litv (IntLit (int_of_num 0)))))) }) ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) })) by_ (mp_tac_spec locals_mk_locals_map_ins_outs [ins, outs, m, in_vs, cml_vs, t', { env' with v := call_v }] mp_tac
      \\ (impl_tac
        >- (gvs []))
      \\ strip_tac
      \\ hol_have (s₁.clock = t'.clock ∧ array_rel m s₁.heap t'.refs) by_ (qpat_x_assum (state_rel m l s₁ t' env_cml) mp_tac
        \\ simp_ [state_rel_def])
      \\ mp_tac_spec array_rel_append [m, s₁.heap, t'.refs, (MAP Refv cml_vs)] mp_tac
      \\ (impl_tac
        >- (gvs []))
      \\ strip_tac
      \\ mp_tac_spec array_rel_append [m, s₁.heap, (APPEND t'.refs (MAP Refv cml_vs)), (REPLICATE (LENGTH outs) (Refv (Litv (IntLit (int_of_num 0)))))] mp_tac
      \\ (impl_tac
        >- (gvs []))
      \\ strip_tac
      \\ rewrite_tac [state_rel_def]
      \\ gvs [dafny_evaluate.dec_clock_def, List.reverse_append])
    \\ hol_have (base_at_most (LENGTH t'.refs) (APPEND (APPEND t'.refs (MAP Refv cml_vs)) (REPLICATE (LENGTH outs) (Refv (Litv (IntLit (int_of_num 0)))))) (mk_locals_map (APPEND (List.map Prod.fst ins) (List.map Prod.fst outs)) (LENGTH t'.refs))) by_ (simp_ [base_at_most_def]
      \\ rpt strip_tac
      \\ imp_res_tac FRANGE_mk_locals_map
      \\ gvs [])
    \\ hol_have (no_shadow (LIST_TO_SET (List.map Prod.fst (dafny_evaluate.dec_clock { s₁ with locals := (APPEND (ZIP (List.map Prod.fst outs, REPLICATE (LENGTH outs) none)).reverse (ZIP (List.map Prod.fst ins, List.map some in_vs)).reverse), locals_old := (APPEND (ZIP (List.map Prod.fst outs, REPLICATE (LENGTH outs) none)).reverse (ZIP (List.map Prod.fst ins, List.map some in_vs)).reverse), locals_prev := (APPEND (ZIP (List.map Prod.fst outs, REPLICATE (LENGTH outs) none)).reverse (ZIP (List.map Prod.fst ins, List.map some in_vs)).reverse), heap_old := s₁.heap, heap_prev := s₁.heap }).locals)) body ∧ no_assert_stmt body) by_ (hol_have (∀ xs : List mlstring, LIST_TO_SET xs.reverse = LIST_TO_SET xs) by_ (rpt strip_tac
        \\ simp_ [LIST_TO_SET, EXTENSION, IN, List.mem_reverse])
      \\ gvs [dafny_evaluate.dec_clock_def, no_assert_member_def, MAP_REVERSE, MAP_ZIP]
      \\ hol_have (UNION (LIST_TO_SET (List.map Prod.fst outs)) (LIST_TO_SET (List.map Prod.fst ins)) = UNION (LIST_TO_SET (List.map Prod.fst ins)) (LIST_TO_SET (List.map Prod.fst outs))) by_ (metis_tac [UNION_COMM])
      \\ gvs [])
    \\ qpat_x_assum (∀ _ _ _ _ _ _ _, _ → _) (qspecl_then [0, ({ t' with clock := t'.clock - 1, refs := (APPEND (APPEND t'.refs (MAP Refv cml_vs)) (REPLICATE (LENGTH outs) (Refv (Litv (IntLit (int_of_num 0)))))) }), ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) }), x'', m, (mk_locals_map (APPEND (List.map Prod.fst ins) (List.map Prod.fst outs)) (LENGTH t'.refs)), LENGTH t'.refs] mp_tac)
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ (namedCases_on r_cml ["vs", "er"])
    \\ gvs [stmt_res_rel_def]
    \\ every_case_tac
    \\ gvs [is_ret_exn_def]
    \\ hol_have (out_vs.length = outs.length) by_ (imp_res_tac OPT_MMAP_LENGTH
      \\ gvs [])
    \\ mp_tac_spec evaluate_map_cml_read_var [st₁', (List.map Prod.fst outs), out_vs, m', (mk_locals_map (APPEND (List.map Prod.fst ins) (List.map Prod.fst outs)) (LENGTH t'.refs)), t'', ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) })] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ hol_have (val_cmls.length = outs.length) by_ (imp_res_tac LIST_REL_LENGTH
      \\ gvs [])
    \\ hol_have (ALL_DISTINCT (GENLIST (fun n => cml_tup_vname n) (LENGTH outs)) ∧ List.length (GENLIST (fun n => cml_tup_vname n) (LENGTH outs)) = List.length outs) by_ (simp_ [all_distinct_genlist_cml_tup_vname])
    \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, (FRANGE m), base] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ drule_all store_preserve_decat
    \\ strip_tac
    \\ drule_all store_preserve_decat
    \\ strip_tac
    \\ imp_res_tac store_preserve_all_length
    \\ mp_tac_spec store_preserve_weaken_base [(FRANGE m), (LENGTH t'.refs), t'.refs, t''.refs, base] mp_tac
    \\ (impl_tac
      >- (gvs [base_at_most_def]))
    \\ strip_tac
    \\ mp_tac_spec store_preserve_trans [m, base, t.refs, t'.refs, m, t''.refs] mp_tac
    \\ (impl_tac
      >- (gvs [is_extension_same]))
    \\ strip_tac
    \\ mp_tac_spec state_rel_restore_caller1 [m, l, s₁, t', env_cml, m', (mk_locals_map (APPEND (List.map Prod.fst ins) (List.map Prod.fst outs)) (LENGTH t'.refs)), st₁', t'', ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) })] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec is_extension_decat [(APPEND t'.refs (MAP Refv cml_vs)), (REPLICATE (LENGTH outs) (Refv (Litv (IntLit (int_of_num 0))))), m, m'] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec is_extension_decat [t'.refs, (MAP Refv cml_vs), m, m'] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec is_extension_weaken [t'.refs, m, m', t.refs] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ hol_have (∀ n, ¬MEM n (GENLIST (fun n => cml_tup_vname n) (LENGTH outs)) → «namespace».nsLookup ({ env_cml with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP ((GENLIST (fun n => cml_tup_vname n) (LENGTH outs)), (REVERSE val_cmls)))) («namespace».nsAppend («namespace».alist_to_ns (ZIP ((REVERSE (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))), val_cmls))) env_cml.v) }).v («namespace».Short n) = «namespace».nsLookup env_cml.v («namespace».Short n)) by_ (rpt strip_tac
      \\ gvs [not_mem_nslookup_nsappend_alist, MAP_ZIP])
    \\ mp_tac_spec state_rel_env_change [env_cml, ({ env_cml with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP ((GENLIST (fun n => cml_tup_vname n) (LENGTH outs)), (REVERSE val_cmls)))) («namespace».nsAppend («namespace».alist_to_ns (ZIP ((REVERSE (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))), val_cmls))) env_cml.v) }), m', l, (restore_caller st₁' s₁), t''] mp_tac
    \\ (impl_tac
      >- (conj_tac
        >- (rpt strip_tac
          \\ hol_have (¬MEM n (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))) by_ (irule is_fresh_not_mem_genlist
            \\ simp_ [])
          \\ metis_tac [])
        \\ gvs []))
    \\ strip_tac
    \\ hol_have (env_rel env ({ env_cml with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP ((GENLIST (fun n => cml_tup_vname n) (LENGTH outs)), (REVERSE val_cmls)))) («namespace».nsAppend («namespace».alist_to_ns (ZIP ((REVERSE (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))), val_cmls))) env_cml.v) })) by_ (irule env_rel_env_change
      \\ qexists_tac (env_cml)
      \\ conj_tac
      >- (rpt strip_tac
        \\ hol_have (¬MEM n (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))) by_ (simp_ [MEM_GENLIST]
          \\ rpt strip_tac
          \\ imp_res_tac dfy_pfx_cml_tup_vname_neq
          \\ gvs [])
        \\ metis_tac [])
      \\ hol_have («namespace».nsLookup ({ env_cml with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP ((GENLIST (fun n => cml_tup_vname n) (LENGTH outs)), (REVERSE val_cmls)))) («namespace».nsAppend («namespace».alist_to_ns (ZIP ((REVERSE (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))), val_cmls))) env_cml.v) }).v («namespace».Short (implode (lit "int_to_string"))) = «namespace».nsLookup env_cml.v («namespace».Short (implode (lit "int_to_string")))) by_ (hol_have (¬MEM cml_int_to_string_name (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))) by_ (metis_tac [int_to_string_not_mem_genlist])
        \\ gvs [cml_int_to_string_name_def])
      \\ qpat_x_assum (env_rel env env_cml) mp_tac
      \\ simp_ [env_rel_def, cml_int_to_string_name_def]
      \\ strip_tac
      \\ gvs []
      \\ metis_tac [])
    \\ mp_tac_spec LIST_REL_nsLookup_nsAppend [(GENLIST (fun n => cml_tup_vname n) (LENGTH outs)), (REVERSE val_cmls), («namespace».nsAppend («namespace».alist_to_ns (ZIP ((REVERSE (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))), val_cmls))) env_cml.v)] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec store_preserve_base_at_most [(FRANGE m), base, t, t'', l] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ gvs [par_assign_def, oneline bind_def, AllCaseEqs]
    \\ hol_have (EVERY (fun n => ¬implode (lit " arr") = n) (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))) by_ (simp_ [EVERY_GENLIST]
      \\ metis_tac [cml_tup_vname_neq_arr])
    \\ mp_tac_spec evaluate_assign_values [(restore_caller st₁' s₁), env, lhss, out_vs, s', r_dfy, (GENLIST (fun n => cml_tup_vname n) (LENGTH outs)), x''', (REVERSE val_cmls), m', l, t'', ({ env_cml with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP ((GENLIST (fun n => cml_tup_vname n) (LENGTH outs)), (REVERSE val_cmls)))) («namespace».nsAppend («namespace».alist_to_ns (ZIP ((REVERSE (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))), val_cmls))) env_cml.v) }), base] mp_tac
    \\ (impl_tac
      >- (gvs [is_fresh_lhs_exp]))
    \\ strip_tac
    \\ mp_tac_spec evaluate_add_to_clock [({ t' with clock := t'.clock - 1 + ck'', refs := (APPEND (APPEND t'.refs (MAP Refv cml_vs)) (REPLICATE (LENGTH outs) (Refv (Litv (IntLit (int_of_num 0)))))) }), ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) }), [x''], t'', (semanticPrimitives.Rerr (semanticPrimitives.error_result.Rraise (Conv (some ret_stamp) []))), ck'''] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec evaluate_add_to_clock [t'', ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) }), (List.map cml_read_var (List.map Prod.fst outs)).reverse, t'', semanticPrimitives.Rval val_cmls, ck'''] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ hol_have (evaluate ({ t with clock := t.clock + (ck' + (ck'' + ck''')) }) env_cml [cml_apps (Ident («namespace».Short (strcat (implode (lit "dfy_")) mname))) x.reverse] = evaluate ({ t'' with clock := t''.clock + ck''' }) ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) }) [Stuple (List.map cml_read_var (List.map Prod.fst outs))]) by_ (qpat_x_assum (∀ _, evaluate _ _ _ = _) (qspecl_then [ck'' + ck'''] mp_tac)
      \\ simp_ [GSYM Nat.add_assoc]
      \\ strip_tac
      \\ gvs [evaluate_cml_new_refs, evaluate_def, can_pmatch_all_def, pmatch_def, ret_stamp_def, semanticPrimitives.same_type_def, semanticPrimitives.same_ctor_def, has_cons_def, pat_bindings_def, mk_id_def, Nat.add_assoc])
    \\ mp_tac_spec evaluate_tup_match [({ t with clock := t.clock + (ck' + (ck'' + ck''')) }), ({ t'' with clock := t''.clock + ck''' }), env_cml, ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) }), (cml_apps (Ident («namespace».Short (strcat (implode (lit "dfy_")) mname))) x.reverse), (ast.Mat (Stuple (GENLIST (fun n => Ident («namespace».Short (cml_tup_vname n))) (LENGTH outs)).reverse) [(Pstuple (List.map Pvar (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))).reverse, Seqs x''')]), (List.map cml_read_var (List.map Prod.fst outs)), val_cmls, (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec LIST_REL_nsLookup_nsAppend_REVERSE [(GENLIST (fun n => cml_tup_vname n) (LENGTH outs)), val_cmls, env_cml.v] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec evaluate_map_var_short [({ env_cml with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP ((REVERSE (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))), val_cmls))) env_cml.v }), (GENLIST (fun n => cml_tup_vname n) (LENGTH outs)), (REVERSE val_cmls), ({ t'' with clock := t''.clock + ck''' })] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec evaluate_par_match [({ t'' with clock := t''.clock + ck''' }), ({ t'' with clock := t''.clock + ck''' }), ({ env_cml with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP ((REVERSE (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))), val_cmls))) env_cml.v }), (MAP (Ident ∘ «namespace».Short) (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))), (REVERSE val_cmls), (GENLIST (fun n => cml_tup_vname n) (LENGTH outs)), Seqs x'''] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec store_preserve_trans [m, base, t.refs, t''.refs, m', t'''.refs] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec state_rel_env_change [({ env_cml with v := «namespace».nsAppend («namespace».alist_to_ns (ZIP ((GENLIST (fun n => cml_tup_vname n) (LENGTH outs)), (REVERSE val_cmls)))) («namespace».nsAppend («namespace».alist_to_ns (ZIP ((REVERSE (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))), val_cmls))) env_cml.v) }), env_cml, m', l, s', t'''] mp_tac
    \\ (impl_tac
      >- (conj_tac
        >- (rpt strip_tac
          \\ hol_have (¬MEM n (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))) by_ (irule is_fresh_not_mem_genlist
            \\ simp_ [])
          \\ metis_tac [])
        \\ gvs []))
    \\ strip_tac
    \\ qexists_tac (ck' + (ck'' + ck'''))
    \\ qexists_tac (t''')
    \\ qexists_tac (m')
    \\ qexists_tac (r_cml)
    \\ hol_have (GENLIST (fun n => Pvar (cml_tup_vname n)) (LENGTH outs) = List.map Pvar (GENLIST (fun n => cml_tup_vname n) (LENGTH outs)) ∧ (GENLIST (fun n => Ident («namespace».Short (cml_tup_vname n))) (LENGTH outs)) = List.map (Ident ∘ «namespace».Short) (GENLIST (fun n => cml_tup_vname n) (LENGTH outs))) by_ (simp_ [MAP_GENLIST, Function.comp_def])
    \\ gvs [cml_state_preserved_def])
  >- (mp_tac_spec correct_from_exp_snd [st, env, args, s₁, exp_result.Rval in_vs, t, env_cml, x, m, l] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ (namedCases_on rs_cml ["cml_vs", "er"])
    \\ gvs [exp_ress_rel_def]
    \\ mp_tac_spec callable_rel_inversion [env.prog, mname, reclos] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ drule_all find_recfun_some
    \\ strip_tac
    \\ imp_res_tac evaluate_exps_length
    \\ gvs [set_up_call_def, safe_zip_def, AllCaseEqs, from_member_decl_def, set_up_cml_fun_def, oneline bind_def]
    \\ hol_have (t'.clock ≠ 0) by_ (gvs [state_rel_def, restore_caller_def])
    \\ mp_tac_spec evaluate_method_call [t, t', env_cml, env', x, cml_vs, ck, strcat (implode (lit "dfy_")) mname, cml_param, cml_body, cml_new_refs (List.map Prod.fst outs) (x''.Handle [(Pcon (some («namespace».mk_id [] (implode (lit "Return")))) [], Stuple (List.map cml_read_var (List.map Prod.fst outs)))]), cml_funs, List.map Prod.fst ins] mp_tac
    \\ (impl_tac
      >- (gvs [ALL_DISTINCT_APPEND]
        \\ metis_tac []))
    \\ strip_tac
    \\ hol_have (∃ a b c, lit "dfy_" = CHR 100 :: a ∧ lit "v" = CHR 118 :: b ∧ lit "int_to_string" = CHR 105 :: c) by_ (qexists_tac (TL (lit "dfy_"))
      \\ qexists_tac (TL (lit "v"))
      \\ qexists_tac (TL (lit "int_to_string"))
      \\ EVAL_TAC)
    \\ (rpt strip_tac)
    \\ hol_have (CHR 100 ≠ CHR 118 ∧ CHR 105 ≠ CHR 118 ∧ CHR 118 ≠ CHR 100 ∧ CHR 118 ≠ CHR 105) by_ (EVAL_TAC)
    \\ hol_have (∀ n, isPrefix (implode (lit "dfy_")) n ∨ n = implode (lit "int_to_string") → ¬MEM n (List.map Prod.fst ins) ∧ ¬MEM n (List.map Prod.fst outs) ∧ n ≠ implode []) by_ (rpt strip_tac
      \\ hol_have (¬is_fresh n ∧ n ≠ implode []) by_ (gvs [is_fresh_def, isprefix_thm, implode_def]
        \\ (namedCases_on (mlstring.explode n) ["", "ch chs"])
        \\ gvs [isPREFIX]
        \\ strip_tac
        \\ gvs [explode_implode])
      \\ gvs [EVERY_MEM]
      \\ metis_tac [])
    \\ hol_have (∀ n, isPrefix (implode (lit "dfy_")) n ∨ n = implode (lit "int_to_string") → «namespace».nsLookup ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) }).v («namespace».Short n) = «namespace».nsLookup (build_rec_env cml_funs env' env'.v) («namespace».Short n)) by_ (rpt strip_tac
      \\ simp_ [not_mem_nslookup_add_refs_to_env])
    \\ hol_have (env_rel env ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) })) by_ (qpat_x_assum (env_rel env env_cml) mp_tac
      \\ simp_ [env_rel_def, cml_int_to_string_name_def]
      \\ strip_tac
      \\ conj_tac
      >- (mp_tac_spec nslookup_build_rec_env_int_to_string [env.prog, cml_funs, env', clos_env] mp_tac
        \\ (impl_tac
          >- (gvs []))
        \\ strip_tac
        \\ qexists_tac (clos_env)
        \\ gvs [cml_int_to_string_name_def])
      \\ rpt strip_tac
      \\ first_x_assum drule
      \\ strip_tac
      \\ hol_have (isPrefix (implode (lit "dfy_")) (strcat (implode (lit "dfy_")) name)) by_ (simp_ [isprefix_thm, strcat_def, concat_def, implode_def])
      \\ mp_tac_spec nslookup_build_rec_env_reclos [name, env.prog, member, cml_funs, env', clos_env, env'.v] mp_tac
      \\ (impl_tac
        >- (gvs []))
      \\ strip_tac
      \\ gvs [])
    \\ hol_have (state_rel m (mk_locals_map (APPEND (List.map Prod.fst ins) (List.map Prod.fst outs)) (LENGTH t'.refs)) (dafny_evaluate.dec_clock { s₁ with locals := (APPEND (ZIP (List.map Prod.fst outs, REPLICATE (LENGTH outs) none)).reverse (ZIP (List.map Prod.fst ins, List.map some in_vs)).reverse), locals_old := (APPEND (ZIP (List.map Prod.fst outs, REPLICATE (LENGTH outs) none)).reverse (ZIP (List.map Prod.fst ins, List.map some in_vs)).reverse), locals_prev := (APPEND (ZIP (List.map Prod.fst outs, REPLICATE (LENGTH outs) none)).reverse (ZIP (List.map Prod.fst ins, List.map some in_vs)).reverse), heap_old := s₁.heap, heap_prev := s₁.heap }) ({ t' with clock := t'.clock - 1, refs := (APPEND (APPEND t'.refs (MAP Refv cml_vs)) (REPLICATE (LENGTH outs) (Refv (Litv (IntLit (int_of_num 0)))))) }) ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) })) by_ (mp_tac_spec locals_mk_locals_map_ins_outs [ins, outs, m, in_vs, cml_vs, t', { env' with v := call_v }] mp_tac
      \\ (impl_tac
        >- (gvs []))
      \\ strip_tac
      \\ hol_have (s₁.clock = t'.clock ∧ array_rel m s₁.heap t'.refs) by_ (qpat_x_assum (state_rel m l s₁ t' env_cml) mp_tac
        \\ simp_ [state_rel_def])
      \\ mp_tac_spec array_rel_append [m, s₁.heap, t'.refs, (MAP Refv cml_vs)] mp_tac
      \\ (impl_tac
        >- (gvs []))
      \\ strip_tac
      \\ mp_tac_spec array_rel_append [m, s₁.heap, (APPEND t'.refs (MAP Refv cml_vs)), (REPLICATE (LENGTH outs) (Refv (Litv (IntLit (int_of_num 0)))))] mp_tac
      \\ (impl_tac
        >- (gvs []))
      \\ strip_tac
      \\ rewrite_tac [state_rel_def]
      \\ gvs [dafny_evaluate.dec_clock_def, List.reverse_append])
    \\ hol_have (base_at_most (LENGTH t'.refs) (APPEND (APPEND t'.refs (MAP Refv cml_vs)) (REPLICATE (LENGTH outs) (Refv (Litv (IntLit (int_of_num 0)))))) (mk_locals_map (APPEND (List.map Prod.fst ins) (List.map Prod.fst outs)) (LENGTH t'.refs))) by_ (simp_ [base_at_most_def]
      \\ rpt strip_tac
      \\ imp_res_tac FRANGE_mk_locals_map
      \\ gvs [])
    \\ hol_have (no_shadow (LIST_TO_SET (List.map Prod.fst (dafny_evaluate.dec_clock { s₁ with locals := (APPEND (ZIP (List.map Prod.fst outs, REPLICATE (LENGTH outs) none)).reverse (ZIP (List.map Prod.fst ins, List.map some in_vs)).reverse), locals_old := (APPEND (ZIP (List.map Prod.fst outs, REPLICATE (LENGTH outs) none)).reverse (ZIP (List.map Prod.fst ins, List.map some in_vs)).reverse), locals_prev := (APPEND (ZIP (List.map Prod.fst outs, REPLICATE (LENGTH outs) none)).reverse (ZIP (List.map Prod.fst ins, List.map some in_vs)).reverse), heap_old := s₁.heap, heap_prev := s₁.heap }).locals)) body ∧ no_assert_stmt body) by_ (hol_have (∀ xs : List mlstring, LIST_TO_SET xs.reverse = LIST_TO_SET xs) by_ (rpt strip_tac
        \\ simp_ [LIST_TO_SET, EXTENSION, IN, List.mem_reverse])
      \\ gvs [dafny_evaluate.dec_clock_def, no_assert_member_def, MAP_REVERSE, MAP_ZIP]
      \\ hol_have (UNION (LIST_TO_SET (List.map Prod.fst outs)) (LIST_TO_SET (List.map Prod.fst ins)) = UNION (LIST_TO_SET (List.map Prod.fst ins)) (LIST_TO_SET (List.map Prod.fst outs))) by_ (metis_tac [UNION_COMM])
      \\ gvs [])
    \\ qpat_x_assum (∀ _ _ _ _ _ _ _, _ → _) (qspecl_then [0, ({ t' with clock := t'.clock - 1, refs := (APPEND (APPEND t'.refs (MAP Refv cml_vs)) (REPLICATE (LENGTH outs) (Refv (Litv (IntLit (int_of_num 0)))))) }), ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) }), x'', m, (mk_locals_map (APPEND (List.map Prod.fst ins) (List.map Prod.fst outs)) (LENGTH t'.refs)), LENGTH t'.refs] mp_tac)
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ (namedCases_on r_cml ["vs", "er"])
    \\ gvs [stmt_res_rel_def]
    \\ every_case_tac
    \\ gvs []
    \\ qpat_x_assum (∀ _, evaluate _ _ _ = _) (qspecl_then [ck''] mp_tac)
    \\ strip_tac
    \\ hol_have (evaluate { t with clock := t.clock + (ck' + ck'') } env_cml [cml_apps (Ident («namespace».Short (strcat (implode (lit "dfy_")) mname))) x.reverse] = (t'', semanticPrimitives.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error))) by_ (gvs [evaluate_cml_new_refs, evaluate_def, Nat.add_assoc])
    \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, (FRANGE m), base] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ drule_all store_preserve_decat
    \\ strip_tac
    \\ drule_all store_preserve_decat
    \\ strip_tac
    \\ imp_res_tac store_preserve_all_length
    \\ mp_tac_spec store_preserve_weaken_base [(FRANGE m), (LENGTH t'.refs), t'.refs, t''.refs, base] mp_tac
    \\ (impl_tac
      >- (gvs [base_at_most_def]))
    \\ strip_tac
    \\ mp_tac_spec store_preserve_trans [m, base, t.refs, t'.refs, m, t''.refs] mp_tac
    \\ (impl_tac
      >- (gvs [is_extension_same]))
    \\ strip_tac
    \\ mp_tac_spec state_rel_restore_caller1 [m, l, s₁, t', env_cml, m', (mk_locals_map (APPEND (List.map Prod.fst ins) (List.map Prod.fst outs)) (LENGTH t'.refs)), st₁', t'', ({ env' with v := add_refs_to_env (add_refs_to_env call_v (List.map Prod.fst ins) (LENGTH t'.refs)) (List.map Prod.fst outs) (LENGTH t'.refs + LENGTH cml_vs) })] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec is_extension_decat [(APPEND t'.refs (MAP Refv cml_vs)), (REPLICATE (LENGTH outs) (Refv (Litv (IntLit (int_of_num 0))))), m, m'] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec is_extension_decat [t'.refs, (MAP Refv cml_vs), m, m'] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ mp_tac_spec is_extension_weaken [t'.refs, m, m', t.refs] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ qexists_tac (ck' + ck'')
    \\ qexists_tac (t'')
    \\ qexists_tac (m')
    \\ qexists_tac (semanticPrimitives.Rerr (semanticPrimitives.error_result.Rabort semanticPrimitives.abort.Rtimeout_error))
    \\ gvs [evaluate_def, stmt_res_rel_def, cml_state_preserved_def])
  >- (mp_tac_spec correct_from_exp_snd [st, env, args, s₁, exp_result.Rerr err, t, env_cml, x, m, l] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ (namedCases_on rs_cml ["vs", "er"])
    \\ gvs [exp_ress_rel_def]
    \\ hol_have (¬x = []) by_ (strip_tac
      \\ gvs [evaluate_exp_def])
    \\ mp_tac_spec evaluate_Apps_Rerr [x, Ident («namespace».Short (strcat (implode (lit "dfy_")) mname)), { t with clock := t.clock + ck }, env_cml, t', er] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ qexists_tac (ck)
    \\ qexists_tac (t')
    \\ qexists_tac (m)
    \\ qexists_tac (semanticPrimitives.Rerr er)
    \\ mp_tac_spec store_preserve_all_weaken [t.refs, t'.refs, (FRANGE m), base] mp_tac
    \\ (impl_tac
      >- (gvs []))
    \\ strip_tac
    \\ gvs [cml_apps_apps, evaluate_def, stmt_res_rel_def, SUBMAP_REFL, is_extension_same]
    \\ every_case_tac
    \\ gvs []))

/- HOL4: helper, `correct_from_stmt[Return]` -/
theorem correct_from_stmt_Return {ffi : Type} [Nonempty ffi] (st : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) :
    from_stmt_ok ffi st env (statement.Return) := by
  hol4 ⟨⟩ (unfold from_stmt_ok
  \\ rpt strip_tac
  \\ gvs [evaluate_stmt_def, from_stmt_def, mk_id_def, evaluate_def, do_con_check_def, env_rel_def, has_cons_def, build_conv_def]
  \\ qexists_tac (0)
  \\ qexists_tac (m)
  \\ rewrite_tac [clock_add_zero]
  \\ gvs [store_preserve_same, is_extension_same, cml_state_preserved_refl])

/- HOL4: helper, `correct_from_stmt` for every statement -/
theorem correct_from_stmt_all {ffi : Type} [Nonempty ffi] : ∀ (s : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (stmt : statement), from_stmt_ok ffi s env stmt := by
  hol4 ⟨⟩ (recInduct evaluate_stmt_ind
  \\ rpt conj_tac
  \\ rpt strip_tac
  >- (match_mp_tac correct_from_stmt_Skip
      \\ metis_tac [])
  >- (match_mp_tac correct_from_stmt_Assert
      \\ metis_tac [])
  >- (match_mp_tac correct_from_stmt_Then
      \\ metis_tac [])
  >- (match_mp_tac correct_from_stmt_If
      \\ metis_tac [])
  >- (match_mp_tac correct_from_stmt_Dec
      \\ metis_tac [])
  >- (match_mp_tac correct_from_stmt_Assign
      \\ metis_tac [])
  >- (match_mp_tac correct_from_stmt_While
      \\ metis_tac [])
  >- (match_mp_tac correct_from_stmt_Print
      \\ metis_tac [])
  >- (match_mp_tac correct_from_stmt_MetCall
      \\ metis_tac [])
  >- (match_mp_tac correct_from_stmt_Return
      \\ metis_tac []))

/- HOL4: ∀s env_dfy stmt_dfy s' r_dfy lvl t env_cml e_cml m l base.
    evaluate_stmt s env_dfy stmt_dfy = (s',r_dfy) ∧ from_stmt stmt_dfy lvl = INR e_cml ∧ state_rel m l s t env_cml ∧
    base_at_most base t.refs l ∧ env_rel env_dfy env_cml ∧ is_fresh_stmt stmt_dfy ∧
    no_shadow (set (MAP FST s.locals)) stmt_dfy ∧ no_assert_stmt stmt_dfy ∧ r_dfy ≠ Rstop (Serr Rfail) ⇒
    ∃ck t' m' r_cml.
      evaluate (t with clock := t.clock + ck) env_cml [e_cml] = (t',r_cml) ∧
      store_preserve (FRANGE m) base t.refs t'.refs ∧ state_rel m' l s' t' env_cml ∧ cml_state_preserved t t' ∧ m ⊑ m' ∧
      is_extension t.refs m m' ∧ stmt_res_rel r_dfy r_cml -/
theorem correct_from_stmt {ffi : Type} [Nonempty ffi] (s : dafny_semanticPrimitives.state) (env_dfy : dafny_semanticPrimitives.sem_env) (stmt_dfy : statement) (s' : dafny_semanticPrimitives.state) (r_dfy : stmt_result) (lvl : Nat) (t : semanticPrimitives.state ffi) (env_cml : semanticPrimitives.sem_env v) (e_cml : ast.exp) (m : fmap Nat Nat) (l : fmap mlstring Nat) (base : Nat) :
    evaluate_stmt s env_dfy stmt_dfy = (s', r_dfy) ∧
        from_stmt stmt_dfy lvl = Sum.inr e_cml ∧
          state_rel m l s t env_cml ∧
            base_at_most base (semanticPrimitives.state.refs t) l ∧
              env_rel env_dfy env_cml ∧
                is_fresh_stmt stmt_dfy ∧
                  no_shadow (LIST_TO_SET (MAP Prod.fst (dafny_semanticPrimitives.state.locals s))) stmt_dfy ∧
                    no_assert_stmt stmt_dfy ∧
                      ¬r_dfy = stmt_result.Rstop (stop.Serr dafny_semanticPrimitives.error_result.Rfail) →
      ∃ ck t' m' r_cml,
        evaluate { t with clock := semanticPrimitives.state.clock t + ck } env_cml [e_cml] = (t', r_cml) ∧
          store_preserve (FRANGE m) base (semanticPrimitives.state.refs t) (semanticPrimitives.state.refs t') ∧
            state_rel m' l s' t' env_cml ∧
              cml_state_preserved t t' ∧
                SUBMAP m m' ∧ is_extension (semanticPrimitives.state.refs t) m m' ∧ stmt_res_rel r_dfy r_cml := by
  hol4 ⟨⟩ (hol_have (from_stmt_ok ffi s env_dfy stmt_dfy) by_ (metis_tac [correct_from_stmt_all])
  \\ pop_mp
  \\ rewrite_tac [from_stmt_ok]
  \\ metis_tac [])

/- HOL4: from_member_decl member = INR cml_f ⇒ (λ(x,y,z). x) cml_f = «dfy_» ^ member_name member -/
theorem from_member_decl_name (member : member_decl) (cml_f : mlstring × mlstring × ast.exp) :
    from_member_decl member = Sum.inr cml_f →
      (let (x, (_, _)) := cml_f;
        x) =
        strcat (implode (lit "dfy_")) (member_name member) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [from_member_decl_def, oneline bind_def, set_up_cml_fun_def, AllCaseEqs]
  \\ rpt (pairarg_tac
          \\ gvs []))

/- HOL4: ∀members cml_fs. result_mmap from_member_decl members = INR cml_fs ⇒ MAP (λ(x,y,z). x) cml_fs = MAP (strcat «dfy_» ∘ member_name) members -/
theorem map_from_member_decl_name (members : List member_decl) (cml_fs : List (mlstring × mlstring × ast.exp)) :
    result_mmap from_member_decl members = Sum.inr cml_fs →
      MAP (fun (x, (_, _)) => x) cml_fs = MAP (strcat (implode (lit "dfy_")) ∘ member_name) members := by
  hol4 ⟨members cml_fs⟩ (Induct
  \\ rpt strip_tac
  \\ gvs [result_mmap_def, oneline bind_def, AllCaseEqs]
  \\ imp_res_tac from_member_decl_name
  \\ gvs [])

/- HOL4: ∀xs x. MEM («dfy_» ^ x) (MAP (λx. «dfy_» ^ x) xs) ⇔ MEM x xs -/
theorem MEM_dfy_MAP (xs : List mlstring) (x : mlstring) :
    MEM (strcat (implode (lit "dfy_")) x) (MAP (fun x => strcat (implode (lit "dfy_")) x) xs) =
      MEM x xs := by
  hol4 ⟨xs x⟩ (Induct
  \\ gvs [])

/- HOL4: ∀members cml_fs. ALL_DISTINCT (MAP member_name members) ∧ result_mmap from_member_decl members = INR cml_fs ⇒ ALL_DISTINCT (MAP (λ(x,y,z). x) cml_fs) -/
theorem ALL_DISTINCT_member_name (members : List member_decl) (cml_fs : List (mlstring × mlstring × ast.exp)) :
    ALL_DISTINCT (MAP member_name members) ∧ result_mmap from_member_decl members = Sum.inr cml_fs →
      ALL_DISTINCT (MAP (fun (x, (_, _)) => x) cml_fs) := by
  hol4 ⟨members cml_fs⟩ (Induct
  \\ rpt strip_tac
  \\ gvs [result_mmap_def, oneline bind_def, AllCaseEqs]
  \\ imp_res_tac from_member_decl_name
  \\ imp_res_tac map_from_member_decl_name
  \\ gvs []
  \\ (rename1 (from_member_decl member))
  \\ with_thm MEM_dfy_MAP (qspecl_then [MAP member_name members, member_name member] assume_tac)
  \\ gvs [MAP_MAP_o, o_DEF]
  \\ simp_ [GSYM o_DEF, GSYM MAP_MAP_o])

/- HOL4: ∀xs env_c f. check_exp_constructors env_c f ∧ EVERY (check_exp_constructors env_c) xs ⇒ check_exp_constructors env_c (Apps f xs) -/
theorem Apps_con_check (xs : List ast.exp) (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (f : ast.exp) :
    check_exp_constructors env_c f ∧ EVERY (check_exp_constructors env_c) xs → check_exp_constructors env_c (Apps f xs) := by
  hol4 ⟨xs env_c f⟩ (Induct
  \\ gvs [Apps_def, check_exp_constructors_def])

/- HOL4: ∀xs env_c body. check_exp_constructors env_c body ⇒ check_exp_constructors env_c (Funs xs body) -/
theorem Funs_con_check (xs : List mlstring) (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (body : ast.exp) :
    check_exp_constructors env_c body → check_exp_constructors env_c (Funs xs body) := by
  hol4 ⟨xs env_c body⟩ (Induct
  \\ gvs [check_exp_constructors_def, Funs_def])

/- HOL4: (∀body cml_body envc. from_exp body = INR cml_body ∧ has_cons envc ⇒ check_exp_constructors envc cml_body) ∧
  ∀bodys cml_bodys envc. map_from_exp bodys = INR cml_bodys ∧ has_cons envc ⇒ EVERY (check_exp_constructors envc) cml_bodys -/
theorem from_exp_con_check :
    (∀ (body : dafny_ast.exp) (cml_body : ast.exp) (envc : «namespace».namespace mlstring mlstring (Nat × stamp)),
        from_exp body = Sum.inr cml_body ∧ has_cons envc → check_exp_constructors envc cml_body) ∧
      ∀ (bodys : List dafny_ast.exp) (cml_bodys : List ast.exp)
        (envc : «namespace».namespace mlstring mlstring (Nat × stamp)),
        map_from_exp bodys = Sum.inr cml_bodys ∧ has_cons envc → EVERY (check_exp_constructors envc) cml_bodys := by
  hol4 ⟨⟩ (recInduct from_exp_ind
  \\ rpt conj_tac
  \\ rpt gen_tac
  >~ [(dafny_ast.exp.FunCall name args)]
  >- (simp_ [check_exp_constructors_def, from_exp_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ gvs [check_exp_constructors_def, cml_fapp_def, mk_id_def]
      \\ (rename1 (map_from_exp _ = Sum.inr cml_args))
      \\ namedCases_on (REVERSE cml_args) ["", "cml_arg cml_args'"]
      \\ gvs [check_exp_constructors_def, cml_apps_def, do_con_check_def]
      \\ irule Apps_con_check
      \\ simp_ [check_exp_constructors_def]
      \\ gvs [EVERY_REVERSE])
  >~ [(dafny_ast.exp.Lit _)]
  >- (simp_ [check_exp_constructors_def, from_exp_def]
      \\ strip_tac
      \\ gvs [check_exp_constructors_def, oneline from_lit_def, do_con_check_def, has_cons_def, AllCaseEqs])
  >~ [(dafny_ast.exp.Var _)]
  >- (simp_ [check_exp_constructors_def, from_exp_def]
      \\ strip_tac
      \\ gvs [check_exp_constructors_def, cml_read_var_def])
  >~ [(dafny_ast.exp.Exp_If _ _ _)]
  >- (simp_ [check_exp_constructors_def, from_exp_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ res_tac
      \\ gvs [check_exp_constructors_def])
  >~ [(dafny_ast.exp.UnOp _ _)]
  >- (simp_ [check_exp_constructors_def, from_exp_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ Cases_on uop
      \\ gvs [check_exp_constructors_def, from_un_op_def, do_con_check_def, has_cons_def])
  >~ [(dafny_ast.exp.BinOp _ _ _)]
  >- (simp_ [check_exp_constructors_def, from_exp_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ gvs [check_exp_constructors_def]
      \\ Cases_on bop
      \\ gvs [check_exp_constructors_def, from_bin_op_def, do_con_check_def, has_cons_def])
  >~ [(dafny_ast.exp.ArrLen _)]
  >- (simp_ [check_exp_constructors_def, from_exp_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ gvs [check_exp_constructors_def, cml_get_arr_dim_def, cml_tup_select_def, cml_tup_case_def])
  >~ [(dafny_ast.exp.ArrSel _ _)]
  >- (simp_ [check_exp_constructors_def, from_exp_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ gvs [check_exp_constructors_def, cml_get_arr_data_def, cml_tup_select_def, cml_tup_case_def])
  >~ [(map_from_exp [])]
  >- (simp_ [check_exp_constructors_def, from_exp_def])
  >~ [(map_from_exp (e::es))]
  >- (simp_ [check_exp_constructors_def, from_exp_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ gvs [check_exp_constructors_def])
  \\ simp_ [check_exp_constructors_def, from_exp_def])

/- HOL4: ∀names env_c body. check_exp_constructors env_c body ⇒ check_exp_constructors env_c (cml_new_refs names body) -/
theorem cml_new_refs_con_check (names : List mlstring) (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (body : ast.exp) :
    check_exp_constructors env_c body → check_exp_constructors env_c (cml_new_refs names body) := by
  hol4 ⟨names env_c body⟩ (Induct
  \\ gvs [check_exp_constructors_def, cml_new_refs_def])

/- HOL4: ∀rhs cml_rhs envc. from_rhs_exp rhs = INR cml_rhs ∧ has_cons envc ⇒ check_exp_constructors envc cml_rhs -/
theorem from_rhs_exp_con_check (rhs : rhs_exp) (cml_rhs : ast.exp) (envc : «namespace».namespace mlstring mlstring (Nat × stamp)) :
    from_rhs_exp rhs = Sum.inr cml_rhs ∧ has_cons envc → check_exp_constructors envc cml_rhs := by
  hol4 ⟨rhs cml_rhs envc⟩ (Induct
  \\ rpt gen_tac
  >~ [(ExpRhs e)]
  >- (simp_ [check_exp_constructors_def, from_rhs_exp_def]
      \\ rpt strip_tac
      \\ imp_res_tac from_exp_con_check
      \\ gvs [check_exp_constructors_def])
  >~ [(ArrAlloc len init)]
  >- (simp_ [check_exp_constructors_def, from_rhs_exp_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ imp_res_tac from_exp_con_check
      \\ gvs [check_exp_constructors_def, cml_alloc_arr_def, do_con_check_def]))

/- HOL4: ∀rhss cml_rhss envc. result_mmap from_rhs_exp rhss = INR cml_rhss ∧ has_cons envc ⇒ EVERY (check_exp_constructors envc) cml_rhss -/
theorem map_from_rhs_exp_con_check (rhss : List rhs_exp) (cml_rhss : List ast.exp) (envc : «namespace».namespace mlstring mlstring (Nat × stamp)) :
    result_mmap from_rhs_exp rhss = Sum.inr cml_rhss ∧ has_cons envc → EVERY (check_exp_constructors envc) cml_rhss := by
  hol4 ⟨rhss cml_rhss envc⟩ (Induct
  \\ simp_ [result_mmap_def, oneline bind_def, AllCaseEqs]
  \\ rpt strip_tac
  \\ imp_res_tac from_rhs_exp_con_check
  \\ gvs [])

/- HOL4: ∀es env. EVERY (check_exp_constructors envc) es ⇒ check_exp_constructors envc (Seqs es) -/
theorem Seqs_con_check {α : Type} [Nonempty α] (envc : «namespace».namespace mlstring mlstring (Nat × stamp)) (es : List ast.exp) (env : α) :
    EVERY (check_exp_constructors envc) es → check_exp_constructors envc (Seqs es) := by
  hol4 ⟨es env⟩ (Induct
  \\ gvs [check_exp_constructors_def, Seqs_def, do_con_check_def])

/- HOL4: assign_single lhs (Var (Short n)) = INR ass ∧ has_cons envc ⇒ check_exp_constructors envc ass -/
theorem assign_single_con_check (lhs : lhs_exp) (n : mlstring) (ass : ast.exp) (envc : «namespace».namespace mlstring mlstring (Nat × stamp)) :
    assign_single lhs (Ident («namespace».Short n)) = Sum.inr ass ∧ has_cons envc → check_exp_constructors envc ass := by
  hol4 ⟨⟩ (Cases_on lhs
  \\ simp_ [assign_single_def, oneline bind_def, AllCaseEqs]
  \\ rpt strip_tac
  \\ imp_res_tac from_exp_con_check
  \\ gvs [check_exp_constructors_def, cml_get_arr_data_def, cml_tup_select_def, cml_tup_case_def])

/- HOL4: ∀lhss ns ass envc. result_mmap2 assign_single lhss (MAP (Var ∘ Short) ns) = INR ass ∧ has_cons envc ⇒ EVERY (check_exp_constructors envc) ass -/
theorem map_assign_single_con_check (lhss : List lhs_exp) (ns : List mlstring) (ass : List ast.exp) (envc : «namespace».namespace mlstring mlstring (Nat × stamp)) :
    result_mmap2 assign_single lhss (MAP (Ident ∘ «namespace».Short) ns) = Sum.inr ass ∧ has_cons envc →
      EVERY (check_exp_constructors envc) ass := by
  hol4 ⟨lhss ns ass envc⟩ (Induct
  \\ Cases_on ns
  \\ simp_ [result_mmap2_def, oneline bind_def, AllCaseEqs]
  \\ rpt strip_tac
  \\ imp_res_tac assign_single_con_check
  \\ res_tac
  \\ gvs [])

/- HOL4: EVERY (check_exp_constructors env_c) es ⇒ check_exp_constructors env_c (Stuple es) -/
theorem Stuple_con_check (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (es : List ast.exp) :
    EVERY (check_exp_constructors env_c) es → check_exp_constructors env_c (Stuple es) := by
  hol4 ⟨⟩ (Cases_on (LENGTH es = 1)
  >- (gvs [LENGTH_EQ_1, Stuple_def])
  \\ dep_rewrite [Stuple_Tuple]
  \\ simp_ [check_exp_constructors_def, do_con_check_def])

/- HOL4: par_assign lhss cml_rhss = INR cml_body ∧ EVERY (check_exp_constructors envc) cml_rhss ∧ has_cons envc ⇒ check_exp_constructors envc cml_body -/
theorem par_assign_con_check (lhss : List lhs_exp) (cml_rhss : List ast.exp) (cml_body : ast.exp) (envc : «namespace».namespace mlstring mlstring (Nat × stamp)) :
    par_assign lhss cml_rhss = Sum.inr cml_body ∧ EVERY (check_exp_constructors envc) cml_rhss ∧ has_cons envc →
      check_exp_constructors envc cml_body := by
  hol4 ⟨⟩ (simp_ [check_exp_constructors_def, par_assign_def, oneline bind_def, AllCaseEqs]
  \\ rpt strip_tac
  \\ Cases_on (LENGTH lhss = LENGTH cml_rhss)
  \\ gvs [check_exp_constructors_def]
  \\ (conj_tac
      >- (irule Stuple_con_check
          \\ gvs [EVERY_REVERSE]))
  >- (mp_tac_spec Seqs_con_check [envc, x] mp_tac
      \\ disch_then irule
      \\ imp_res_tac map_assign_single_con_check
      \\ gvs [])
  \\ simp_ [Seqs_def, check_exp_constructors_def, do_con_check_def])

/- HOL4: to_string cml_e t = INR cml_str ∧ check_exp_constructors env_c cml_e ⇒ check_exp_constructors env_c cml_str -/
theorem to_string_con_check (cml_e : ast.exp) (t : type) (cml_str : ast.exp) (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) :
    to_string cml_e t = Sum.inr cml_str ∧ check_exp_constructors env_c cml_e → check_exp_constructors env_c cml_str := by
  hol4 ⟨⟩ (Cases_on t
  \\ simp_ [to_string_def]
  \\ rpt strip_tac
  \\ gvs [check_exp_constructors_def, cml_fapp_def, cml_apps_def, Apps_def])

/- HOL4: ∀body lvl cml_body envc. from_stmt body lvl = INR cml_body ∧ has_cons envc ⇒ check_exp_constructors envc cml_body -/
theorem from_stmt_con_check (body : statement) (lvl : Nat) (cml_body : ast.exp) (envc : «namespace».namespace mlstring mlstring (Nat × stamp)) :
    from_stmt body lvl = Sum.inr cml_body ∧ has_cons envc → check_exp_constructors envc cml_body := by
  hol4 ⟨body lvl cml_body envc⟩ (Induct
  \\ rpt gen_tac
  >~ [(statement.Skip)]
  >- (simp_ [from_stmt_def]
      \\ strip_tac
      \\ gvs [check_exp_constructors_def, do_con_check_def])
  >~ [(statement.Assert _)]
  >- (simp_ [check_exp_constructors_def, from_stmt_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ imp_res_tac from_exp_con_check
      \\ gvs [check_exp_constructors_def, do_con_check_def])
  >~ [(statement.Then _ _)]
  >- (simp_ [check_exp_constructors_def, from_stmt_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ res_tac
      \\ gvs [check_exp_constructors_def])
  >~ [(statement.If _ _ _)]
  >- (simp_ [check_exp_constructors_def, from_stmt_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ imp_res_tac from_exp_con_check
      \\ res_tac
      \\ gvs [check_exp_constructors_def])
  >~ [(statement.Return)]
  >- (simp_ [from_stmt_def]
      \\ strip_tac
      \\ gvs [check_exp_constructors_def, mk_id_def, do_con_check_def, has_cons_def])
  >~ [(statement.Dec _ _)]
  >- ((rename1 (statement.Dec lcl _))
      \\ Cases_on lcl
      \\ simp_ [check_exp_constructors_def, from_stmt_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ res_tac
      \\ (drule cml_new_refs_con_check
          \\ disch_then assume_tac)
      \\ gvs [check_exp_constructors_def])
  >~ [(statement.Assign _)]
  >- (simp_ [check_exp_constructors_def, from_stmt_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ imp_res_tac map_from_rhs_exp_con_check
      \\ imp_res_tac par_assign_con_check)
  >~ [(statement.While _ _ _ _ _)]
  >- (simp_ [check_exp_constructors_def, from_stmt_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ imp_res_tac from_exp_con_check
      \\ res_tac
      \\ gvs [check_exp_constructors_def, cml_fapp_def, cml_apps_def, mk_id_def, Apps_def, do_con_check_def])
  >~ [(statement.Print _ _)]
  >- (simp_ [check_exp_constructors_def, from_stmt_def, oneline bind_def, AllCaseEqs]
      \\ rpt strip_tac
      \\ imp_res_tac from_exp_con_check
      \\ imp_res_tac to_string_con_check
      \\ gvs [check_exp_constructors_def, cml_fapp_def, cml_apps_def, mk_id_def, Apps_def])
  >~ [(statement.MetCall _ _ _)]
  >- (simp_ [check_exp_constructors_def, from_stmt_def, oneline bind_def, AllCaseEqs, cml_tup_case_def, cml_fapp_def]
      \\ rpt strip_tac
      \\ drule par_assign_con_check
      \\ disch_then (qspecl_then [envc] mp_tac)
      \\ impl_tac
      >- (simp_ [check_exp_constructors_def, EVERY_GENLIST])
      \\ (rename1 (map_from_exp _ = Sum.inr cml_args))
      \\ gvs [check_exp_constructors_def]
      \\ Cases_on (REVERSE cml_args = [])
      >- (gvs [check_exp_constructors_def, cml_apps_def, do_con_check_def])
      \\ strip_tac
      \\ dep_rewrite [cml_apps_apps]
      \\ simp_ []
      \\ irule Apps_con_check
      \\ simp_ [check_exp_constructors_def]
      \\ imp_res_tac from_exp_con_check
      \\ gvs [EVERY_REVERSE]))

/- HOL4: ∀names env_c body. check_exp_constructors env_c body ⇒ check_exp_constructors env_c (set_up_in_refs names body) -/
theorem set_up_in_refs_con_check (names : List mlstring) (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (body : ast.exp) :
    check_exp_constructors env_c body → check_exp_constructors env_c (set_up_in_refs names body) := by
  hol4 ⟨names env_c body⟩ (Induct
  \\ gvs [check_exp_constructors_def, set_up_in_refs_def])

/- HOL4: check_exp_constructors env_c body ⇒ (λ(f,n,e). check_exp_constructors env_c e) (set_up_cml_fun n ins body) -/
theorem set_up_cml_fun_con_check {α : Type} [Nonempty α] (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (body : ast.exp) (n : mlstring) (ins : List (mlstring × α)) :
    check_exp_constructors env_c body →
      let (_, (_, e)) := set_up_cml_fun n ins body;
      check_exp_constructors env_c e := by
  hol4 ⟨⟩ (strip_tac
  \\ simp_ [check_exp_constructors_def, set_up_cml_fun_def, cml_fun_def]
  \\ (drule set_up_in_refs_con_check
      \\ disch_then assume_tac)
  \\ rpt (pairarg_tac
          \\ gvs [check_exp_constructors_def])
  \\ gvs [check_exp_constructors_def, AllCaseEqs]
  \\ irule Funs_con_check
  \\ simp_ [check_exp_constructors_def])

/- HOL4: ∀ns env_c e. EVERY (check_exp_constructors env_c) (MAP cml_read_var ns) -/
theorem MAP_cml_read_var_con_check {α : Type} [Nonempty α] (ns : List mlstring) (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (e : α) :
    EVERY (check_exp_constructors env_c) (MAP cml_read_var ns) := by
  hol4 ⟨ns env_c e⟩ (Induct
  \\ gvs [check_exp_constructors_def, cml_read_var_def])

/- HOL4: from_member_decl member = INR cml_f ∧ has_cons envc ⇒ (λ(f,n,e). check_exp_constructors envc e) cml_f -/
theorem from_member_decl_con_check (member : member_decl) (cml_f : mlstring × mlstring × ast.exp) (envc : «namespace».namespace mlstring mlstring (Nat × stamp)) :
    from_member_decl member = Sum.inr cml_f ∧ has_cons envc →
      let (_, (_, e)) := cml_f;
      check_exp_constructors envc e := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have (∀ nm (ps : List (mlstring × dafny_ast.type)) b, check_exp_constructors envc b →
        (let (_, (_, e)) := set_up_cml_fun nm ps b; check_exp_constructors envc e)) by_ (rpt strip_tac
   \\ mp_tac set_up_cml_fun_con_check
   \\ disch_then (qspecl_then [envc, b, nm, ps] mp_tac)
   \\ simp_ [])
  \\ Cases_on member
  \\ fs [from_member_decl_def, oneline bind_def, AllCaseEqs]
  \\ gvs []
  \\ first_x_assum (qspecl_then [m, l] assume_tac)
  \\ first_x_assum irule
  >- (irule cml_new_refs_con_check
      \\ simp_ [check_exp_constructors_def]
      \\ conj_tac
      >- (imp_res_tac from_stmt_con_check
          \\ simp_ [])
      \\ irule Stuple_con_check
      \\ simp_ [EVERY_MAP, cml_read_var_def, check_exp_constructors_def, EVERY_MEM])
  \\ imp_res_tac from_exp_con_check
  \\ simp_ [])

/- HOL4: ∀members cml_fs envc. result_mmap from_member_decl members = INR cml_fs ∧ has_cons envc ⇒ EVERY (λ(f,n,e). check_exp_constructors envc e) cml_fs -/
theorem map_from_member_decl_con_check (members : List member_decl) (cml_fs : List (mlstring × mlstring × ast.exp)) (envc : «namespace».namespace mlstring mlstring (Nat × stamp)) :
    result_mmap from_member_decl members = Sum.inr cml_fs ∧ has_cons envc →
      EVERY (fun (_, (_, e)) => check_exp_constructors envc e) cml_fs := by
  hol4 ⟨members cml_fs envc⟩ (Induct
  \\ simp_ [result_mmap_def, oneline bind_def, AllCaseEqs]
  \\ rpt strip_tac
  \\ imp_res_tac from_member_decl_con_check
  \\ res_tac
  \\ gvs [])

/- HOL4: ∀members reqs ens rds decrs mod body cml_funs.
    get_member_aux «Main» members = SOME (Method «Main» [] reqs ens rds decrs [] mod body) ∧ result_mmap from_member_decl members = INR cml_funs ∧
    EVERY is_fresh_member members ∧ EVERY no_shadow_method members ∧ EVERY no_assert_member members ⇒
    ∃cml_param cml_body.
      from_stmt body 0 = INR cml_body ∧ is_fresh_stmt body ∧ no_shadow ∅ body ∧ no_assert_stmt body ∧ ¬isPrefix «dfy» cml_param ∧
      cml_param ≠ cml_int_to_string_name ∧ find_recfun «dfy_Main» cml_funs = SOME (cml_param,Handle cml_body [(Pcon (SOME (Short «Return»)) [],Unit)]) -/
theorem find_recfun_main (members : List member_decl) (reqs : List dafny_ast.exp) (ens : List dafny_ast.exp) (rds : List dafny_ast.exp) (decrs : List dafny_ast.exp) (mod : List dafny_ast.exp) (body : statement) (cml_funs : List (mlstring × mlstring × ast.exp)) :
    get_member_aux (implode (lit "Main")) members =
          some (member_decl.Method (implode (lit "Main")) [] reqs ens rds decrs [] mod body) ∧
        result_mmap from_member_decl members = Sum.inr cml_funs ∧
          EVERY is_fresh_member members ∧ EVERY no_shadow_method members ∧ EVERY no_assert_member members →
      ∃ cml_param cml_body,
        from_stmt body 0 = Sum.inr cml_body ∧
          is_fresh_stmt body ∧
            no_shadow EMPTY body ∧
              no_assert_stmt body ∧
                ¬isPrefix (implode (lit "dfy")) cml_param ∧
                  ¬cml_param = cml_int_to_string_name ∧
                    find_recfun (implode (lit "dfy_Main")) cml_funs =
                      some
                        (cml_param,
                          Handle cml_body [(Pcon (some («namespace».Short (implode (lit "Return")))) [], Con none [])]) := by
  hol4 ⟨members reqs ens rds decrs mod body cml_funs⟩ (Induct
  \\ simp_ [get_member_aux_def]
  \\ rpt gen_tac
  \\ hol_have (lit "dfy_Main" = lit "dfy_" ++ lit "Main") by_ (EVAL_TAC)
  \\ reverse CASE_TAC
  >- ((rename1 (member_decl.Function m _ _ _ _ _ _))
      \\ Cases_on (m = implode (lit "Main"))
      \\ simp_ []
      \\ hol_have (¬m = implode (lit "Main")) by_
           ((CCONTR_TAC
             \\ pop_assum assume_tac)
            \\ fs [])
      \\ strip_tac
      \\ gvs [result_mmap_def, oneline bind_def, from_member_decl_def, AllCaseEqs]
      \\ simp_ [Once find_recfun_def, set_up_cml_fun_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ gvs [set_up_cml_fun_def]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ Cases_on m
      \\ qexists_tac (cml_param)
      \\ gvs [strcat_def, concat_def])
  \\ (rename1 (member_decl.Method nm _ _ _ _ _ _ _ _))
  \\ Cases_on (nm = implode (lit "Main"))
  \\ strip_tac
  \\ gvs [result_mmap_def, from_member_decl_def, oneline bind_def, AllCaseEqs]
  >- (fs [set_up_cml_fun_def, cml_fun_def, set_up_in_refs_def, cml_new_refs_def, mk_id_def, Stuple_def, Once find_recfun_def, no_assert_member_def, strcat_def, concat_def, isprefix_thm]
      \\ qpat_x_assum (implode [] = _) (gsym assume_tac)
      \\ gvs [explode_implode]
      \\ hol_have (lit "dfy" = CHR 100 :: CHR 102 :: CHR 121 :: []) by_ (rfl)
      \\ gvs [isPREFIX]
      \\ hol_have (LENGTH (lit "int_to_string") = 13) by_ (rfl)
      \\ strip_tac
      \\ gvs [])
  \\ hol_have (¬nm = implode (lit "Main")) by_
       ((CCONTR_TAC
         \\ pop_assum assume_tac)
        \\ fs [])
  \\ simp_ [set_up_cml_fun_def, Once find_recfun_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ gvs [set_up_cml_fun_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ Cases_on nm
  \\ qexists_tac (cml_param)
  \\ gvs [strcat_def, concat_def])

/- HOL4: get_member «Main» (Program members) = SOME (Method «Main» [] reqs ens rds decrs [] mod body) ∧ result_mmap from_member_decl members = INR cml_funs ∧
  EVERY is_fresh_member members ∧ EVERY no_shadow_method members ∧ EVERY no_assert_member members ⇒
  ∃cml_param cml_body.
    from_stmt body 0 = INR cml_body ∧ is_fresh_stmt body ∧ no_shadow ∅ body ∧ no_assert_stmt body ∧ ¬isPrefix «dfy» cml_param ∧
    cml_param ≠ cml_int_to_string_name ∧ find_recfun «dfy_Main» cml_funs = SOME (cml_param,Handle cml_body [(Pcon (SOME (Short «Return»)) [],Unit)]) ∧
    nsLookup (nsAppend (build_rec_env cml_funs cl_env env) env₁v) (Short «dfy_Main») = SOME (Recclosure cl_env cml_funs «dfy_Main») -/
theorem valid_main_nslookup (members : List member_decl) (reqs : List dafny_ast.exp) (ens : List dafny_ast.exp) (rds : List dafny_ast.exp) (decrs : List dafny_ast.exp) (mod : List dafny_ast.exp) (body : statement) (cml_funs : List (mlstring × mlstring × ast.exp)) (cl_env : semanticPrimitives.sem_env v) (env : «namespace».namespace mlstring mlstring v) (env₁v : «namespace».namespace mlstring mlstring v) :
    get_member (implode (lit "Main")) (program.Program members) =
          some (member_decl.Method (implode (lit "Main")) [] reqs ens rds decrs [] mod body) ∧
        result_mmap from_member_decl members = Sum.inr cml_funs ∧
          EVERY is_fresh_member members ∧ EVERY no_shadow_method members ∧ EVERY no_assert_member members →
      ∃ cml_param cml_body,
        from_stmt body 0 = Sum.inr cml_body ∧
          is_fresh_stmt body ∧
            no_shadow EMPTY body ∧
              no_assert_stmt body ∧
                ¬isPrefix (implode (lit "dfy")) cml_param ∧
                  ¬cml_param = cml_int_to_string_name ∧
                    find_recfun (implode (lit "dfy_Main")) cml_funs =
                        some
                          (cml_param,
                            Handle cml_body
                              [(Pcon (some («namespace».Short (implode (lit "Return")))) [], Con none [])]) ∧
                      «namespace».nsLookup («namespace».nsAppend (build_rec_env cml_funs cl_env env) env₁v)
                          («namespace».Short (implode (lit "dfy_Main"))) =
                        some (Recclosure cl_env cml_funs (implode (lit "dfy_Main"))) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ fs [get_member_def]
  \\ drule_all find_recfun_main
  \\ rpt strip_tac
  \\ gvs []
  \\ simp_ [nsLookup_nsAppend_some]
  \\ disj1_tac
  \\ simp_ [build_rec_env_def]
  \\ drule_all nslookup_build_rec_env_reclos_aux
  \\ hol_have (lit "dfy_Main" = lit "dfy_" ++ lit "Main") by_ (EVAL_TAC)
  \\ simp_ [strcat_def, concat_def, implode_def]
  \\ strip_tac
  \\ first_x_assum irule)

/- HOL4: ∀members. get_member_aux name members = SOME member ⇒ MEM member members -/
theorem get_member_MEM_aux (name : mlstring) (member : member_decl) (members : List member_decl) :
    get_member_aux name members = some member → MEM member members := by
  hol4 ⟨members⟩ (Induct
  \\ simp_ [get_member_aux_def]
  \\ gen_tac
  \\ CASE_TAC
  \\ CASE_TAC
  \\ simp_ [])

/- HOL4: get_member name (Program members) = SOME member ⇒ MEM member members -/
theorem get_member_MEM (name : mlstring) (members : List member_decl) (member : member_decl) :
    get_member name (program.Program members) = some member → MEM member members := by
  hol4 ⟨⟩ (simp_ [get_member_def]
  \\ strip_tac
  \\ imp_res_tac get_member_MEM_aux)

/- HOL4: helper -/
theorem nsLookup_nsAppend_left {α : Type} (e1 e2 : «namespace».namespace mlstring mlstring α) (k : «namespace».id mlstring mlstring) (x : α) :
    «namespace».nsLookup e1 k = some x → «namespace».nsLookup («namespace».nsAppend e1 e2) k = some x := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ [nsLookup_nsAppend_some])

/- HOL4: helper -/
theorem not_dfy_not_mem_funs (n : mlstring) (members : List member_decl) (cml_funs : List (mlstring × mlstring × ast.exp)) :
    result_mmap from_member_decl members = Sum.inr cml_funs ∧ (∀ x, ¬n = strcat (implode (lit "dfy_")) x) →
      ¬MEM n (MAP Prod.fst cml_funs) := by
  hol4 ⟨members cml_funs⟩ (Induct
  \\ rpt strip_tac
  \\ gvs [result_mmap_def, oneline bind_def, AllCaseEqs]
  \\ imp_res_tac from_member_decl_name
  \\ gvs []
  \\ res_tac)

/- HOL4: helper -/
theorem callable_rel_build_rec_env (name : mlstring) (prog : program) (member : member_decl) (cml_funs : List (mlstring × mlstring × ast.exp)) (env : semanticPrimitives.sem_env v) (env_v : «namespace».namespace mlstring mlstring v) :
    get_member name prog = some member ∧ result_mmap from_member_decl (dest_program prog) = Sum.inr cml_funs ∧
        ALL_DISTINCT (MAP (fun (f, (_, _)) => f) cml_funs) ∧ has_cons (semanticPrimitives.sem_env.c env) ∧
        (∃ clos_env, «namespace».nsLookup (semanticPrimitives.sem_env.v env) («namespace».Short (implode (lit "int_to_string"))) =
            some (cml_int_to_string_clos clos_env) ∧ int_to_string_env clos_env) →
      ∃ reclos, «namespace».nsLookup (build_rec_env cml_funs env env_v) («namespace».Short (strcat (implode (lit "dfy_")) name)) = some reclos ∧
        callable_rel prog name reclos := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec nslookup_build_rec_env_reclos [name, prog, member, cml_funs, env, clos_env, env_v] mp_tac
  \\ (impl_tac
      >- (simp_ []))
  \\ strip_tac
  \\ qexists_tac (reclos)
  \\ simp_ [])

/- HOL4: ∀dfy_ck prog s' r_dfy cml_decs env_cml t.
    evaluate_program dfy_ck prog = (s',r_dfy) ∧ from_program prog = INR cml_decs ∧ valid_prog prog ∧
    has_basic_cons env_cml ∧ t.clock = dfy_ck ∧ ExnStamp t.next_exn_stamp = ret_stamp ∧ r_dfy ≠ Rstop (Serr Rfail) ⇒
    ∃ck t' m' r_cml.
      evaluate_decs (t with clock := t.clock + ck) env_cml cml_decs = (t',r_cml) ∧ state_rel m' FEMPTY s' t' env_cml ∧
      stmt_res_rel r_dfy r_cml -/
theorem correct_from_program {ffi : Type} [Nonempty ffi] (dfy_ck : Nat) (prog : program) (s' : dafny_semanticPrimitives.state) (r_dfy : stmt_result) (cml_decs : List dec) (env_cml : semanticPrimitives.sem_env v) (t : semanticPrimitives.state ffi) :
    evaluate_program dfy_ck prog = (s', r_dfy) ∧
        from_program prog = Sum.inr cml_decs ∧
          valid_prog prog ∧
            has_basic_cons env_cml ∧
              semanticPrimitives.state.clock t = dfy_ck ∧
                ExnStamp (semanticPrimitives.state.next_exn_stamp t) = ret_stamp ∧
                  ¬r_dfy = stmt_result.Rstop (stop.Serr dafny_semanticPrimitives.error_result.Rfail) →
      ∃ ck t' m' r_cml,
        evaluate_decs { t with clock := semanticPrimitives.state.clock t + ck } env_cml cml_decs = (t', r_cml) ∧
          state_rel m' FEMPTY s' t' env_cml ∧ stmt_res_rel r_dfy r_cml := by
  hol4 ⟨⟩ (hol_have (implode (lit "Return") ≠ implode (lit "::") ∧ implode (lit "Return") ≠ implode (lit "[]") ∧ implode (lit "Return") ≠ implode (lit "True") ∧ implode (lit "Return") ≠ implode (lit "False")) by_
             (hol_have (LENGTH (lit "Return") = 6 ∧ LENGTH (lit "::") = 2 ∧ LENGTH (lit "[]") = 2 ∧ LENGTH (lit "True") = 4 ∧ LENGTH (lit "False") = 5) by_ (EVAL_TAC)
              \\ rpt conj_tac
              \\ strip_tac
              \\ gvs [implode_def])
  \\ rpt strip_tac
  \\ namedCases_on prog ["members"]
  \\ gvs [evaluate_program_def]
  \\ Cases_on (¬ALL_DISTINCT (MAP member_name members))
  \\ gvs []
  \\ gvs [evaluate_stmt_def, mk_env_def]
  \\ namedCases_on (get_member (implode (lit "Main")) (program.Program members)) ["", "member"]
  \\ gvs []
  \\ namedCases_on member ["n ins reqs ens rds decrs outs mod body", "_ _ _ _ _ _ _"]
  \\ gvs []
  \\ imp_res_tac get_member_some_met_name
  \\ gvs []
  \\ gvs [evaluate_exp_def, valid_prog_def, has_main_def, set_up_call_def, safe_zip_def, init_state_def]
  \\ namedCases_on (result_mmap from_member_decl members) ["e", "cml_funs"]
  \\ gvs [from_program_def, oneline bind_def]
  \\ fs [has_basic_cons_def]
  \\ hol_have (EVERY (fun x => match x with | (_, _, e) => semanticPrimitives.check_exp_constructors («namespace».nsBind (implode (lit "Return")) (0, ret_stamp) env_cml.c) e) cml_funs) by_ (irule map_from_member_decl_con_check
   \\ simp_ [has_cons_def, nsLookup_nsBind_neq, nsLookup_nsBind])
  \\ hol_have (∀ x, implode (lit "int_to_string") ≠ strcat (implode (lit "dfy_")) x) by_
       (rpt strip_tac
        \\ gvs [strcat_def, concat_def, implode_def]
        \\ hol_have (lit "dfy_" = CHR 100 :: TL (lit "dfy_") ∧ lit "int_to_string" = CHR 105 :: TL (lit "int_to_string") ∧ CHR 105 ≠ CHR 100) by_ (EVAL_TAC))
  \\ hol_have (¬MEM (implode (lit "int_to_string")) (MAP Prod.fst cml_funs)) by_
       (mp_tac_spec not_dfy_not_mem_funs [implode (lit "int_to_string"), members, cml_funs] mp_tac
        \\ disch_then irule
        \\ simp_ [])
  \\ drule_all ALL_DISTINCT_member_name
  \\ strip_tac
  \\ qpat_x_assum (ALL_DISTINCT (MAP _ cml_funs)) mp_tac
  \\ simp_ [MAP]
  \\ strip_tac
  \\ hol_have (∀ cl_env (a b c d : «namespace».namespace mlstring mlstring v), «namespace».nsLookup («namespace».nsAppend («namespace».nsAppend («namespace».nsAppend («namespace».nsAppend (build_rec_env cml_funs cl_env «namespace».nsEmpty) a) b) c) d) («namespace».Short (implode (lit "dfy_Main"))) = some (Recclosure cl_env cml_funs (implode (lit "dfy_Main")))) by_
       (rpt strip_tac
        \\ (irule nsLookup_nsAppend_left
            \\ irule nsLookup_nsAppend_left
            \\ irule nsLookup_nsAppend_left)
        \\ mp_tac_spec valid_main_nslookup [members, reqs, ens, rds, decrs, mod, body, cml_funs, cl_env, «namespace».nsEmpty, a] mp_tac
        \\ impl_tac
        >- (simp_ [])
        \\ strip_tac)
  \\ pop_mp
  \\ simp_ [build_rec_env_def]
  \\ strip_tac
  \\ drule_all find_recfun_main
  \\ strip_tac
  \\ simp_ [evaluate_decs_def, extend_dec_env_def]
  \\ simp_ [cml_dec_to_string_dlet_def, cml_dec_to_string_body_def]
  \\ simp_ [evaluate_decs_def, extend_dec_env_def]
  \\ simp_ [cml_list_def, check_exp_constructors_def, do_con_check_def, pat_bindings_def, nsLookup_nsBind_neq]
  \\ simp_ [evaluate_def, pmatch_def]
  \\ simp_ [cml_nat_to_string_dletrec_def, cml_nat_to_string_body_def]
  \\ simp_ [evaluate_decs_def, extend_dec_env_def]
  \\ simp_ [cml_list_def, check_exp_constructors_def, do_con_check_def, build_rec_env_def, nsLookup_nsBind_neq]
  \\ simp_ [cml_int_to_string_dlet_def, cml_int_to_string_body_def]
  \\ simp_ [evaluate_decs_def, extend_dec_env_def]
  \\ simp_ [cml_list_def, check_exp_constructors_def, do_con_check_def, pat_bindings_def, nsLookup_nsBind_neq]
  \\ simp_ [evaluate_def, pmatch_def]
  \\ simp_ [evaluate_decs_def, extend_dec_env_def]
  \\ simp_ []
  \\ reverse CASE_TAC
  >- (pop_mp
      \\ rewrite_tac []
      \\ metis_tac [])
  \\ simp_ [pat_bindings_def, cml_fapp_def, cml_apps_def, Apps_def, evaluate_def, check_exp_constructors_def, do_con_check_def, build_conv_def, mk_id_def, extend_dec_env_def, nsLookup_nsBind_neq]
  \\ simp_ [do_opapp_def, evaluate_def]
  \\ CASE_TAC
  >- (qpat_x_assum (_ = none) mp_tac
      \\ rewrite_tac [ite_eq_right_iff, reduceCtorEq, imp_false]
      \\ strip_tac
      \\ contradiction)
  \\ qpat_x_assum (_ = some _) mp_tac
  \\ rewrite_tac [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  \\ strip_tac
  \\ rveq
  \\ simp_ [evaluate_def, evaluate.dec_clock_def]
  \\ Cases_on (semanticPrimitives.state.clock t = 0)
  \\ gvs []
  >- (qexists_tac (0)
      \\ simp_ [evaluate_def, semanticPrimitives.combine_dec_result]
      \\ qexists_tac (FEMPTY)
      \\ simp_ [state_rel_def, array_rel_def, locals_rel_def, restore_caller_def, oEL_def, INJ_DEF, FRANGE_DEF])
  \\ namedCases_on (evaluate_stmt (dafny_evaluate.dec_clock (dafny_semanticPrimitives.state.mk (semanticPrimitives.state.clock t) [] [] [] [] [] [])) { prog := program.Program members } body) ["s r"]
  \\ gvs [OPT_MMAP_def]
  \\ qpat_abbrev_tac env2 = (semanticPrimitives.sem_env.mk («namespace».nsBind cml_param _ _) _)
  \\ mp_tac_spec correct_from_stmt [(dafny_evaluate.dec_clock (dafny_semanticPrimitives.state.mk (semanticPrimitives.state.clock t) [] [] [] [] [] [])), { prog := program.Program members }, body, s, r, 0, { t with clock := semanticPrimitives.state.clock t - 1, next_exn_stamp := semanticPrimitives.state.next_exn_stamp t + 1 }, env2, cml_body, FEMPTY, FEMPTY, LENGTH (semanticPrimitives.state.refs t)] mp_tac
  \\ impl_tac
  >- (conj_tac
      >- (gvs [dafny_evaluate.dec_clock_def])
      \\ conj_tac
      >- (simp_ [])
      \\ conj_tac
      >- (simp_ [state_rel_def, array_rel_def, locals_rel_def, LLOOKUP_def, oEL_def, dafny_evaluate.dec_clock_def, FRANGE_DEF, INJ_DEF])
      \\ conj_tac
      >- (simp_ [base_at_most_def, FRANGE_DEF])
      \\ conj_tac
      >- (unabbrev env2
          \\ simp_ [env_rel_def, has_cons_def, nsLookup_nsBind_neq, nsLookup_nsBind]
          \\ conj_tac
          >- (simp_ [nsLookup_build_rec_env, nsLookup_nsBind, cml_int_to_string_clos_def, cml_int_to_string_param_def, cml_int_to_string_body_def]
              \\ simp_ [cml_list_def, int_to_string_env_def, has_list_cons_def, nsLookup_nsBind, nsLookup_nsBind_neq, cml_nat_to_string_clos_def, cml_nat_to_string_body_def, cml_dec_to_string_clos_def, cml_dec_to_string_body_def])
          \\ rpt gen_tac
          \\ strip_tac
          \\ drule get_member_MEM
          \\ strip_tac
          \\ fs [EVERY_MEM]
          \\ hol_have (∀ x, cml_param ≠ strcat (implode (lit "dfy_")) x) by_
               (rpt strip_tac
                \\ hol_have (lit "dfy_" = lit "dfy" ++ lit "_") by_ (EVAL_TAC)
                \\ qpat_x_assum (¬isPrefix (implode (lit "dfy")) cml_param) mp_tac
                \\ gvs [isprefix_thm, strcat_def, concat_def, implode_def]
                \\ rewrite_tac [List.append_assoc, isPREFIX_APPEND])
          \\ dep_rewrite [nsLookup_nsBind_neq]
          \\ (conj_tac
              >- (simp_ []))
          \\ irule callable_rel_build_rec_env
          \\ simp_ [dest_program_def, has_cons_def, nsLookup_nsBind, nsLookup_nsBind_neq, cml_int_to_string_clos_def, cml_int_to_string_param_def, cml_int_to_string_body_def]
          \\ simp_ [cml_list_def, int_to_string_env_def, has_list_cons_def, nsLookup_nsBind, nsLookup_nsBind_neq, cml_nat_to_string_clos_def, cml_nat_to_string_body_def, cml_dec_to_string_clos_def, cml_dec_to_string_body_def])
      \\ conj_tac
      >- (simp_ [])
      \\ conj_tac
      >- (gvs [dafny_evaluate.dec_clock_def])
      \\ conj_tac
      >- (simp_ [])
      \\ strip_tac
      \\ gvs [AllCaseEqs])
  \\ strip_tac
  \\ gvs [dafny_evaluate.dec_clock_def]
  \\ qexists_tac (ck)
  \\ hol_have (t.clock + ck - 1 = t.clock - 1 + ck) by_ (decide_tac)
  \\ simp_ []
  \\ namedCases_on r ["", "stp"]
  \\ gvs []
  \\ namedCases_on stp ["", "err"]
  \\ gvs []
  \\ namedCases_on r_cml ["vs", "e"]
  \\ gvs []
  \\ namedCases_on e ["val", "ab"]
  \\ gvs [assign_values_def, can_pmatch_all_def, pmatch_def, same_type_def, ret_stamp_def, same_ctor_def, semanticPrimitives.combine_dec_result, state_rel_def, restore_caller_def, locals_rel_def, pat_bindings_def, do_con_check_def, build_conv_def]
  \\ hol_have (∃ x, array_rel x s.heap t'.refs) by_
       (qexists_tac (m')
        \\ simp_ [])
  >- (simp_ [])
  \\ Cases_on err
  \\ Cases_on ab
  \\ gvs []
  \\ qexists_tac (m')
  \\ gvs [array_rel_def, INJ_DEF])

end dafny_to_cakemlProof
