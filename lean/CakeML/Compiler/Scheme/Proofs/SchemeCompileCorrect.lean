import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Scheme.Proofs.SchemeCompileCorrectDefs
import CakeML.Compiler.Scheme.SchemeAst
import CakeML.Compiler.Scheme.SchemeSemantics
import CakeML.Compiler.Scheme.SchemeToCake
import CakeML.Compiler.Scheme.Proofs.SchemeToCakeProof
import CakeML.Semantics.Proofs.PrimSemEnv
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.Semantics
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Scheme.Proofs.SchemeToCakeEnv
import CakeML.Translator.EvaluateDec
import CakeML.Translator.MlProg
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Compiler.Scheme.Proofs.SchemeSemanticsProps
import CakeML.Basis.Pure.Mlstring
import CakeML.Hol4.Facts
import CakeML.Hol4.Lists
import CakeML.Hol4.Maps

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors scheme_ast scheme_semantics scheme_to_cake scheme_to_cakeProof primSemEnv primTypes ffi semantics evaluate evaluateProps semanticPrimitives scheme_to_cake_env evaluate_dec ml_prog ast «namespace» scheme_semanticsProps mlstring finite_map mlint namespaceProps integer basicSize wellorder semanticPrimitivesProps typeSystem typeSoundInvariants typeSysProps misc lexer_fun cmlPtreeConversion fpSem machine_ieee alist_tree semanticsProps words string alist toto mllist mlvector gcd alignment arithmetic blast bitstring bag byte combin container list pred_set rich_list llist option pair sorting relation comparison bit sptree set_sep indexedLists integer_word address path res_quan lprefix_lub location tokens ASCIInumbers gram tokenUtils typeSound mergesort regexp_compiler grammar weakening
hol4_simps weakening.weak_ns_mods_refl typeSound.v_unchanged tokenUtils.isInt_def tokenUtils.isString_def tokenUtils.isAlphaT_def tokenUtils.isSymbolT_def tokenUtils.isAlphaSym_def tokenUtils.isTyvarT_def tokenUtils.isWhitespaceT_def tokenUtils.isCharT_def tokenUtils.isWordT_def tokenUtils.isLongidT_def tokenUtils.destLongidT_def tokenUtils.destLongidT_EQ_SOME tokenUtils.destTyvarPT_def tokenUtils.destLf_def tokenUtils.destTOK_def tokenUtils.destAlphaT_def tokenUtils.destAlphaT_EQ_SOME tokenUtils.destSymbolT_def tokenUtils.destSymbolT_EQ_SOME tokenUtils.destIntT_def tokenUtils.destCharT_def tokenUtils.destStringT_def tokenUtils.destWordT_def tokenUtils.destFFIT_def tokenUtils.destREPLIDT_def gram.isLongModidT_def mlvector.toList_11 mlvector.toList_fromList mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set cmlPtreeConversion.destFFIop_def cmlPtreeConversion.ptree_ModPath_LongidT lexer_fun.read_while_EMPTY misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def typeSysProps.unchanged_tenv typeSysProps.union_decls_assoc typeSysProps.union_decls_mods typeSysProps.union_decls_empty typeSysProps.extend_dec_tenv_assoc typeSysProps.tenv_val_ok_nsEmpty typeSysProps.tenv_ctor_ok_nsEmpty typeSysProps.tenv_abbrev_ok_nsEmpty typeSysProps.tenv_ok_empty typeSysProps.tenv_ctor_ok_merge typeSysProps.bind_tvar_rewrites typeSysProps.bind_tvar0 typeSysProps.num_tvs_bind_var_list typeSysProps.num_tvs_db_merge typeSysProps.num_tvs_deBruijn_subst_tenvE typeSysProps.type_ds_empty typeSysProps.type_ds_sing typeSysProps.type_prog_empty typeSysProps.type_prog_sing typeSysProps.tenv_names_def typeSystem.t_of_def typeSystem.supported_test_def typeSystem.supported_arith_def typeSystem.supported_conversion_def semanticPrimitivesProps.with_same_v semanticPrimitivesProps.unchanged_env semanticPrimitivesProps.Boolv_11 semanticPrimitivesProps.extend_dec_env_assoc semanticPrimitivesProps.shift_lookup_def semanticPrimitivesProps.do_shift_def semanticPrimitivesProps.do_word_op_def semanticPrimitivesProps.do_word_to_int_def semanticPrimitivesProps.do_word_from_int_def semanticPrimitivesProps.lit_same_type_refl semanticPrimitivesProps.map_error_result_def semanticPrimitivesProps.map_error_result_Rtype_error semanticPrimitivesProps.map_error_result_I semanticPrimitivesProps.map_result_def semanticPrimitivesProps.map_result_Rval semanticPrimitivesProps.map_result_Rerr semanticPrimitivesProps.exc_rel_def semanticPrimitivesProps.exc_rel_raise1 semanticPrimitivesProps.exc_rel_raise2 semanticPrimitivesProps.exc_rel_type_error1 semanticPrimitivesProps.exc_rel_type_error2 semanticPrimitivesProps.exc_rel_refl semanticPrimitivesProps.result_rel_def semanticPrimitivesProps.result_rel_Rval semanticPrimitivesProps.result_rel_Rerr1 semanticPrimitivesProps.result_rel_Rerr2 semanticPrimitivesProps.result_rel_refl semanticPrimitivesProps.every_error_result_def semanticPrimitivesProps.every_result_def semanticPrimitivesProps.map_sv_def semanticPrimitivesProps.dest_Refv_def semanticPrimitivesProps.is_Refv_def semanticPrimitivesProps.sv_every_def semanticPrimitivesProps.sv_rel_def semanticPrimitivesProps.sv_rel_refl semanticPrimitivesProps.store_v_vs_def semanticPrimitivesProps.map_match_def semanticPrimitivesProps.ctors_of_tdef_def semanticPrimitivesProps.ctors_of_dec_def semanticPrimitivesProps.FV_def semanticPrimitivesProps.FV_dec_def semanticPrimitivesProps.nat_to_v_11 namespaceProps.mk_id_11 namespaceProps.id_to_mods_mk_id namespaceProps.id_to_namemods_mk_id namespaceProps.nsLookup_nsEmpty namespaceProps.nsLookupMod_nsEmpty namespaceProps.nsOpen_nil namespaceProps.nsOpen_cons namespaceProps.nsAppend_nsEmpty namespaceProps.alist_to_ns_nil namespaceProps.nsSub_nsEmpty namespaceProps.nsAll_nsEmpty namespaceProps.nsAll2_nsEmpty namespaceProps.nsDom_nsEmpty namespaceProps.nsDomMod_nsEmpty namespaceProps.nsMap_nsEmpty namespaceProps.nsBind_nsEmpty namespaceProps.alist_to_ns_cons namespaceProps.nsAppend_nsBind namespaceProps.nsAppend_alist_to_ns namespaceProps.nsAppend_assoc namespaceProps.nsLookup_nsBind namespaceProps.nsAppend_nsSing namespaceProps.nsLookup_nsSing namespaceProps.nsAll_nsSing namespaceProps.nsAll2_nsSing namespaceProps.nsMap_nsSing namespaceProps.nsLookupMod_nsSing namespaceProps.nsBind_11 namespaceProps.nsDom_nsBind namespaceProps.nsDom_nsSing namespaceProps.nsDomMod_nsBind namespaceProps.nsDomMod_nsSing namespaceProps.nsLookupMod_alist_to_ns namespaceProps.alist_to_ns_11 namespaceProps.nsDom_alist_to_ns namespaceProps.nsLookup_nsLift_append namespaceProps.nsDom_nsAppend_alist namespaceProps.eALL_T namespaceProps.nsAll_nsLift namespaceProps.nsAll2_nsLift namespaceProps.nsMap_alist_to_ns namespaceProps.nsMap_I namespaceProps.nsDomMod_alist_to_ns mlint.fromString_int_to_string mlint.fromString_toString mlint.fromNatString_toString mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def ast.every_exp_def evaluate_dec.no_ptr_eq_dec_def evaluate_dec.check_cons_dec_list_sing evaluate_dec.con_check_eqv_refl semanticPrimitives.one_con_check_def semanticPrimitives.dest_Litv_def semanticPrimitives.the_Litv_IntLit_def semanticPrimitives.the_Litv_Word8_def semanticPrimitives.the_Litv_Word64_def semanticPrimitives.the_Litv_Float64_def semanticPrimitives.the_Litv_Char_def semanticPrimitives.the_Boolv_def semanticPrimitives.num_cmp_def semanticPrimitives.int_cmp_def semanticPrimitives.str_cmp_def evaluateProps.no_ptr_eq_def evaluateProps.dest_IO_event_def evaluateProps.io_events_mono_refl evaluateProps.list_result_eq_Rval evaluateProps.list_result_eq_Rerr evaluateProps.result_rel_list_result evaluateProps.evaluate_nil evaluateProps.evaluate_decs_nil evaluateProps.do_eval_NONE evaluate.list_result_def scheme_to_cakeProof.scheme_typestamp_eq scheme_to_cakeProof.trivial_eval_def scheme_to_cakeProof.cons_trivial_eval scheme_to_cakeProof.lit_trivial_eval scheme_to_cakeProof.var_trivial_eval scheme_to_cakeProof.env_rel_FEMPTY scheme_to_cakeProof.env_rel_non_var scheme_to_cakeProof.state_ffi_trivial scheme_to_cakeProof.state_refs_trivial scheme_to_cakeProof.state_clock_trivial scheme_semantics.mut_entry_def scheme_semantics.pair_entry_def scheme_ast.every_static_scope
set_option hol4.v2 true
set_option hol4.v3 true
attribute [-simp] List.mem_map List.map_inj_left List.map_map

namespace scheme_compileCorrect
open HOL
open ast (dec every_exp)
open evaluate (evaluate_decs)
open evaluateProps (io_events_mono)
open ffi (Diverge ExtCall IO_event Success Terminate behaviour ffi_state ffiname io_event outcome)
open ml_prog (init_env init_state)
open mlstring (explode implode mlstring)
open scheme_ast (val)
open scheme_semantics (scheme_res scheme_semantics_prog)
open scheme_to_cake (codegen cps_transform cps_transform_app cps_transform_letinit cps_transform_seq static_scope_check)
open scheme_to_cakeProof (scheme_cons_env)
open scheme_to_cake_env (scheme_init scheme_to_cake_env_env_13 scheme_to_cake_env_st_1)
open semanticPrimitives (Rabort Rerr Rtimeout_error Rval abort check_exp_constructors error_result one_con_check result sem_env stamp state v)
open semantics (evaluate_prog_with_clock semantics_determ semantics_prog)

/- HOL4: helper -/
theorem check_lets (c ds) (t1 t2 t3) (ds' : List dec) :
    ds = ast.dec.Dtype ast.NoLocs t1 :: .Dtype ast.NoLocs t2 :: .Dtype ast.NoLocs t3 :: ds' →
      (let c' := «namespace».nsAppend (semanticPrimitives.build_tdefs 0 t3) («namespace».nsAppend (semanticPrimitives.build_tdefs 0 t2)
        («namespace».nsAppend (semanticPrimitives.build_tdefs 0 t1) c))
      ∀ d ∈ ds', match d with
        | .Dlet _ _ e => check_exp_constructors c' e
        | .Dletrec _ fs => EVERY (fun p => check_exp_constructors c' p.2.2) fs
        | _ => False) → IS_SOME (evaluate_dec.check_cons_dec_list c ds) := by
  rintro rfl h
  simp only [evaluate_dec.check_cons_dec_list, evaluate_dec.check_cons_dec, Option.bind_eq_bind, Option.bind_some]
  revert h
  generalize «namespace».nsAppend (semanticPrimitives.build_tdefs 0 t3) _ = c'
  intro h
  have : ∃ r, evaluate_dec.check_cons_dec_list c' ds' = some r := by
    induction ds' with
    | nil => exact ⟨_, rfl⟩
    | cons d ds ih =>
      obtain ⟨r, hr⟩ := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
      have hd := h d List.mem_cons_self
      have he : «namespace».nsAppend «namespace».nsEmpty c' = c' := by cases c'; rfl
      cases d <;> simp_all [evaluate_dec.check_cons_dec_list, evaluate_dec.check_cons_dec]
  obtain ⟨r, hr⟩ := this
  simp [hr, IS_SOME]

/- HOL4: ∀ffi po. ∃ck1 ck2.
    evaluate_decs (init_state ffi with <|ptr_eq_oracle := po; clock := ck1|>) init_env scheme_init =
    (scheme_to_cake_env_st_1 (ffi,po) with clock := ck2,Rval scheme_to_cake_env_env_13) -/
theorem scheme_init_evaluate_dec {α : Type} [Nonempty α] (ffi : ffi_state α) (po : Nat → Nat → Prop) :
    ∃ ck1 ck2,
      evaluate_decs { init_state ffi with clock := ck1, ptr_eq_oracle := po } init_env scheme_init =
        ({ scheme_to_cake_env_st_1 (ffi, po) with clock := ck2 }, Rval scheme_to_cake_env_env_13) := by
  have h : IS_SOME (evaluate_dec.check_cons_dec_list init_env.c scheme_init) := by
    refine check_lets _ _ _ _ _ _ rfl ?_
    have m : mlstring.mlit "::" = implode (lit "::") ∧ mlstring.mlit "[]" = implode (lit "[]") ∧ mlstring.mlit "True" = implode (lit "True") ∧ mlstring.mlit "False" = implode (lit "False") ∧ mlstring.mlit "Subscript" = implode (lit "Subscript") ∧ mlstring.mlit "Div" = implode (lit "Div") ∧ mlstring.mlit "Chr" = implode (lit "Chr") ∧ mlstring.mlit "Bind" = implode (lit "Bind") := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
    simp_ [m, scheme_to_cake.scheme_basis, scheme_to_cake.scheme_basis_list, scheme_to_cake.scheme_basis_app, init_env,
      EVERY, scheme_to_cake.cons_list, check_exp_constructors, semanticPrimitives.do_con_check, semanticPrimitives.build_tdefs,
      semanticPrimitives.build_constrs, MAPi, REVERSE, «namespace».nsAppend, «namespace».nsLookup, «namespace».alist_to_ns, ALOOKUP]
  obtain ⟨ck1, ck2, h1⟩ := scheme_to_cake_env.evaluate_decs_scheme_init_thm po ffi
  exact ⟨ck1, ck2, (evaluate_dec.evaluate_dec_list_eq_evaluate_decs _ _ _ () () h).symm.trans h1⟩

/- HOL4: helper (the number of arguments of each constructor) -/
theorem con_arity :
    let arity (c : List char) (k : Nat) := ∀ n, semanticPrimitives.do_con_check scheme_cons_env (some («namespace».id.Short (implode c))) n ↔ n = k
    arity (lit "[]") 0 ∧
      arity (lit "::") 2 ∧
      arity (lit "True") 0 ∧
      arity (lit "False") 0 ∧
      arity (lit "None") 0 ∧
      arity (lit "Some") 1 ∧
      arity (lit "SAdd") 0 ∧
      arity (lit "SMul") 0 ∧
      arity (lit "SMinus") 0 ∧
      arity (lit "SEqv") 0 ∧
      arity (lit "CallCC") 0 ∧
      arity (lit "Cons") 0 ∧
      arity (lit "Car") 0 ∧
      arity (lit "Cdr") 0 ∧
      arity (lit "IsNull") 0 ∧
      arity (lit "IsPair") 0 ∧
      arity (lit "SNum") 1 ∧
      arity (lit "SBool") 1 ∧
      arity (lit "Prim") 1 ∧
      arity (lit "Null") 0 ∧
      arity (lit "Wrong") 1 ∧
      arity (lit "Ex") 1 ∧
      arity (lit "Proc") 1 := by
  simp_ [scheme_to_cakeProof.scheme_cons_env_simp, semanticPrimitives.do_con_check, «namespace».nsLookup, ALOOKUP]

/- HOL4: helper (`P` goes through the program and checks each constructor) -/
theorem cps_transform_checks (P : ast.exp → Prop) :
    (∀ x, P (ast.Ident x)) ∧ (∀ l, P (ast.exp.Lit l)) ∧ (∀ x e, P (ast.exp.Fun x e) ↔ P e) ∧
        (∀ x e1 e2, P (ast.exp.Let x e1 e2) ↔ P e1 ∧ P e2) ∧ (∀ op es, P (ast.exp.App op es) ↔ EVERY P es) ∧
          (∀ e pes, P (ast.exp.Mat e pes) ↔ P e ∧ EVERY (fun pe => P pe.2) pes) ∧
            (∀ c es, P (ast.exp.Con c es) ↔ semanticPrimitives.do_con_check scheme_cons_env c (LENGTH es) ∧ EVERY P es) →
      (∀ prog k, P (cps_transform prog k)) ∧
        (∀ tfn ts es k, P tfn ∧ EVERY P ts → P (cps_transform_app tfn ts es k)) ∧
          (∀ xts bs e k, EVERY P (MAP Prod.snd xts) → P (cps_transform_letinit xts bs e k)) ∧
            ∀ k es e, P (cps_transform_seq k es e) := by
  rintro ⟨hv, hl, hf, hlet, happ, hmat, hcon⟩
  have con := con_arity
  dsimp only at con
  have hproc : ∀ xs xp ce, P ce → P (scheme_to_cake.proc_ml xs xp ce) := by
    intro xs xp ce h
    induction xs with
    | nil => cases xp <;> simp [scheme_to_cake.proc_ml, EVERY, *]
    | cons x xs ih => simp [scheme_to_cake.proc_ml, EVERY, *]
  have hpre : ∀ xs e, P e → P (scheme_to_cake.letpreinit_ml xs e) := by
    intro xs e h
    induction xs with
    | nil => exact h
    | cons x xs ih => simp [scheme_to_cake.letpreinit_ml, EVERY, *]
  have hinit : ∀ xts e, EVERY P (MAP Prod.snd xts) → P e → P (scheme_to_cake.letinit_ml xts e) := by
    intro xts e h1 h2
    induction xts with
    | nil => exact h2
    | cons x xts ih => simp [scheme_to_cake.letinit_ml, EVERY, h1.1, ih h1.2, *]
  have hlist : ∀ es, EVERY P es → P (scheme_to_cake.cons_list es) := by
    intro es h
    induction es with
    | nil => simp [scheme_to_cake.cons_list, EVERY, *]
    | cons e es ih => simp [scheme_to_cake.cons_list, EVERY, h.1, ih h.2, *]
  have h := scheme_to_cake.cps_transform.mutual_induct
    (motive1 := fun e k => P (cps_transform e k))
    (motive2 := fun xts bs e k => EVERY P (MAP Prod.snd xts) → P (cps_transform_letinit xts bs e k))
    (motive3 := fun k es e => P (cps_transform_seq k es e))
    (motive4 := fun tfn ts es k => P tfn ∧ EVERY P ts → P (cps_transform_app tfn ts es k))
  refine And.imp id (fun h => ⟨h.2.2, h.1, h.2.1⟩) (h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  case refine_1 =>
    rintro (p | n | b | _) k
    · cases p <;> simp [cps_transform, scheme_to_cake.lit_to_ml_val, EVERY, *]
    · simp [cps_transform, scheme_to_cake.lit_to_ml_val, EVERY, *]
    · by_cases b <;> simp [cps_transform, scheme_to_cake.lit_to_ml_val, EVERY, *]
    · simp [cps_transform, scheme_to_cake.lit_to_ml_val, EVERY, *]
  case refine_8 => exact fun bs e k ih => by rw [cps_transform]; exact hpre _ _ (ih trivial)
  case refine_9 => exact fun bs e k ih => by rw [cps_transform]; exact hpre _ _ ih
  case refine_10 => exact fun xts e k ih h => by rw [cps_transform_letinit]; exact hinit _ _ h ih
  case refine_11 => exact fun xts x e' bs e k ih he h => by simp [cps_transform_letinit, EVERY, *]
  case refine_14 => exact fun tfn ts e es k ih he h => by simp [cps_transform_app, EVERY, *]
  all_goals
    intros
    simp [cps_transform, cps_transform_app, cps_transform_seq, scheme_to_cake.refunc_set, EVERY,
      Hol4Facts.EVERY_REVERSE, *]

/- HOL4: (∀prog k. every_exp (one_con_check scheme_cons_env) (cps_transform prog k)) ∧
  (∀tfn ts es k.
     every_exp (one_con_check scheme_cons_env) tfn ∧ EVERY (every_exp (one_con_check scheme_cons_env)) ts ⇒
     every_exp (one_con_check scheme_cons_env) (cps_transform_app tfn ts es k)) ∧
  (∀xts bs e k.
     EVERY (every_exp (one_con_check scheme_cons_env)) (MAP SND xts) ⇒
     every_exp (one_con_check scheme_cons_env) (cps_transform_letinit xts bs e k)) ∧
  ∀k es e. every_exp (one_con_check scheme_cons_env) (cps_transform_seq k es e) -/
theorem every_one_con_check :
    (∀ (prog : scheme_ast.exp) (k : mlstring), every_exp (one_con_check scheme_cons_env) (cps_transform prog k)) ∧
      (∀ (tfn : ast.exp) (ts : List ast.exp) (es : List scheme_ast.exp) (k : mlstring),
          every_exp (one_con_check scheme_cons_env) tfn ∧ EVERY (every_exp (one_con_check scheme_cons_env)) ts →
            every_exp (one_con_check scheme_cons_env) (cps_transform_app tfn ts es k)) ∧
        (∀ (xts : List (mlstring × ast.exp)) (bs : List (mlstring × scheme_ast.exp)) (e : scheme_ast.exp) (k : mlstring),
            EVERY (every_exp (one_con_check scheme_cons_env)) (MAP Prod.snd xts) →
              every_exp (one_con_check scheme_cons_env) (cps_transform_letinit xts bs e k)) ∧
          ∀ (k : mlstring) (es : List scheme_ast.exp) (e : scheme_ast.exp),
            every_exp (one_con_check scheme_cons_env) (cps_transform_seq k es e) := by
  exact cps_transform_checks _ (by simp [every_exp, one_con_check])

/- HOL4: (∀prog k. check_exp_constructors scheme_cons_env (cps_transform prog k)) ∧
  (∀tfn ts es k.
     check_exp_constructors scheme_cons_env tfn ∧ EVERY (check_exp_constructors scheme_cons_env) ts ⇒
     check_exp_constructors scheme_cons_env (cps_transform_app tfn ts es k)) ∧
  (∀xts bs e k. EVERY (check_exp_constructors scheme_cons_env) (MAP SND xts) ⇒ check_exp_constructors scheme_cons_env (cps_transform_letinit xts bs e k)) ∧
  ∀k es e. check_exp_constructors scheme_cons_env (cps_transform_seq k es e) -/
theorem cps_transform_con_check :
    (∀ (prog : scheme_ast.exp) (k : mlstring), check_exp_constructors scheme_cons_env (cps_transform prog k)) ∧
      (∀ (tfn : ast.exp) (ts : List ast.exp) (es : List scheme_ast.exp) (k : mlstring),
          check_exp_constructors scheme_cons_env tfn ∧ EVERY (check_exp_constructors scheme_cons_env) ts →
            check_exp_constructors scheme_cons_env (cps_transform_app tfn ts es k)) ∧
        (∀ (xts : List (mlstring × ast.exp)) (bs : List (mlstring × scheme_ast.exp)) (e : scheme_ast.exp) (k : mlstring),
            EVERY (check_exp_constructors scheme_cons_env) (MAP Prod.snd xts) →
              check_exp_constructors scheme_cons_env (cps_transform_letinit xts bs e k)) ∧
          ∀ (k : mlstring) (es : List scheme_ast.exp) (e : scheme_ast.exp),
            check_exp_constructors scheme_cons_env (cps_transform_seq k es e) := by
  exact cps_transform_checks _ (by simp [check_exp_constructors])

/- HOL4: helper (the last declaration of a compiled program, which prints the result) -/
def print_res : dec :=
  let out (e : ast.exp) := ast.exp.App (ast.op.FFI (implode (lit "scheme_out")))
    [e, ast.exp.App ast.op.Aw8alloc [ast.exp.Lit (ast.lit.IntLit 0), ast.exp.Lit (ast.lit.Word8 (n2w 0))]]
  let str (s : List char) := out (ast.exp.Lit (ast.lit.StrLit (implode s)))
  let con (s : List char) := ast.pat.Pcon (some («namespace».id.Short (implode s)))
  ast.dec.Dlet ast.NoLocs ast.pat.Pany (ast.exp.Mat (ast.Ident («namespace».id.Short (implode (lit "res"))))
    [(con (lit "SNum") [ast.pat.Pvar (implode (lit "n"))], str (lit "num")),
      (con (lit "SBool") [con (lit "True") []], str (lit "#t")),
      (con (lit "SBool") [con (lit "False") []], str (lit "#f")),
      (con (lit "Ex") [ast.pat.Pvar (implode (lit "ex"))], out (ast.Ident («namespace».id.Short (implode (lit "ex"))))),
      (con (lit "Wrong") [ast.pat.Pany], str (lit "unspecified")),
      (con (lit "PairP") [ast.pat.Pany], str (lit "pair")),
      (con (lit "Null") [], str (lit "null")),
      (ast.pat.Pany, str (lit "proc"))])

/- HOL4: helper -/
theorem codegen_eq {γ : Type} (prog : scheme_ast.exp) :
    (codegen prog : γ ⊕ List dec) =
      Sum.inr (scheme_init ++ [ast.dec.Dlet ast.NoLocs (ast.pat.Pvar (implode (lit "res"))) (scheme_to_cake.compile_scheme_prog prog), print_res]) := by
  rfl

/- HOL4: helper (the environment in which `print_res` runs) -/
def res_env (mlv : v) : sem_env v :=
  { scheme_to_cake_env.scheme_to_cake_env with
    v := «namespace».nsBind (implode (lit "res")) mlv scheme_to_cake_env.scheme_to_cake_env.v }

/- HOL4: helper (the continuation in which a program starts) -/
def start_cont : v :=
  semanticPrimitives.v.Closure scheme_to_cake_env.scheme_to_cake_env (implode (lit "t")) (ast.Ident («namespace».id.Short (implode (lit "t"))))

/- HOL4: helper (the environment in which a program starts) -/
def start_env : sem_env v :=
  { scheme_to_cake_env.scheme_to_cake_env with
    v := «namespace».nsBind (implode (lit "k")) start_cont scheme_to_cake_env.scheme_to_cake_env.v }

/- HOL4: helper -/
theorem start_rel {α : Type} [Nonempty α] (prog : scheme_ast.exp) (st : state α) (var : mlstring) :
    scheme_ast.static_scope EMPTY prog →
      scheme_semanticsProps.valid_state [] [] (scheme_semantics.e_or_v.Exp FEMPTY prog) ∧
        scheme_to_cakeProof.cps_rel st (scheme_semantics.e_or_v.Exp FEMPTY prog) var start_env start_cont
            (cps_transform prog (implode (lit "k"))) ∧
          scheme_to_cakeProof.cont_rel [] start_cont := by
  intro h
  have he : scheme_to_cakeProof.scheme_env start_env := by
    rw [start_env, scheme_to_cakeProof.scheme_env_sub _ _ _ _ (by simp_ [scheme_to_cakeProof.scheme_runtime_funs_def])]
    exact scheme_to_cakeProof.basis_scheme_env
  refine ⟨.rule2 _ _ _ _ ⟨?_, .rule10 _, ?_, ?_⟩, .rule2 _ _ _ _ _ _ ⟨?_, he, .rule1 _ _ ?_⟩, .rule9 _ scheme_to_cakeProof.basis_scheme_env⟩
  · simp_ []
  · simp_ [scheme_semanticsProps.can_lookup_cases, FEVERY_FEMPTY]
  · simp_ []
  · simp only [start_env]
    cases scheme_to_cake_env.scheme_to_cake_env.v
    simp [«namespace».nsBind, «namespace».nsLookup, ALOOKUP]
  · simp_ [FEVERY_FEMPTY]

/- HOL4: helper (a compiled program first runs `scheme_init`, then the translated program, then `print_res`) -/
theorem evaluate_compiled {α : Type} [Nonempty α] (ffi : ffi_state α) (po : Nat → Nat → Prop) :
    ∃ ck1 ck2, ∀ (k : Nat) (prog : scheme_ast.exp) (st st' : state α) (mlv : v) (e : sem_env v) (err : semanticPrimitives.error_result v),
      let start := evaluate.evaluate { scheme_to_cake_env_st_1 (ffi, po) with clock := ck2 + k } start_env
        [cps_transform prog (implode (lit "k"))]
      let run := evaluate_decs { init_state ffi with clock := ck1 + k, ptr_eq_oracle := po } init_env
        (scheme_init ++ [ast.dec.Dlet ast.NoLocs (ast.pat.Pvar (implode (lit "res"))) (scheme_to_cake.compile_scheme_prog prog), print_res])
      (start = (st, Rval [mlv]) →
          evaluate_decs st (res_env mlv) [print_res] = (st', Rval e) → ∃ e', run = (st', Rval e')) ∧
        (start = (st, Rerr err) → run = (st, Rerr err)) := by
  obtain ⟨ck1, ck2, h⟩ := scheme_init_evaluate_dec ffi po
  refine ⟨ck1, ck2, fun k prog st st' mlv e err => ?_⟩
  have h1 := evaluateProps.evaluate_decs_add_to_clock _ _ _ _ _ k ⟨h, by simp⟩
  have hc : check_exp_constructors (semanticPrimitives.extend_dec_env scheme_to_cake_env_env_13 init_env).c
      (scheme_to_cake.compile_scheme_prog prog) := by
    rw [show (semanticPrimitives.extend_dec_env scheme_to_cake_env_env_13 init_env).c = scheme_cons_env from
      scheme_to_cakeProof.basis_scheme_env.1]
    simp_ [scheme_to_cake.compile_scheme_prog, check_exp_constructors_def, cps_transform_con_check]
  have hs : ∀ s : state α, evaluate.evaluate s (semanticPrimitives.extend_dec_env scheme_to_cake_env_env_13 init_env)
      [scheme_to_cake.compile_scheme_prog prog] = evaluate.evaluate s start_env [cps_transform prog (implode (lit "k"))] := by
    intro s
    simp [scheme_to_cake.compile_scheme_prog, evaluate.evaluate_def, «namespace».nsOptBind]
    rfl
  dsimp only
  rw [evaluateProps.evaluate_decs_append, h1]
  constructor
  · intro h2 h3
    dsimp only
    rw [evaluateProps.evaluate_decs_cons, evaluate_decs, if_pos ⟨by simp [ast.pat_bindings, ALL_DISTINCT], hc⟩, hs, h2]
    dsimp only [semanticPrimitives.pmatch, HD]
    have h3 : evaluate_decs st (semanticPrimitives.extend_dec_env
        { v := «namespace».alist_to_ns [(implode (lit "res"), mlv)], c := «namespace».nsEmpty }
        (semanticPrimitives.extend_dec_env scheme_to_cake_env_env_13 init_env)) [print_res] = (st', Rval e) := h3
    rw [h3]
    exact ⟨_, rfl⟩
  · intro h2
    dsimp only
    rw [evaluateProps.evaluate_decs_cons, evaluate_decs, if_pos ⟨by simp [ast.pat_bindings, ALL_DISTINCT], hc⟩, hs, h2]
    rfl

/- HOL4: helper (a call of the output function) -/
theorem evaluate_out (st : state Unit) (env : sem_env v) (e : ast.exp) (s : mlstring) :
    st.ffi = scheme_out_oracle →
      (∀ st : state Unit, evaluate.evaluate st env [e] = (st, Rval [semanticPrimitives.v.Litv (ast.lit.StrLit s)])) →
        ∃ st', evaluate.evaluate st env [ast.exp.App (ast.op.FFI (implode (lit "scheme_out")))
              [e, ast.exp.App ast.op.Aw8alloc [ast.exp.Lit (ast.lit.IntLit 0), ast.exp.Lit (ast.lit.Word8 (n2w 0))]]] =
            (st', Rval [semanticPrimitives.v.Conv none []]) ∧
          st'.ffi.io_events = [IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (explode s)) []] := by
  intro hf he
  have h1 : ∀ refs : List (semanticPrimitives.store_v v), semanticPrimitives.do_app (refs, scheme_out_oracle) ast.op.Aw8alloc
      [semanticPrimitives.v.Litv (ast.lit.IntLit 0), semanticPrimitives.v.Litv (ast.lit.Word8 (n2w 0))] =
        some ((refs ++ [semanticPrimitives.store_v.W8array []], scheme_out_oracle), Rval (semanticPrimitives.v.Loc True (LENGTH refs))) := by
    intro refs
    have h0 : Num (ABS (I 0)) = 0 :=
      Int.ofNat_inj.mp (Classical.epsilon_spec (p := fun k : Nat => (0 : Int) = k) ⟨0, rfl⟩).symm
    delta semanticPrimitives.do_app
    simp [semanticPrimitives.store_alloc, h0, REPLICATE]
  have h2 : ∀ refs : List (semanticPrimitives.store_v v), ∃ refs', semanticPrimitives.do_app
      (refs ++ [semanticPrimitives.store_v.W8array []], scheme_out_oracle) (ast.op.FFI (implode (lit "scheme_out")))
      [semanticPrimitives.v.Litv (ast.lit.StrLit s), semanticPrimitives.v.Loc True (LENGTH refs)] =
        some ((refs', { scheme_out_oracle with
          io_events := [IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (explode s)) []] }),
          Rval (semanticPrimitives.v.Conv none [])) := by
    intro refs
    have hel : EL (LENGTH refs) (refs ++ [semanticPrimitives.store_v.W8array []]) = semanticPrimitives.store_v.W8array [] := by
      induction refs with
      | nil => rfl
      | cons x xs ih => exact ih
    delta semanticPrimitives.do_app
    simp [semanticPrimitives.store_lookup, hel, ffi.call_FFI, scheme_out_oracle, semanticPrimitives.store_assign,
      semanticPrimitives.store_v_same_type, LENGTH, ZIP, show lit "scheme_out" ≠ [] by simp [lit]]
  obtain ⟨refs', h2⟩ := h2 st.refs
  simp [evaluate.evaluate_def, he, h1, h2, HD, hf, evaluate.list_result]

/- HOL4: helper (the constructors that `print_res` looks up) -/
theorem con_stamps :
    let stamp (c : List char) (n k i : Nat) := «namespace».nsLookup scheme_cons_env («namespace».id.Short (implode c)) =
      some (n, semanticPrimitives.stamp.TypeStamp (implode c) k i)
    stamp (lit "SNum") 1 4 0 ∧ stamp (lit "SBool") 1 4 1 ∧ stamp (lit "True") 0 0 1 ∧ stamp (lit "False") 0 0 0 ∧
      stamp (lit "Ex") 1 4 6 ∧ stamp (lit "Wrong") 1 4 5 ∧ stamp (lit "PairP") 1 4 4 ∧ stamp (lit "Null") 0 4 3 ∧ stamp (lit "Prim") 1 4 2 ∧
        stamp (lit "Proc") 1 4 7 ∧ stamp (lit "Throw") 1 4 8 := by
  simp_ [scheme_to_cakeProof.scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]

/- HOL4: helper (a declaration that looks at the result of the program) -/
theorem evaluate_mat_res (st : state Unit) (x : v) (pes : List (ast.pat × ast.exp)) :
    check_exp_constructors scheme_cons_env (ast.exp.Mat (ast.Ident («namespace».id.Short (implode (lit "res")))) pes) →
      evaluate_decs st (res_env x) [ast.dec.Dlet ast.NoLocs ast.pat.Pany (ast.exp.Mat (ast.Ident («namespace».id.Short (implode (lit "res")))) pes)] =
        if semanticPrimitives.can_pmatch_all scheme_cons_env st.refs (MAP Prod.fst pes) x then
          (match evaluate.evaluate_match st (res_env x) x pes semanticPrimitives.bind_exn_v with
          | (st', Rval _) => (st', Rval { v := «namespace».nsEmpty, c := «namespace».nsEmpty })
          | (st', Rerr e) => (st', Rerr e))
        else (st, Rerr (Rabort semanticPrimitives.Rtype_error)) := by
  intro h
  have hc : (res_env x).c = scheme_cons_env := scheme_to_cakeProof.basis_scheme_env.1
  have hl : «namespace».nsLookup (res_env x).v («namespace».id.Short (implode (lit "res"))) = some x := by
    simp only [res_env]
    cases scheme_to_cake_env.scheme_to_cake_env.v
    simp [«namespace».nsBind, «namespace».nsLookup, ALOOKUP]
  rw [evaluate_decs, if_pos ⟨by simp [ALL_DISTINCT, ast.pat_bindings], hc ▸ h⟩]
  simp only [evaluate.evaluate_def, hl, HD, hc]
  by_cases hp : semanticPrimitives.can_pmatch_all scheme_cons_env st.refs (MAP Prod.fst pes) x
  · rw [if_pos hp, if_pos hp]
    rcases evaluate.evaluate_match st (res_env x) x pes semanticPrimitives.bind_exn_v with ⟨st', _ | _⟩ <;> rfl
  · rw [if_neg hp, if_neg hp]

/- HOL4: helper (what `print_res` does with the value of the program) -/
theorem print_value (st : state Unit) (x : val) (mlv : v) :
    st.ffi = scheme_out_oracle → scheme_to_cakeProof.ml_v_vals x mlv →
      ∃ st' e, evaluate_decs st (res_env mlv) [print_res] = (st', Rval e) ∧ st'.ffi.io_events = [v_to_string x] := by
  intro hf hv
  obtain ⟨f, h1⟩ := Classical.skolem.1 fun env => Classical.skolem.1 fun s =>
    evaluate_out st env (ast.exp.Lit (ast.lit.StrLit s)) s hf (by simp [evaluate.evaluate_def])
  have hc : ∀ x, (res_env x).c = scheme_cons_env := fun x => scheme_to_cakeProof.basis_scheme_env.1
  have hs := con_stamps
  dsimp only at hs
  simp only [print_res]
  rw [evaluate_mat_res _ _ _ (by simp [check_exp_constructors, EVERY, semanticPrimitives.do_con_check, hs, LENGTH])]
  cases hv
  case rule1 b mlb h =>
    cases h <;>
    simp [scheme_to_cakeProof.scheme_typestamp, THE, hs, hc, semanticPrimitives.can_pmatch_all, semanticPrimitives.pmatch, semanticPrimitives.pmatch_list, evaluate.evaluate_match, MAP,
      semanticPrimitives.same_type, semanticPrimitives.same_ctor, ast.pat_bindings, ast.pats_bindings, ALL_DISTINCT, h1, v_to_string, LENGTH, mlstring.explode_implode]
  all_goals
    simp [scheme_to_cakeProof.scheme_typestamp, THE, hs, hc, semanticPrimitives.can_pmatch_all, semanticPrimitives.pmatch, semanticPrimitives.pmatch_list, evaluate.evaluate_match, MAP,
      semanticPrimitives.same_type, semanticPrimitives.same_ctor, ast.pat_bindings, ast.pats_bindings, ALL_DISTINCT, h1, v_to_string, LENGTH, mlstring.explode_implode]

/- HOL4: helper (what `print_res` does with the message of an exception) -/
theorem print_exception (st : state Unit) (s : mlstring) :
    st.ffi = scheme_out_oracle →
      ∃ st' e, evaluate_decs st (res_env (semanticPrimitives.v.Conv (some (scheme_to_cakeProof.scheme_typestamp (implode (lit "Ex"))))
          [semanticPrimitives.v.Litv (ast.lit.StrLit s)])) [print_res] = (st', Rval e) ∧
        st'.ffi.io_events = [IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (explode s)) []] := by
  intro hf
  have hc := scheme_to_cakeProof.basis_scheme_env.1
  obtain ⟨f, h1⟩ := Classical.skolem.1 fun e => evaluate_out st
    { v := «namespace».nsAppend («namespace».alist_to_ns [(implode (lit "ex"), semanticPrimitives.v.Litv (ast.lit.StrLit s))]) e, c := scheme_cons_env }
    (ast.Ident («namespace».id.Short (implode (lit "ex")))) s hf (by
      cases e; simp [evaluate.evaluate_def, «namespace».nsAppend, «namespace».alist_to_ns, «namespace».nsLookup, ALOOKUP])
  have hc : ∀ x, (res_env x).c = scheme_cons_env := fun x => scheme_to_cakeProof.basis_scheme_env.1
  have hs := con_stamps
  dsimp only at hs
  simp only [print_res]
  rw [evaluate_mat_res _ _ _ (by simp [check_exp_constructors, EVERY, semanticPrimitives.do_con_check, hs, LENGTH])]
  simp [scheme_to_cakeProof.scheme_typestamp, THE, hs, hc, semanticPrimitives.can_pmatch_all, semanticPrimitives.pmatch, semanticPrimitives.pmatch_list, evaluate.evaluate_match, MAP,
      semanticPrimitives.same_type, semanticPrimitives.same_ctor, ast.pat_bindings, ast.pats_bindings, ALL_DISTINCT, LENGTH, h1]

/- HOL4: ∀prog cml_prog v st env po.
    scheme_semantics_prog prog (STerminate v) ∧ static_scope_check prog = INR prog ∧ codegen prog = INR cml_prog ⇒
    semantics_determ (init_state scheme_out_oracle with ptr_eq_oracle := po) init_env cml_prog
      (Terminate Success [v_to_string v]) -/
theorem scheme_semantics_preservation_value_terminates {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (prog : scheme_ast.exp) (cml_prog : List dec) (v : val) (st : α) (env : β) (po : Nat → Nat → Prop) :
    scheme_semantics_prog prog (scheme_res.STerminate v) ∧
        static_scope_check prog = Sum.inr prog ∧ (codegen prog : γ ⊕ List dec) = Sum.inr cml_prog →
      semantics_determ { init_state scheme_out_oracle with ptr_eq_oracle := po } init_env cml_prog
        (Terminate Success [v_to_string v]) := by
  rintro ⟨⟨n, store, hn⟩, hs, hc⟩
  have hs : scheme_ast.static_scope EMPTY prog := by
    simp only [static_scope_check] at hs; split at hs <;> trivial
  obtain rfl := Sum.inr.inj ((codegen_eq prog).symm.trans hc)
  obtain ⟨ck1, ck2, run⟩ := evaluate_compiled scheme_out_oracle po
  obtain ⟨h1, h2, h3⟩ := start_rel prog (scheme_to_cake_env_st_1 (scheme_out_oracle, po)) (implode (lit "")) hs
  obtain ⟨ck, st1, mlv, h4, hv, hf⟩ := scheme_to_cakeProof.value_terminating (α := Unit) n _ v _ () [] store [] _ _ _ _
    ⟨hn, h1, h2, h3, trivial⟩
  obtain ⟨st2, e, h5, h6⟩ := print_value { st1 with clock := st1.clock + ck2 } v mlv hf.symm hv
  have h4 := evaluateProps.evaluate_add_to_clock _ _ _ _ _ ck2 ⟨h4, by simp⟩
  obtain ⟨e', h7⟩ := (run ck prog _ _ _ _ (Rabort Rtimeout_error)).1 (by rw [Nat.add_comm]; exact h4) h5
  exact ⟨ck1 + ck, st2.ffi, Rval e', by simp only [evaluate_prog_with_clock]; rw [h7], by simp, h6.symm, by simp⟩

/- HOL4: ∀prog cml_prog s st env po.
    scheme_semantics_prog prog (SError s) ∧ static_scope_check prog = INR prog ∧ codegen prog = INR cml_prog ⇒
    semantics_determ (init_state scheme_out_oracle with ptr_eq_oracle := po) init_env cml_prog
      (Terminate Success [IO_event (ExtCall «scheme_out») (MAP (n2w ∘ ORD) (explode s)) []]) -/
theorem scheme_semantics_preservation_exception_terminates {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (prog : scheme_ast.exp) (cml_prog : List dec) (s : mlstring) (st : α) (env : β) (po : Nat → Nat → Prop) :
    scheme_semantics_prog prog (scheme_res.SError s) ∧
        static_scope_check prog = Sum.inr prog ∧ (codegen prog : γ ⊕ List dec) = Sum.inr cml_prog →
      semantics_determ { init_state scheme_out_oracle with ptr_eq_oracle := po } init_env cml_prog
        (Terminate Success [IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (explode s)) []]) := by
  rintro ⟨⟨n, store, hn⟩, hs, hc⟩
  have hs : scheme_ast.static_scope EMPTY prog := by
    simp only [static_scope_check] at hs; split at hs <;> trivial
  obtain rfl := Sum.inr.inj ((codegen_eq prog).symm.trans hc)
  obtain ⟨ck1, ck2, run⟩ := evaluate_compiled scheme_out_oracle po
  obtain ⟨h1, h2, h3⟩ := start_rel prog (scheme_to_cake_env_st_1 (scheme_out_oracle, po)) (implode (lit "")) hs
  obtain ⟨ck, st1, _, h4, hf⟩ := scheme_to_cakeProof.exception_terminating (α := Unit) n _ s _ [] store [] _ _ _ _
    ⟨hn, h1, h2, h3, trivial⟩
  obtain ⟨st2, e, h5, h6⟩ := print_exception { st1 with clock := st1.clock + ck2 } s hf.symm
  have h4 := evaluateProps.evaluate_add_to_clock _ _ _ _ _ ck2 ⟨h4, by simp⟩
  obtain ⟨e', h7⟩ := (run ck prog _ _ _ _ (Rabort Rtimeout_error)).1 (by rw [Nat.add_comm]; exact h4) h5
  exact ⟨ck1 + ck, st2.ffi, Rval e', by simp only [evaluate_prog_with_clock]; rw [h7], by simp, h6.symm, by simp⟩

/- HOL4: s = {[||]} ⇒ lprefix_lub s [||] -/
theorem lprefix_lub_LNIL {α : Type} [Nonempty α] (s : llist α → Prop) :
    s = INSERT LNIL EMPTY → lprefix_lub s LNIL := by
  rintro rfl
  have h : LPREFIX (LNIL : llist α) LNIL := by
    unfold LPREFIX
    split
    · rfl
    · split
      · simp_all
      · simp_all [evaluateProps.Aux.isPREFIX_refl]
  exact ⟨fun ll h1 => h1.elim (· ▸ h) False.elim, fun ub h => h _ (Or.inl rfl)⟩

/- HOL4: ∀s e p s' r clk s'' r'. evaluate_decs s e p = (s',r) ⇒ evaluate_decs (s with clock := clk) e p = (s'',r') ⇒ clk ≤ s.clock ⇒ io_events_mono s''.ffi s'.ffi -/
theorem decs_smaller_clock_io_mono {α : Type} [Nonempty α] (s : state α) (e : sem_env v) (p : List dec) (s' : state α) (r : result (sem_env v) v) (clk : Nat) (s'' : state α) (r' : result (sem_env v) v) :
    evaluate_decs s e p = (s', r) →
      evaluate_decs { s with clock := clk } e p = (s'', r') →
        clk ≤ state.clock s → io_events_mono (state.ffi s'') (state.ffi s') := by
  intro h1 h2 h
  have := evaluateProps.evaluate_decs_ffi_mono_clock clk s.clock s e p h
  rwa [h2, show ({ s with clock := s.clock } : state α) = s from rfl, h1] at this

/- HOL4: ∀st st' ck env e.
    evaluate_decs st env e = (st',Rerr (Rabort Rtimeout_error)) ∧ ck ≤ st.clock ⇒
    ∃st''. evaluate_decs (st with clock := ck) env e = (st'',Rerr (Rabort Rtimeout_error)) ∧ io_events_mono st''.ffi st'.ffi -/
theorem evaluate_decs_timeout_smaller_clock {ffi : Type} [Nonempty ffi] (st : state ffi) (st' : state ffi) (ck : Nat) (env : sem_env v) (e : List dec) :
    evaluate_decs st env e = (st', Rerr (Rabort Rtimeout_error)) ∧ ck ≤ state.clock st →
      ∃ st'',
        evaluate_decs { st with clock := ck } env e = (st'', Rerr (Rabort Rtimeout_error)) ∧
          io_events_mono (state.ffi st'') (state.ffi st') := by
  rintro ⟨h, hk⟩
  obtain ⟨st'', r, h1⟩ : ∃ st'' r, evaluate_decs { st with clock := ck } env e = (st'', r) := ⟨_, _, rfl⟩
  have hr : r = Rerr (Rabort Rtimeout_error) := by
    refine Classical.byContradiction fun hr => ?_
    have := evaluateProps.evaluate_decs_add_to_clock _ _ _ _ _ (st.clock - ck) ⟨h1, hr⟩
    simp only [Nat.add_sub_cancel' hk] at this
    rw [show ({ st with clock := st.clock } : state ffi) = st from rfl, h] at this
    exact hr (Prod.mk.inj this).2.symm
  exact ⟨st'', by rw [h1, hr], decs_smaller_clock_io_mono _ _ _ _ _ _ _ _ h h1 hk⟩

/- HOL4: ∀P. P T ∧ (P T ⇒ P F) ⇒ ∀b. P b -/
theorem TRUE_AND_IMP_FALSE_IND (P : Prop → Prop) : P True ∧ (P True → P False) → ∀ (b : Prop), P b := by
  hol4 ⟨P⟩ (rpt strip_tac
  \\ Cases_on b
  \\ gvs [])

/- HOL4: ∀prog cml_prog v st env po.
    scheme_semantics_prog prog SDiverge ∧ static_scope_check prog = INR prog ∧ codegen prog = INR cml_prog ⇒
    ∀k. ∃ffi.
      evaluate_prog_with_clock (init_state scheme_out_oracle with ptr_eq_oracle := po) init_env k cml_prog =
      (ffi,Rerr (Rabort Rtimeout_error)) ∧ ffi.io_events = [] -/
theorem scheme_semantics_preservation_diverges_lemma {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (prog : scheme_ast.exp) (cml_prog : List dec) (v : α) (st : β) (env : γ) (po : Nat → Nat → Prop) :
    scheme_semantics_prog prog scheme_res.SDiverge ∧
        static_scope_check prog = Sum.inr prog ∧ (codegen prog : δ ⊕ List dec) = Sum.inr cml_prog →
      ∀ (k : Nat),
        ∃ ffi,
          evaluate_prog_with_clock { init_state scheme_out_oracle with ptr_eq_oracle := po } init_env k cml_prog =
              (ffi, Rerr (Rabort Rtimeout_error)) ∧
            ffi_state.io_events ffi = [] := by
  rintro ⟨hn, hs, hc⟩ k
  have hs : scheme_ast.static_scope EMPTY prog := by
    simp only [static_scope_check] at hs; split at hs <;> trivial
  obtain rfl := Sum.inr.inj ((codegen_eq prog).symm.trans hc)
  obtain ⟨ck1, ck2, run⟩ := evaluate_compiled scheme_out_oracle po
  obtain ⟨h1, h2, h3⟩ := start_rel prog (scheme_to_cake_env_st_1 (scheme_out_oracle, po)) (implode (lit "")) hs
  obtain ⟨st1, h4, hf⟩ := scheme_to_cakeProof.diverges (α := Unit) (β := Unit) _ () _ () [] [] _ _ _ _ _ (ck2 + k) rfl
    ⟨hn, h1, h2, h3, trivial⟩
  have h5 := (run k prog st1 st1 start_cont init_env _).2 h4
  obtain ⟨st2, h6, h7⟩ := evaluate_decs_timeout_smaller_clock _ _ k _ _ ⟨h5, Nat.le_add_left _ _⟩
  refine ⟨st2.ffi, by simp only [evaluate_prog_with_clock]; erw [h6], ?_⟩
  have h8 := h7.1
  rw [← hf] at h8
  revert h8
  cases st2.ffi.io_events with
  | nil => intro; rfl
  | cons x xs => intro h8; exact h8.elim

/- HOL4: (∀k. f k = [||]) ⇒ ((∃k. x = f k) ⇔ x = [||]) -/
theorem div_lnil_lemma {β α : Type} [Nonempty β] [Nonempty α] (f : α → llist β) (x : llist β) :
    (∀ (k : α), f k = LNIL) → (∃ k, x = f k) = (x = LNIL) := by
  hol4 ⟨⟩ (metis_tac [])

/- HOL4: ∀prog cml_prog v st env po.
    scheme_semantics_prog prog SDiverge ∧ static_scope_check prog = INR prog ∧ codegen prog = INR cml_prog ⇒
    semantics_determ (init_state scheme_out_oracle with ptr_eq_oracle := po) init_env cml_prog (Diverge [||]) -/
theorem scheme_semantics_preservation_diverges {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (prog : scheme_ast.exp) (cml_prog : List dec) (v : α) (st : β) (env : γ) (po : Nat → Nat → Prop) :
    scheme_semantics_prog prog scheme_res.SDiverge ∧
        static_scope_check prog = Sum.inr prog ∧ (codegen prog : δ ⊕ List dec) = Sum.inr cml_prog →
      semantics_determ { init_state scheme_out_oracle with ptr_eq_oracle := po } init_env cml_prog (Diverge LNIL) := by
  intro h
  have key := scheme_semantics_preservation_diverges_lemma prog cml_prog v st env po h
  refine ⟨fun k => (key k).imp fun _ h => h.1, lprefix_lub_LNIL _ (funext fun x => propext ⟨?_, ?_⟩)⟩
  · rintro ⟨k, rfl, _⟩
    obtain ⟨f, h1, h2⟩ := key k
    exact Or.inl (by simp only [h1, h2]; rfl)
  · rintro (rfl | h)
    · obtain ⟨f, h1, h2⟩ := key 0
      exact ⟨0, by simp only [h1, h2]; rfl, trivial⟩
    · exact h.elim

/- HOL4: evaluate_decs (st with clock := ck) env p = (st1,Rval r) ∧ st1.ffi.io_events = out ⇒
  semantics_prog st env p (Terminate Success out) -/
theorem imp_semantics_prog {α : Type} [Nonempty α] (ck : Nat) (st : state α) (env : sem_env v) (p : List dec) (st1 : state α) (r : sem_env v) (out : List io_event) :
    evaluate_decs { st with clock := ck } env p = (st1, Rval r) ∧ ffi_state.io_events (state.ffi st1) = out →
      semantics_prog st env p (Terminate Success out) := by
  hol4 ⟨⟩ (fs [semantics_prog_def, semantics_determ_def, evaluate_prog_with_clock_def]
  \\ rw_ []
  \\ qexistsl_tac [st.ptr_eq_oracle, st.eval_oracle]
  \\ qexists_tac (ck)
  \\ simp_ [])

end scheme_compileCorrect
