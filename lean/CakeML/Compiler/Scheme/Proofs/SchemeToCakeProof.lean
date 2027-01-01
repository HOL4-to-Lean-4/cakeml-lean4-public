import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Scheme.Proofs.SchemeToCakeProofDefs
import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.Pure.Mlint
import CakeML.Compiler.Scheme.Proofs.SchemeToCakeEnv
import CakeML.Compiler.Scheme.SchemeAst
import CakeML.Compiler.Scheme.SchemeSemantics
import CakeML.Compiler.Scheme.SchemeToCake
import CakeML.Compiler.Scheme.Proofs.SchemeSemanticsProps
import CakeML.Semantics.Ast
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Translator.MlProg
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Namespace
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Semantics.Ffi.Ffi
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors mlstring mlint scheme_to_cake_env scheme_ast scheme_semantics scheme_to_cake scheme_semanticsProps ast evaluate evaluateProps ml_prog semanticPrimitives «namespace» primTypes namespaceProps integer basicSize wellorder misc toto mllist mlvector gcd finite_map words string fpSem ffi semanticPrimitivesProps evaluate_dec alist_tree primSemEnv semanticsProps machine_ieee alist typeSystem alignment arithmetic blast bitstring bag byte combin container list pred_set rich_list llist option pair sorting relation comparison bit sptree set_sep indexedLists integer_word address path res_quan lprefix_lub mergesort regexp_compiler semantics typeSoundInvariants typeSysProps typeSound lexer_fun cmlPtreeConversion weakening location tokens ASCIInumbers gram tokenUtils grammar
hol4_simps tokenUtils.isInt_def tokenUtils.isString_def tokenUtils.isAlphaT_def tokenUtils.isSymbolT_def tokenUtils.isAlphaSym_def tokenUtils.isTyvarT_def tokenUtils.isWhitespaceT_def tokenUtils.isCharT_def tokenUtils.isWordT_def tokenUtils.isLongidT_def tokenUtils.destLongidT_def tokenUtils.destLongidT_EQ_SOME tokenUtils.destTyvarPT_def tokenUtils.destLf_def tokenUtils.destTOK_def tokenUtils.destAlphaT_def tokenUtils.destAlphaT_EQ_SOME tokenUtils.destSymbolT_def tokenUtils.destSymbolT_EQ_SOME tokenUtils.destIntT_def tokenUtils.destCharT_def tokenUtils.destStringT_def tokenUtils.destWordT_def tokenUtils.destFFIT_def tokenUtils.destREPLIDT_def gram.isLongModidT_def weakening.weak_ns_mods_refl cmlPtreeConversion.destFFIop_def cmlPtreeConversion.ptree_ModPath_LongidT lexer_fun.read_while_EMPTY typeSound.v_unchanged typeSysProps.unchanged_tenv typeSysProps.union_decls_assoc typeSysProps.union_decls_mods typeSysProps.union_decls_empty typeSysProps.extend_dec_tenv_assoc typeSysProps.tenv_val_ok_nsEmpty typeSysProps.tenv_ctor_ok_nsEmpty typeSysProps.tenv_abbrev_ok_nsEmpty typeSysProps.tenv_ok_empty typeSysProps.tenv_ctor_ok_merge typeSysProps.bind_tvar_rewrites typeSysProps.bind_tvar0 typeSysProps.num_tvs_bind_var_list typeSysProps.num_tvs_db_merge typeSysProps.num_tvs_deBruijn_subst_tenvE typeSysProps.type_ds_empty typeSysProps.type_ds_sing typeSysProps.type_prog_empty typeSysProps.type_prog_sing typeSysProps.tenv_names_def typeSystem.t_of_def typeSystem.supported_test_def typeSystem.supported_arith_def typeSystem.supported_conversion_def evaluate_dec.no_ptr_eq_dec_def evaluate_dec.check_cons_dec_list_sing evaluate_dec.con_check_eqv_refl semanticPrimitivesProps.with_same_v semanticPrimitivesProps.unchanged_env semanticPrimitivesProps.Boolv_11 semanticPrimitivesProps.extend_dec_env_assoc semanticPrimitivesProps.shift_lookup_def semanticPrimitivesProps.do_shift_def semanticPrimitivesProps.do_word_op_def semanticPrimitivesProps.do_word_to_int_def semanticPrimitivesProps.do_word_from_int_def semanticPrimitivesProps.lit_same_type_refl semanticPrimitivesProps.map_error_result_def semanticPrimitivesProps.map_error_result_Rtype_error semanticPrimitivesProps.map_error_result_I semanticPrimitivesProps.map_result_def semanticPrimitivesProps.map_result_Rval semanticPrimitivesProps.map_result_Rerr semanticPrimitivesProps.exc_rel_def semanticPrimitivesProps.exc_rel_raise1 semanticPrimitivesProps.exc_rel_raise2 semanticPrimitivesProps.exc_rel_type_error1 semanticPrimitivesProps.exc_rel_type_error2 semanticPrimitivesProps.exc_rel_refl semanticPrimitivesProps.result_rel_def semanticPrimitivesProps.result_rel_Rval semanticPrimitivesProps.result_rel_Rerr1 semanticPrimitivesProps.result_rel_Rerr2 semanticPrimitivesProps.result_rel_refl semanticPrimitivesProps.every_error_result_def semanticPrimitivesProps.every_result_def semanticPrimitivesProps.map_sv_def semanticPrimitivesProps.dest_Refv_def semanticPrimitivesProps.is_Refv_def semanticPrimitivesProps.sv_every_def semanticPrimitivesProps.sv_rel_def semanticPrimitivesProps.sv_rel_refl semanticPrimitivesProps.store_v_vs_def semanticPrimitivesProps.map_match_def semanticPrimitivesProps.ctors_of_tdef_def semanticPrimitivesProps.ctors_of_dec_def semanticPrimitivesProps.FV_def semanticPrimitivesProps.FV_dec_def semanticPrimitivesProps.nat_to_v_11 mlvector.toList_11 mlvector.toList_fromList mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def namespaceProps.mk_id_11 namespaceProps.id_to_mods_mk_id namespaceProps.id_to_namemods_mk_id namespaceProps.nsLookup_nsEmpty namespaceProps.nsLookupMod_nsEmpty namespaceProps.nsOpen_nil namespaceProps.nsOpen_cons namespaceProps.nsAppend_nsEmpty namespaceProps.alist_to_ns_nil namespaceProps.nsSub_nsEmpty namespaceProps.nsAll_nsEmpty namespaceProps.nsAll2_nsEmpty namespaceProps.nsDom_nsEmpty namespaceProps.nsDomMod_nsEmpty namespaceProps.nsMap_nsEmpty namespaceProps.nsBind_nsEmpty namespaceProps.alist_to_ns_cons namespaceProps.nsAppend_nsBind namespaceProps.nsAppend_alist_to_ns namespaceProps.nsAppend_assoc namespaceProps.nsLookup_nsBind namespaceProps.nsAppend_nsSing namespaceProps.nsLookup_nsSing namespaceProps.nsAll_nsSing namespaceProps.nsAll2_nsSing namespaceProps.nsMap_nsSing namespaceProps.nsLookupMod_nsSing namespaceProps.nsBind_11 namespaceProps.nsDom_nsBind namespaceProps.nsDom_nsSing namespaceProps.nsDomMod_nsBind namespaceProps.nsDomMod_nsSing namespaceProps.nsLookupMod_alist_to_ns namespaceProps.alist_to_ns_11 namespaceProps.nsDom_alist_to_ns namespaceProps.nsLookup_nsLift_append namespaceProps.nsDom_nsAppend_alist namespaceProps.eALL_T namespaceProps.nsAll_nsLift namespaceProps.nsAll2_nsLift namespaceProps.nsMap_alist_to_ns namespaceProps.nsMap_I namespaceProps.nsDomMod_alist_to_ns semanticPrimitives.one_con_check_def semanticPrimitives.dest_Litv_def semanticPrimitives.the_Litv_IntLit_def semanticPrimitives.the_Litv_Word8_def semanticPrimitives.the_Litv_Word64_def semanticPrimitives.the_Litv_Float64_def semanticPrimitives.the_Litv_Char_def semanticPrimitives.the_Boolv_def semanticPrimitives.num_cmp_def semanticPrimitives.int_cmp_def semanticPrimitives.str_cmp_def evaluateProps.no_ptr_eq_def evaluateProps.dest_IO_event_def evaluateProps.io_events_mono_refl evaluateProps.list_result_eq_Rval evaluateProps.list_result_eq_Rerr evaluateProps.result_rel_list_result evaluateProps.evaluate_nil evaluateProps.evaluate_decs_nil evaluateProps.do_eval_NONE evaluate.list_result_def ast.every_exp_def scheme_semantics.mut_entry_def scheme_semantics.pair_entry_def scheme_ast.every_static_scope mlint.fromString_int_to_string mlint.fromString_toString mlint.fromNatString_toString mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def

namespace scheme_to_cakeProof
open HOL
open ast (AallocFixed App Arith Asub Con Equality Fun Ident IntLit IntT Let Lit Mat Opapp Pany Pcon Pvar StrLit arith dec op pat prim_type)
open evaluate (evaluate)
open evaluateProps (io_events_mono)
open ffi (ffi_state)
open mlint (num_to_str)
open mlstring (implode mlstring strcat)
open scheme_ast (cont exp_size prim val)
open scheme_semantics (allocate_list application e_or_v letinit step store_entry terminating_state)
open scheme_semanticsProps (can_lookup letrec_preinit_env valid_cont valid_state valid_val)
open scheme_to_cake (compile_scheme_prog cons_list cps_transform cps_transform_app cps_transform_letinit cps_transform_seq letinit_ml letpreinit_ml proc_ml refunc_set scheme_basis_list)
open scheme_to_cake_env (scheme_to_cake_env)
open semanticPrimitives (Closure Conv ExnStamp Litv Loc Rabort Recclosure Refv Rerr Rtimeout_error Rval TypeStamp abort error_result result sem_env stamp state store_v v)

/-- HOL4's `state_component_equality` for the states of CakeML's source semantics. It is written out here, because the HOL4 commands would otherwise make it with a helper
`semanticPrimitives.state.ext.match_1`. `dafny_to_cakemlProof` makes the same helper, and Lean can't load two modules that declare one name. -/
theorem state_component_equality {φ : Type} {x y : state φ} :
    x = y ↔ x.clock = y.clock ∧ x.refs = y.refs ∧ x.ffi = y.ffi ∧ x.next_type_stamp = y.next_type_stamp ∧ x.next_exn_stamp = y.next_exn_stamp ∧
      x.eval_state = y.eval_state ∧ x.ptr_eq_oracle = y.ptr_eq_oracle ∧ x.eval_oracle = y.eval_oracle := by
  cases x; cases y; simp only [state.mk.injEq]

/- the commands of HOL4's `reduce_to_cps`: evaluate one step of the ML code -/
set_option hygiene false in
local macro "ml_eval " "[" fs:hol_fact,* "]" : tactic => `(tactic| simp_ [evaluate_def, can_pmatch_all_def, pmatch_def, same_type_def, same_ctor_def, evaluate_match_def, pat_bindings_def, application_preservation_stamps, 
    semanticPrimitives.pmatch_list, semanticPrimitives.pmatch, ast.pats_bindings, ast.pat_bindings, mlstring.mlstring.implode.injEq, namespaceProps.Aux.nsLookup_nsBind_eq, do_con_check_def, build_conv_def, vcons_list_def, 
    scheme_typestamp_eq, namespaceProps.alist_to_ns_cons, namespaceProps.nsAppend_nsBind, namespaceProps.alist_to_ns_nil, namespaceProps.nsAppend_nsEmpty, $fs,*])
/- prove the next `n` side conditions of a theorem with the same command -/
set_option hygiene false in
local macro "side_conds " n:num " (" t:tactic ")" : tactic => do
  let one ← `(tactic| (impl_tac >- (TRY gen_tac \\ $t)))
  let mut r ← `(tactic| all_tac)
  for _ in [0:n.getNat] do r ← `(tactic| ($r \\ $one))
  return r

/- HOL4: scheme_cons_env =
  Bind
    [(«Throw»,1,TypeStamp «Throw» 4 8); («Proc»,1,TypeStamp «Proc» 4 7); («Ex»,1,TypeStamp «Ex» 4 6);
     («Wrong»,1,TypeStamp «Wrong» 4 5); («PairP»,1,TypeStamp «PairP» 4 4); («Null»,0,TypeStamp «Null» 4 3);
     («Prim»,1,TypeStamp «Prim» 4 2); («SBool»,1,TypeStamp «SBool» 4 1); («SNum»,1,TypeStamp «SNum» 4 0);
     («IsPair»,0,TypeStamp «IsPair» 3 9); («IsNull»,0,TypeStamp «IsNull» 3 8); («Cdr»,0,TypeStamp «Cdr» 3 7);
     («Car»,0,TypeStamp «Car» 3 6); («Cons»,0,TypeStamp «Cons» 3 5); («CallCC»,0,TypeStamp «CallCC» 3 4);
     («SEqv»,0,TypeStamp «SEqv» 3 3); («SMinus»,0,TypeStamp «SMinus» 3 2); («SMul»,0,TypeStamp «SMul» 3 1);
     («SAdd»,0,TypeStamp «SAdd» 3 0); («Some»,1,TypeStamp «Some» 2 1); («None»,0,TypeStamp «None» 2 0);
     («::»,2,TypeStamp «::» 1 1); («[]»,0,TypeStamp «[]» 1 0); («True»,0,TypeStamp «True» 0 1);
     («False»,0,TypeStamp «False» 0 0); («Subscript»,0,ExnStamp 3); («Div»,0,ExnStamp 2); («Chr»,0,ExnStamp 1);
     («Bind»,0,ExnStamp 0)] [] -/
theorem scheme_cons_env_simp :
    scheme_cons_env =
      «namespace».Bind
        [(implode (lit "Throw"), 1, TypeStamp (implode (lit "Throw")) 4 8),
          (implode (lit "Proc"), 1, TypeStamp (implode (lit "Proc")) 4 7),
          (implode (lit "Ex"), 1, TypeStamp (implode (lit "Ex")) 4 6),
          (implode (lit "Wrong"), 1, TypeStamp (implode (lit "Wrong")) 4 5),
          (implode (lit "PairP"), 1, TypeStamp (implode (lit "PairP")) 4 4),
          (implode (lit "Null"), 0, TypeStamp (implode (lit "Null")) 4 3),
          (implode (lit "Prim"), 1, TypeStamp (implode (lit "Prim")) 4 2),
          (implode (lit "SBool"), 1, TypeStamp (implode (lit "SBool")) 4 1),
          (implode (lit "SNum"), 1, TypeStamp (implode (lit "SNum")) 4 0),
          (implode (lit "IsPair"), 0, TypeStamp (implode (lit "IsPair")) 3 9),
          (implode (lit "IsNull"), 0, TypeStamp (implode (lit "IsNull")) 3 8),
          (implode (lit "Cdr"), 0, TypeStamp (implode (lit "Cdr")) 3 7),
          (implode (lit "Car"), 0, TypeStamp (implode (lit "Car")) 3 6),
          (implode (lit "Cons"), 0, TypeStamp (implode (lit "Cons")) 3 5),
          (implode (lit "CallCC"), 0, TypeStamp (implode (lit "CallCC")) 3 4),
          (implode (lit "SEqv"), 0, TypeStamp (implode (lit "SEqv")) 3 3),
          (implode (lit "SMinus"), 0, TypeStamp (implode (lit "SMinus")) 3 2),
          (implode (lit "SMul"), 0, TypeStamp (implode (lit "SMul")) 3 1),
          (implode (lit "SAdd"), 0, TypeStamp (implode (lit "SAdd")) 3 0),
          (implode (lit "Some"), 1, TypeStamp (implode (lit "Some")) 2 1),
          (implode (lit "None"), 0, TypeStamp (implode (lit "None")) 2 0),
          (implode (lit "::"), 2, TypeStamp (implode (lit "::")) 1 1),
          (implode (lit "[]"), 0, TypeStamp (implode (lit "[]")) 1 0),
          (implode (lit "True"), 0, TypeStamp (implode (lit "True")) 0 1),
          (implode (lit "False"), 0, TypeStamp (implode (lit "False")) 0 0), (implode (lit "Subscript"), 0, ExnStamp 3),
          (implode (lit "Div"), 0, ExnStamp 2), (implode (lit "Chr"), 0, ExnStamp 1),
          (implode (lit "Bind"), 0, ExnStamp 0)]
        [] := by
  hol4 ⟨⟩ (exact rfl)

/- HOL4: ∀env.
    scheme_env_app env ⇔
    env.c = scheme_cons_env ∧
    ((∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «sadd») =
        SOME
          (Recclosure env_cl
             [(«sadd»,«k»,
               Fun «n»
                 (Fun «ts»
                    (Mat (Var (Short «ts»))
                       [(Pcon (SOME (Short «[]»)) [],
                         App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Var (Short «n»)]]);
                        (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «SNum»)) [Pvar «tn»],
                             App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «sadd»); Var (Short «k»)];
                                   App (Arith Add IntT) [Var (Short «n»); Var (Short «tn»)]]; Var (Short «ts'»)]);
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])))] «sadd»)) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «smul») =
        SOME
          (Recclosure env_cl
             [(«smul»,«k»,
               Fun «n»
                 (Fun «ts»
                    (Mat (Var (Short «ts»))
                       [(Pcon (SOME (Short «[]»)) [],
                         App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Var (Short «n»)]]);
                        (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «SNum»)) [Pvar «tn»],
                             App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «smul»); Var (Short «k»)];
                                   App (Arith Mul IntT) [Var (Short «n»); Var (Short «tn»)]]; Var (Short «ts'»)]);
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])))] «smul»)) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «seqv») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t1»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                        (Pcon (SOME (Short «::»)) [Pvar «t2»; Pvar «ts''»],
                         Mat (Var (Short «ts''»))
                           [(Pcon (SOME (Short «[]»)) [],
                             Mat (Var (Short «t1»))
                               [(Pcon (SOME (Short «SNum»)) [Pvar «n»],
                                 Mat (Var (Short «t2»))
                                   [(Pcon (SOME (Short «SNum»)) [Pvar «m»],
                                     App Opapp
                                       [Var (Short «k»);
                                        Con (SOME (Short «SBool»)) [App Equality [Var (Short «n»); Var (Short «m»)]]]);
                                    (Pany,
                                     App Opapp
                                       [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                                (Pcon (SOME (Short «SBool»)) [Pvar «b»],
                                 Mat (Var (Short «t2»))
                                   [(Pcon (SOME (Short «SBool»)) [Pvar «b'»],
                                     App Opapp
                                       [Var (Short «k»);
                                        Con (SOME (Short «SBool»)) [App Equality [Var (Short «b»); Var (Short «b'»)]]]);
                                    (Pany,
                                     App Opapp
                                       [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                                (Pany,
                                 App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])])))) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «cons») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t1»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                        (Pcon (SOME (Short «::»)) [Pvar «t2»; Pvar «ts''»],
                         Mat (Var (Short «ts''»))
                           [(Pcon (SOME (Short «[]»)) [],
                             Let (SOME «t»)
                               (Con (SOME (Short «PairP»)) [App AallocFixed [Var (Short «t1»); Var (Short «t2»)]])
                               (App Opapp [Var (Short «k»); Var (Short «t»)]));
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])])))) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «car») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «PairP»)) [Pvar «pp»],
                             Let (SOME «t») (App Asub [Var (Short «pp»); Lit (IntLit 0)])
                               (App Opapp [Var (Short «k»); Var (Short «t»)]));
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Can't take car of non-pair»)])]);
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])))) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «cdr») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «PairP»)) [Pvar «pp»],
                             Let (SOME «t») (App Asub [Var (Short «pp»); Lit (IntLit 1)])
                               (App Opapp [Var (Short «k»); Var (Short «t»)]));
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Can't take cdr of non-pair»)])]);
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])))) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «isnull») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «Null»)) [],
                             App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «True»)) []]]);
                            (Pany,
                             App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])))) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «ispair») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «PairP»)) [Pany],
                             App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «True»)) []]]);
                            (Pany,
                             App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])))) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «throw») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «k»); Var (Short «t»)]);
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])))) ∧
     ∃env_cl.
       env_cl.c = scheme_cons_env ∧
       nsLookup env.v (Short «allocate_list») =
       SOME
         (Recclosure env_cl
            [(«allocate_list»,«ts»,
              Mat (Var (Short «ts»))
                [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Null»)) []);
                 (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                  Con (SOME (Short «PairP»))
                    [App AallocFixed [Var (Short «t»); App Opapp [Var (Short «allocate_list»); Var (Short «ts'»)]]])])]
            «allocate_list»)) ∧
    ∃env_sminus.
      env_sminus.c = scheme_cons_env ∧
      nsLookup env.v (Short «sminus») =
      SOME
        (Closure env_sminus «k»
           (Fun «ts»
              (Mat (Var (Short «ts»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                  (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                   Mat (Var (Short «t»))
                     [(Pcon (SOME (Short «SNum»)) [Pvar «n»],
                       Mat (Var (Short «ts'»))
                         [(Pcon (SOME (Short «[]»)) [],
                           App Opapp
                             [Var (Short «k»);
                              Con (SOME (Short «SNum»)) [App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «n»)]]]);
                          (Pany,
                           App Opapp
                             [App Opapp
                                [App Opapp
                                   [Var (Short «sadd»);
                                    Fun «t»
                                      (Mat (Var (Short «t»))
                                         [(Pcon (SOME (Short «SNum»)) [Pvar «m»],
                                           App Opapp
                                             [Var (Short «k»);
                                              Con (SOME (Short «SNum»))
                                                [App (Arith Sub IntT) [Var (Short «n»); Var (Short «m»)]]]);
                                          (Pany,App Opapp [Var (Short «k»); Var (Short «t»)])])]; Lit (IntLit 0)];
                              Var (Short «ts'»)])]);
                      (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])]))) ∧
      ∃env_sadd.
        env_sadd.c = scheme_cons_env ∧
        nsLookup env_sminus.v (Short «sadd») =
        SOME
          (Recclosure env_sadd
             [(«sadd»,«k»,
               Fun «n»
                 (Fun «ts»
                    (Mat (Var (Short «ts»))
                       [(Pcon (SOME (Short «[]»)) [],
                         App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Var (Short «n»)]]);
                        (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «SNum»)) [Pvar «tn»],
                             App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «sadd»); Var (Short «k»)];
                                   App (Arith Add IntT) [Var (Short «n»); Var (Short «tn»)]]; Var (Short «ts'»)]);
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])))] «sadd») -/
theorem scheme_env_app_def (env : sem_env v) :
    scheme_env_app env =
      (sem_env.c env = scheme_cons_env ∧
        ((∃ env_cl,
              sem_env.c env_cl = scheme_cons_env ∧
                «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "sadd"))) =
                  some
                    (Recclosure env_cl
                      [(implode (lit "sadd"), implode (lit "k"),
                          Fun (implode (lit "n"))
                            (Fun (implode (lit "ts"))
                              (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "k"))),
                                        Con (some («namespace».Short (implode (lit "SNum"))))
                                          [Ident («namespace».Short (implode (lit "n")))]]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                    Mat (Ident («namespace».Short (implode (lit "t"))))
                                      [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                            [Pvar (implode (lit "tn"))],
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "sadd"))),
                                                      Ident («namespace».Short (implode (lit "k")))],
                                                  App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "n"))),
                                                      Ident («namespace».Short (implode (lit "tn")))]],
                                              Ident («namespace».Short (implode (lit "ts'")))]),
                                        (Pany,
                                          Con (some («namespace».Short (implode (lit "Ex"))))
                                            [Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])))]
                      (implode (lit "sadd")))) ∧
            (∃ env_cl,
                sem_env.c env_cl = scheme_cons_env ∧
                  «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "smul"))) =
                    some
                      (Recclosure env_cl
                        [(implode (lit "smul"), implode (lit "k"),
                            Fun (implode (lit "n"))
                              (Fun (implode (lit "ts"))
                                (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "k"))),
                                          Con (some («namespace».Short (implode (lit "SNum"))))
                                            [Ident («namespace».Short (implode (lit "n")))]]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                      Mat (Ident («namespace».Short (implode (lit "t"))))
                                        [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                              [Pvar (implode (lit "tn"))],
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "smul"))),
                                                        Ident («namespace».Short (implode (lit "k")))],
                                                    App (Arith ast.Mul IntT)
                                                      [Ident («namespace».Short (implode (lit "n"))),
                                                        Ident («namespace».Short (implode (lit "tn")))]],
                                                Ident («namespace».Short (implode (lit "ts'")))]),
                                          (Pany,
                                            Con (some («namespace».Short (implode (lit "Ex"))))
                                              [Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])))]
                        (implode (lit "smul")))) ∧
              (∃ env_cl,
                  sem_env.c env_cl = scheme_cons_env ∧
                    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "seqv"))) =
                      some
                        (Closure env_cl (implode (lit "k"))
                          (Fun (implode (lit "ts"))
                            (Mat (Ident («namespace».Short (implode (lit "ts"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                    [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "t1")), Pvar (implode (lit "ts'"))],
                                  Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con (some («namespace».Short (implode (lit "Ex"))))
                                          [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "t2")), Pvar (implode (lit "ts''"))],
                                        Mat (Ident («namespace».Short (implode (lit "ts''"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Mat (Ident («namespace».Short (implode (lit "t1"))))
                                                [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                      [Pvar (implode (lit "n"))],
                                                    Mat (Ident («namespace».Short (implode (lit "t2"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                            [Pvar (implode (lit "m"))],
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Con (some («namespace».Short (implode (lit "SBool"))))
                                                                [App Equality
                                                                    [Ident («namespace».Short (implode (lit "n"))),
                                                                      Ident («namespace».Short (implode (lit "m")))]]]),
                                                        (Pany,
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Con (some («namespace».Short (implode (lit "SBool"))))
                                                                [Con (some («namespace».Short (implode (lit "False"))))
                                                                    []]])]),
                                                  (Pcon (some («namespace».Short (implode (lit "SBool"))))
                                                      [Pvar (implode (lit "b"))],
                                                    Mat (Ident («namespace».Short (implode (lit "t2"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "SBool"))))
                                                            [Pvar (implode (lit "b'"))],
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Con (some («namespace».Short (implode (lit "SBool"))))
                                                                [App Equality
                                                                    [Ident («namespace».Short (implode (lit "b"))),
                                                                      Ident («namespace».Short (implode (lit "b'")))]]]),
                                                        (Pany,
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Con (some («namespace».Short (implode (lit "SBool"))))
                                                                [Con (some («namespace».Short (implode (lit "False"))))
                                                                    []]])]),
                                                  (Pany,
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Con (some («namespace».Short (implode (lit "SBool"))))
                                                          [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                                            (Pany,
                                              Con (some («namespace».Short (implode (lit "Ex"))))
                                                [Lit (StrLit (implode (lit "Arity mismatch")))])])])])))) ∧
                (∃ env_cl,
                    sem_env.c env_cl = scheme_cons_env ∧
                      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "cons"))) =
                        some
                          (Closure env_cl (implode (lit "k"))
                            (Fun (implode (lit "ts"))
                              (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                      [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "t1")), Pvar (implode (lit "ts'"))],
                                    Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Con (some («namespace».Short (implode (lit "Ex"))))
                                            [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "t2")), Pvar (implode (lit "ts''"))],
                                          Mat (Ident («namespace».Short (implode (lit "ts''"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Let (some (implode (lit "t")))
                                                  (Con (some («namespace».Short (implode (lit "PairP"))))
                                                    [App AallocFixed
                                                        [Ident («namespace».Short (implode (lit "t1"))),
                                                          Ident («namespace».Short (implode (lit "t2")))]])
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                      Ident («namespace».Short (implode (lit "t")))])),
                                              (Pany,
                                                Con (some («namespace».Short (implode (lit "Ex"))))
                                                  [Lit (StrLit (implode (lit "Arity mismatch")))])])])])))) ∧
                  (∃ env_cl,
                      sem_env.c env_cl = scheme_cons_env ∧
                        «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "car"))) =
                          some
                            (Closure env_cl (implode (lit "k"))
                              (Fun (implode (lit "ts"))
                                (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "Ex"))))
                                        [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                      Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Mat (Ident («namespace».Short (implode (lit "t"))))
                                              [(Pcon (some («namespace».Short (implode (lit "PairP"))))
                                                    [Pvar (implode (lit "pp"))],
                                                  Let (some (implode (lit "t")))
                                                    (App Asub
                                                      [Ident («namespace».Short (implode (lit "pp"))),
                                                        Lit (IntLit (int_of_num 0))])
                                                    (App Opapp
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Ident («namespace».Short (implode (lit "t")))])),
                                                (Pany,
                                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                                    [Lit (StrLit (implode (lit "Can't take car of non-pair")))])]),
                                          (Pany,
                                            Con (some («namespace».Short (implode (lit "Ex"))))
                                              [Lit (StrLit (implode (lit "Arity mismatch")))])])])))) ∧
                    (∃ env_cl,
                        sem_env.c env_cl = scheme_cons_env ∧
                          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "cdr"))) =
                            some
                              (Closure env_cl (implode (lit "k"))
                                (Fun (implode (lit "ts"))
                                  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con (some («namespace».Short (implode (lit "Ex"))))
                                          [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                        Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Mat (Ident («namespace».Short (implode (lit "t"))))
                                                [(Pcon (some («namespace».Short (implode (lit "PairP"))))
                                                      [Pvar (implode (lit "pp"))],
                                                    Let (some (implode (lit "t")))
                                                      (App Asub
                                                        [Ident («namespace».Short (implode (lit "pp"))),
                                                          Lit (IntLit (int_of_num 1))])
                                                      (App Opapp
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Ident («namespace».Short (implode (lit "t")))])),
                                                  (Pany,
                                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                                      [Lit (StrLit (implode (lit "Can't take cdr of non-pair")))])]),
                                            (Pany,
                                              Con (some («namespace».Short (implode (lit "Ex"))))
                                                [Lit (StrLit (implode (lit "Arity mismatch")))])])])))) ∧
                      (∃ env_cl,
                          sem_env.c env_cl = scheme_cons_env ∧
                            «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "isnull"))) =
                              some
                                (Closure env_cl (implode (lit "k"))
                                  (Fun (implode (lit "ts"))
                                    (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Con (some («namespace».Short (implode (lit "Ex"))))
                                            [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                          Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Mat (Ident («namespace».Short (implode (lit "t"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "Null")))) [],
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Con (some («namespace».Short (implode (lit "SBool"))))
                                                            [Con (some («namespace».Short (implode (lit "True")))) []]]),
                                                    (Pany,
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Con (some («namespace».Short (implode (lit "SBool"))))
                                                            [Con (some («namespace».Short (implode (lit "False"))))
                                                                []]])]),
                                              (Pany,
                                                Con (some («namespace».Short (implode (lit "Ex"))))
                                                  [Lit (StrLit (implode (lit "Arity mismatch")))])])])))) ∧
                        (∃ env_cl,
                            sem_env.c env_cl = scheme_cons_env ∧
                              «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "ispair"))) =
                                some
                                  (Closure env_cl (implode (lit "k"))
                                    (Fun (implode (lit "ts"))
                                      (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con (some («namespace».Short (implode (lit "Ex"))))
                                              [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                            Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                  Mat (Ident («namespace».Short (implode (lit "t"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "PairP")))) [Pany],
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Con (some («namespace».Short (implode (lit "SBool"))))
                                                              [Con (some («namespace».Short (implode (lit "True"))))
                                                                  []]]),
                                                      (Pany,
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Con (some («namespace».Short (implode (lit "SBool"))))
                                                              [Con (some («namespace».Short (implode (lit "False"))))
                                                                  []]])]),
                                                (Pany,
                                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                                    [Lit (StrLit (implode (lit "Arity mismatch")))])])])))) ∧
                          (∃ env_cl,
                              sem_env.c env_cl = scheme_cons_env ∧
                                «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "throw"))) =
                                  some
                                    (Closure env_cl (implode (lit "k"))
                                      (Fun (implode (lit "ts"))
                                        (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con (some («namespace».Short (implode (lit "Ex"))))
                                                [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                              Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Ident («namespace».Short (implode (lit "t")))]),
                                                  (Pany,
                                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                                      [Lit (StrLit (implode (lit "Arity mismatch")))])])])))) ∧
                            ∃ env_cl,
                              sem_env.c env_cl = scheme_cons_env ∧
                                «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "allocate_list"))) =
                                  some
                                    (Recclosure env_cl
                                      [(implode (lit "allocate_list"), implode (lit "ts"),
                                          Mat (Ident («namespace».Short (implode (lit "ts"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Con (some («namespace».Short (implode (lit "Null")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                                Con (some («namespace».Short (implode (lit "PairP"))))
                                                  [App AallocFixed
                                                      [Ident («namespace».Short (implode (lit "t"))),
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "allocate_list"))),
                                                            Ident («namespace».Short (implode (lit "ts'")))]]])])]
                                      (implode (lit "allocate_list")))) ∧
          ∃ env_sminus,
            sem_env.c env_sminus = scheme_cons_env ∧
              «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "sminus"))) =
                  some
                    (Closure env_sminus (implode (lit "k"))
                      (Fun (implode (lit "ts"))
                        (Mat (Ident («namespace».Short (implode (lit "ts"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Ex"))))
                                [Lit (StrLit (implode (lit "Arity mismatch")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                              Mat (Ident («namespace».Short (implode (lit "t"))))
                                [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "n"))],
                                    Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Con (some («namespace».Short (implode (lit "SNum"))))
                                                [App (Arith ast.Sub IntT)
                                                    [Lit (IntLit (int_of_num 0)),
                                                      Ident («namespace».Short (implode (lit "n")))]]]),
                                        (Pany,
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "sadd"))),
                                                      Fun (implode (lit "t"))
                                                        (Mat (Ident («namespace».Short (implode (lit "t"))))
                                                          [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                                [Pvar (implode (lit "m"))],
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "k"))),
                                                                  Con (some («namespace».Short (implode (lit "SNum"))))
                                                                    [App (Arith ast.Sub IntT)
                                                                        [Ident («namespace».Short (implode (lit "n"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "m")))]]]),
                                                            (Pany,
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "k"))),
                                                                  Ident («namespace».Short (implode (lit "t")))])])],
                                                  Lit (IntLit (int_of_num 0))],
                                              Ident («namespace».Short (implode (lit "ts'")))])]),
                                  (Pany,
                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                      [Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])]))) ∧
                ∃ env_sadd,
                  sem_env.c env_sadd = scheme_cons_env ∧
                    «namespace».nsLookup (sem_env.v env_sminus) («namespace».Short (implode (lit "sadd"))) =
                      some
                        (Recclosure env_sadd
                          [(implode (lit "sadd"), implode (lit "k"),
                              Fun (implode (lit "n"))
                                (Fun (implode (lit "ts"))
                                  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            Con (some («namespace».Short (implode (lit "SNum"))))
                                              [Ident («namespace».Short (implode (lit "n")))]]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                        Mat (Ident («namespace».Short (implode (lit "t"))))
                                          [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                [Pvar (implode (lit "tn"))],
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "sadd"))),
                                                          Ident («namespace».Short (implode (lit "k")))],
                                                      App (Arith ast.Add IntT)
                                                        [Ident («namespace».Short (implode (lit "n"))),
                                                          Ident («namespace».Short (implode (lit "tn")))]],
                                                  Ident («namespace».Short (implode (lit "ts'")))]),
                                            (Pany,
                                              Con (some («namespace».Short (implode (lit "Ex"))))
                                                [Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])))]
                          (implode (lit "sadd")))) := by
  hol4 ⟨⟩ (exact rfl)

/- HOL4: ∀env.
    scheme_env env ⇔
    env.c = scheme_cons_env ∧
    (∃env_app.
       scheme_env_app env_app ∧
       nsLookup env.v (Short «callcc») =
       SOME
         (Recclosure env_app
            [(«callcc»,«k»,
              Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts»],
                     Mat (Var (Short «ts»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Let (SOME «k'»)
                           (Fun «t0»
                              (App Opapp
                                 [App Opapp [App Opapp [Var (Short «app»); Var (Short «k»)]; Var (Short «t»)];
                                  Con (SOME (Short «::»)) [Var (Short «t0»); Con (SOME (Short «[]»)) []]]))
                           (App Opapp [Var (Short «k'»); Con (SOME (Short «Throw»)) [Var (Short «k»)]]));
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])]));
             («app»,«k»,
              Fun «fn»
                (Mat (Var (Short «fn»))
                   [(Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SAdd»)) []],
                     App Opapp [App Opapp [Var (Short «sadd»); Var (Short «k»)]; Lit (IntLit 0)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMul»)) []],
                     App Opapp [App Opapp [Var (Short «smul»); Var (Short «k»)]; Lit (IntLit 1)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMinus»)) []],
                     App Opapp [Var (Short «sminus»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SEqv»)) []],
                     App Opapp [Var (Short «seqv»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cons»)) []],
                     App Opapp [Var (Short «cons»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Car»)) []],
                     App Opapp [Var (Short «car»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cdr»)) []],
                     App Opapp [Var (Short «cdr»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsNull»)) []],
                     App Opapp [Var (Short «isnull»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsPair»)) []],
                     App Opapp [Var (Short «ispair»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «CallCC»)) []],
                     App Opapp [Var (Short «callcc»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Proc»)) [Pvar «e»],App Opapp [Var (Short «e»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Throw»)) [Pvar «k'»],App Opapp [Var (Short «throw»); Var (Short «k'»)]);
                    (Pany,Fun «_» (Con (SOME (Short «Ex»)) [Lit (StrLit «Not a procedure»)]))]))] «callcc») ∧
       nsLookup env.v (Short «app») =
       SOME
         (Recclosure env_app
            [(«callcc»,«k»,
              Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts»],
                     Mat (Var (Short «ts»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Let (SOME «k'»)
                           (Fun «t0»
                              (App Opapp
                                 [App Opapp [App Opapp [Var (Short «app»); Var (Short «k»)]; Var (Short «t»)];
                                  Con (SOME (Short «::»)) [Var (Short «t0»); Con (SOME (Short «[]»)) []]]))
                           (App Opapp [Var (Short «k'»); Con (SOME (Short «Throw»)) [Var (Short «k»)]]));
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])]));
             («app»,«k»,
              Fun «fn»
                (Mat (Var (Short «fn»))
                   [(Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SAdd»)) []],
                     App Opapp [App Opapp [Var (Short «sadd»); Var (Short «k»)]; Lit (IntLit 0)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMul»)) []],
                     App Opapp [App Opapp [Var (Short «smul»); Var (Short «k»)]; Lit (IntLit 1)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMinus»)) []],
                     App Opapp [Var (Short «sminus»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SEqv»)) []],
                     App Opapp [Var (Short «seqv»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cons»)) []],
                     App Opapp [Var (Short «cons»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Car»)) []],
                     App Opapp [Var (Short «car»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cdr»)) []],
                     App Opapp [Var (Short «cdr»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsNull»)) []],
                     App Opapp [Var (Short «isnull»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsPair»)) []],
                     App Opapp [Var (Short «ispair»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «CallCC»)) []],
                     App Opapp [Var (Short «callcc»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Proc»)) [Pvar «e»],App Opapp [Var (Short «e»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Throw»)) [Pvar «k'»],App Opapp [Var (Short «throw»); Var (Short «k'»)]);
                    (Pany,Fun «_» (Con (SOME (Short «Ex»)) [Lit (StrLit «Not a procedure»)]))]))] «app»)) ∧
    ∃env_list.
      env_list.c = scheme_cons_env ∧
      nsLookup env.v (Short «allocate_list») =
      SOME
        (Recclosure env_list
           [(«allocate_list»,«ts»,
             Mat (Var (Short «ts»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Null»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                 Con (SOME (Short «PairP»))
                   [App AallocFixed [Var (Short «t»); App Opapp [Var (Short «allocate_list»); Var (Short «ts'»)]]])])]
           «allocate_list») -/
theorem scheme_env_def (env : sem_env v) :
    scheme_env env =
      (sem_env.c env = scheme_cons_env ∧
        (∃ env_app,
            scheme_env_app env_app ∧
              «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "callcc"))) =
                  some
                    (Recclosure env_app
                      [(implode (lit "callcc"), implode (lit "k"),
                          Fun (implode (lit "ts"))
                            (Mat (Ident («namespace».Short (implode (lit "ts"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                    [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))],
                                  Mat (Ident («namespace».Short (implode (lit "ts"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "k'")))
                                          (Fun (implode (lit "t0"))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "app"))),
                                                        Ident («namespace».Short (implode (lit "k")))],
                                                    Ident («namespace».Short (implode (lit "t")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "t0"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]))
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "k'"))),
                                              Con (some («namespace».Short (implode (lit "Throw"))))
                                                [Ident («namespace».Short (implode (lit "k")))]])),
                                      (Pany,
                                        Con (some («namespace».Short (implode (lit "Ex"))))
                                          [Lit (StrLit (implode (lit "Arity mismatch")))])])])),
                        (implode (lit "app"), implode (lit "k"),
                          Fun (implode (lit "fn"))
                            (Mat (Ident («namespace».Short (implode (lit "fn"))))
                              [(Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "SAdd")))) []],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "sadd"))),
                                          Ident («namespace».Short (implode (lit "k")))],
                                      Lit (IntLit (int_of_num 0))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "SMul")))) []],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "smul"))),
                                          Ident («namespace».Short (implode (lit "k")))],
                                      Lit (IntLit (int_of_num 1))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "SMinus")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "sminus"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "SEqv")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "seqv"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "Cons")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "cons"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "Car")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "car"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "Cdr")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "cdr"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "IsNull")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "isnull"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "IsPair")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "ispair"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "CallCC")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "callcc"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Proc")))) [Pvar (implode (lit "e"))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "e"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Throw")))) [Pvar (implode (lit "k'"))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "throw"))),
                                      Ident («namespace».Short (implode (lit "k'")))]),
                                (Pany,
                                  Fun (implode (lit "_"))
                                    (Con (some («namespace».Short (implode (lit "Ex"))))
                                      [Lit (StrLit (implode (lit "Not a procedure")))]))]))]
                      (implode (lit "callcc"))) ∧
                «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "app"))) =
                  some
                    (Recclosure env_app
                      [(implode (lit "callcc"), implode (lit "k"),
                          Fun (implode (lit "ts"))
                            (Mat (Ident («namespace».Short (implode (lit "ts"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                    [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))],
                                  Mat (Ident («namespace».Short (implode (lit "ts"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "k'")))
                                          (Fun (implode (lit "t0"))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "app"))),
                                                        Ident («namespace».Short (implode (lit "k")))],
                                                    Ident («namespace».Short (implode (lit "t")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "t0"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]))
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "k'"))),
                                              Con (some («namespace».Short (implode (lit "Throw"))))
                                                [Ident («namespace».Short (implode (lit "k")))]])),
                                      (Pany,
                                        Con (some («namespace».Short (implode (lit "Ex"))))
                                          [Lit (StrLit (implode (lit "Arity mismatch")))])])])),
                        (implode (lit "app"), implode (lit "k"),
                          Fun (implode (lit "fn"))
                            (Mat (Ident («namespace».Short (implode (lit "fn"))))
                              [(Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "SAdd")))) []],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "sadd"))),
                                          Ident («namespace».Short (implode (lit "k")))],
                                      Lit (IntLit (int_of_num 0))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "SMul")))) []],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "smul"))),
                                          Ident («namespace».Short (implode (lit "k")))],
                                      Lit (IntLit (int_of_num 1))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "SMinus")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "sminus"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "SEqv")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "seqv"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "Cons")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "cons"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "Car")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "car"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "Cdr")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "cdr"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "IsNull")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "isnull"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "IsPair")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "ispair"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "CallCC")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "callcc"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Proc")))) [Pvar (implode (lit "e"))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "e"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Throw")))) [Pvar (implode (lit "k'"))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "throw"))),
                                      Ident («namespace».Short (implode (lit "k'")))]),
                                (Pany,
                                  Fun (implode (lit "_"))
                                    (Con (some («namespace».Short (implode (lit "Ex"))))
                                      [Lit (StrLit (implode (lit "Not a procedure")))]))]))]
                      (implode (lit "app")))) ∧
          ∃ env_list,
            sem_env.c env_list = scheme_cons_env ∧
              «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "allocate_list"))) =
                some
                  (Recclosure env_list
                    [(implode (lit "allocate_list"), implode (lit "ts"),
                        Mat (Ident («namespace».Short (implode (lit "ts"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Null")))) []),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                              Con (some («namespace».Short (implode (lit "PairP"))))
                                [App AallocFixed
                                    [Ident («namespace».Short (implode (lit "t"))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "allocate_list"))),
                                          Ident («namespace».Short (implode (lit "ts'")))]]])])]
                    (implode (lit "allocate_list")))) := by
  hol4 ⟨⟩ (exact rfl)

/- HOL4: scheme_env scheme_to_cake_env -/
theorem basis_scheme_env : scheme_env scheme_to_cake_env := by
  have hc : sem_env.c scheme_to_cake_env.scheme_to_cake_env = scheme_cons_env := rfl
  have hv : sem_env.v scheme_to_cake_env.scheme_to_cake_env = «namespace».Bind
      [(implode (lit "callcc"), scheme_to_cake_env.callcc_v),
        (implode (lit "app"), scheme_to_cake_env.app_v),
        (implode (lit "allocate_list"), scheme_to_cake_env.allocate_list_v),
        (implode (lit "throw"), scheme_to_cake_env.throw_v),
        (implode (lit "ispair"), scheme_to_cake_env.ispair_v),
        (implode (lit "isnull"), scheme_to_cake_env.isnull_v),
        (implode (lit "cdr"), scheme_to_cake_env.cdr_v),
        (implode (lit "car"), scheme_to_cake_env.car_v),
        (implode (lit "cons"), scheme_to_cake_env.cons_v),
        (implode (lit "seqv"), scheme_to_cake_env.seqv_v),
        (implode (lit "sminus"), scheme_to_cake_env.sminus_v),
        (implode (lit "smul"), scheme_to_cake_env.smul_v),
        (implode (lit "sadd"), scheme_to_cake_env.sadd_v)] [] := rfl
  have l_callcc : «namespace».nsLookup (sem_env.v scheme_to_cake_env.scheme_to_cake_env) («namespace».Short (implode (lit "callcc")))
      = some scheme_to_cake_env.callcc_v := by
    rw [hv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have l_app : «namespace».nsLookup (sem_env.v scheme_to_cake_env.scheme_to_cake_env) («namespace».Short (implode (lit "app")))
      = some scheme_to_cake_env.app_v := by
    rw [hv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have l_allocate_list : «namespace».nsLookup (sem_env.v scheme_to_cake_env.scheme_to_cake_env) («namespace».Short (implode (lit "allocate_list")))
      = some scheme_to_cake_env.allocate_list_v := by
    rw [hv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have l_throw : «namespace».nsLookup (sem_env.v scheme_to_cake_env.scheme_to_cake_env) («namespace».Short (implode (lit "throw")))
      = some scheme_to_cake_env.throw_v := by
    rw [hv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have l_ispair : «namespace».nsLookup (sem_env.v scheme_to_cake_env.scheme_to_cake_env) («namespace».Short (implode (lit "ispair")))
      = some scheme_to_cake_env.ispair_v := by
    rw [hv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have l_isnull : «namespace».nsLookup (sem_env.v scheme_to_cake_env.scheme_to_cake_env) («namespace».Short (implode (lit "isnull")))
      = some scheme_to_cake_env.isnull_v := by
    rw [hv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have l_cdr : «namespace».nsLookup (sem_env.v scheme_to_cake_env.scheme_to_cake_env) («namespace».Short (implode (lit "cdr")))
      = some scheme_to_cake_env.cdr_v := by
    rw [hv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have l_car : «namespace».nsLookup (sem_env.v scheme_to_cake_env.scheme_to_cake_env) («namespace».Short (implode (lit "car")))
      = some scheme_to_cake_env.car_v := by
    rw [hv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have l_cons : «namespace».nsLookup (sem_env.v scheme_to_cake_env.scheme_to_cake_env) («namespace».Short (implode (lit "cons")))
      = some scheme_to_cake_env.cons_v := by
    rw [hv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have l_seqv : «namespace».nsLookup (sem_env.v scheme_to_cake_env.scheme_to_cake_env) («namespace».Short (implode (lit "seqv")))
      = some scheme_to_cake_env.seqv_v := by
    rw [hv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have l_sminus : «namespace».nsLookup (sem_env.v scheme_to_cake_env.scheme_to_cake_env) («namespace».Short (implode (lit "sminus")))
      = some scheme_to_cake_env.sminus_v := by
    rw [hv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have l_smul : «namespace».nsLookup (sem_env.v scheme_to_cake_env.scheme_to_cake_env) («namespace».Short (implode (lit "smul")))
      = some scheme_to_cake_env.smul_v := by
    rw [hv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have l_sadd : «namespace».nsLookup (sem_env.v scheme_to_cake_env.scheme_to_cake_env) («namespace».Short (implode (lit "sadd")))
      = some scheme_to_cake_env.sadd_v := by
    rw [hv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have av : sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_12 ml_prog.init_env) = «namespace».Bind
      [(implode (lit "allocate_list"), scheme_to_cake_env.allocate_list_v), (implode (lit "throw"), scheme_to_cake_env.throw_v), (implode (lit "ispair"), scheme_to_cake_env.ispair_v), (implode (lit "isnull"), scheme_to_cake_env.isnull_v), (implode (lit "cdr"), scheme_to_cake_env.cdr_v), (implode (lit "car"), scheme_to_cake_env.car_v), (implode (lit "cons"), scheme_to_cake_env.cons_v), (implode (lit "seqv"), scheme_to_cake_env.seqv_v), (implode (lit "sminus"), scheme_to_cake_env.sminus_v), (implode (lit "smul"), scheme_to_cake_env.smul_v), (implode (lit "sadd"), scheme_to_cake_env.sadd_v)] [] := rfl
  have a_allocate_list : «namespace».nsLookup (sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_12 ml_prog.init_env)) («namespace».Short (implode (lit "allocate_list")))
      = some scheme_to_cake_env.allocate_list_v := by
    rw [av]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have a_throw : «namespace».nsLookup (sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_12 ml_prog.init_env)) («namespace».Short (implode (lit "throw")))
      = some scheme_to_cake_env.throw_v := by
    rw [av]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have a_ispair : «namespace».nsLookup (sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_12 ml_prog.init_env)) («namespace».Short (implode (lit "ispair")))
      = some scheme_to_cake_env.ispair_v := by
    rw [av]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have a_isnull : «namespace».nsLookup (sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_12 ml_prog.init_env)) («namespace».Short (implode (lit "isnull")))
      = some scheme_to_cake_env.isnull_v := by
    rw [av]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have a_cdr : «namespace».nsLookup (sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_12 ml_prog.init_env)) («namespace».Short (implode (lit "cdr")))
      = some scheme_to_cake_env.cdr_v := by
    rw [av]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have a_car : «namespace».nsLookup (sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_12 ml_prog.init_env)) («namespace».Short (implode (lit "car")))
      = some scheme_to_cake_env.car_v := by
    rw [av]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have a_cons : «namespace».nsLookup (sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_12 ml_prog.init_env)) («namespace».Short (implode (lit "cons")))
      = some scheme_to_cake_env.cons_v := by
    rw [av]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have a_seqv : «namespace».nsLookup (sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_12 ml_prog.init_env)) («namespace».Short (implode (lit "seqv")))
      = some scheme_to_cake_env.seqv_v := by
    rw [av]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have a_sminus : «namespace».nsLookup (sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_12 ml_prog.init_env)) («namespace».Short (implode (lit "sminus")))
      = some scheme_to_cake_env.sminus_v := by
    rw [av]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have a_smul : «namespace».nsLookup (sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_12 ml_prog.init_env)) («namespace».Short (implode (lit "smul")))
      = some scheme_to_cake_env.smul_v := by
    rw [av]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have a_sadd : «namespace».nsLookup (sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_12 ml_prog.init_env)) («namespace».Short (implode (lit "sadd")))
      = some scheme_to_cake_env.sadd_v := by
    rw [av]; simp +decide [«namespace».nsLookup, ALOOKUP]
  have bv : sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_3 ml_prog.init_env) = «namespace».Bind
      [(implode (lit "smul"), scheme_to_cake_env.smul_v), (implode (lit "sadd"), scheme_to_cake_env.sadd_v)] [] := rfl
  have b_sadd : «namespace».nsLookup (sem_env.v (ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_3 ml_prog.init_env)) («namespace».Short (implode (lit "sadd")))
      = some scheme_to_cake_env.sadd_v := by
    rw [bv]; simp +decide [«namespace».nsLookup, ALOOKUP]
  unfold scheme_env
  refine ⟨hc, ⟨ml_prog.merge_env scheme_to_cake_env.scheme_to_cake_env_env_12 ml_prog.init_env, ?_, ?_, ?_⟩, ?_⟩
  all_goals (try unfold scheme_env_app)
  all_goals (repeat' (first | apply And.intro | apply Exists.intro))
  all_goals (try (first
    | (rw [a_allocate_list]; exact rfl)
    | (rw [a_throw]; exact rfl)
    | (rw [a_ispair]; exact rfl)
    | (rw [a_isnull]; exact rfl)
    | (rw [a_cdr]; exact rfl)
    | (rw [a_car]; exact rfl)
    | (rw [a_cons]; exact rfl)
    | (rw [a_seqv]; exact rfl)
    | (rw [a_sminus]; exact rfl)
    | (rw [a_smul]; exact rfl)
    | (rw [a_sadd]; exact rfl)
    | (rw [b_sadd]; exact rfl)
    | (rw [l_callcc]; exact rfl)
    | (rw [l_app]; exact rfl)
    | (rw [l_allocate_list]; exact rfl)))
  all_goals exact rfl

/- HOL4: scheme_conses =
  [«Throw»; «Proc»; «Ex»; «Wrong»; «PairP»; «Null»; «Prim»; «SBool»; «SNum»; «IsPair»; «IsNull»; «Cdr»; «Car»; «Cons»;
   «CallCC»; «SEqv»; «SMinus»; «SMul»; «SAdd»; «Some»; «None»; «::»; «[]»; «True»; «False»; «Subscript»; «Div»; «Chr»;
   «Bind»] -/
theorem scheme_conses_def :
    scheme_conses =
      [implode (lit "Throw"), implode (lit "Proc"), implode (lit "Ex"), implode (lit "Wrong"), implode (lit "PairP"),
        implode (lit "Null"), implode (lit "Prim"), implode (lit "SBool"), implode (lit "SNum"), implode (lit "IsPair"),
        implode (lit "IsNull"), implode (lit "Cdr"), implode (lit "Car"), implode (lit "Cons"), implode (lit "CallCC"),
        implode (lit "SEqv"), implode (lit "SMinus"), implode (lit "SMul"), implode (lit "SAdd"), implode (lit "Some"),
        implode (lit "None"), implode (lit "::"), implode (lit "[]"), implode (lit "True"), implode (lit "False"),
        implode (lit "Subscript"), implode (lit "Div"), implode (lit "Chr"), implode (lit "Bind")] := by
  hol4 ⟨⟩ (exact rfl)

/- HOL4: scheme_runtime_funs =
  [«sadd»; «smul»; «sminus»; «seqv»; «cons»; «car»; «cdr»; «isnull»; «ispair»; «throw»; «allocate_list»; «callcc»;
   «app»] -/
theorem scheme_runtime_funs_def :
    scheme_runtime_funs =
      [implode (lit "sadd"), implode (lit "smul"), implode (lit "sminus"), implode (lit "seqv"), implode (lit "cons"),
        implode (lit "car"), implode (lit "cdr"), implode (lit "isnull"), implode (lit "ispair"), implode (lit "throw"),
        implode (lit "allocate_list"), implode (lit "callcc"), implode (lit "app")] := by
  hol4 ⟨⟩ (exact rfl)

/- HOL4: scheme_typestamp «Throw» = TypeStamp «Throw» 4 8 ∧ scheme_typestamp «Proc» = TypeStamp «Proc» 4 7 ∧
  scheme_typestamp «Ex» = TypeStamp «Ex» 4 6 ∧ scheme_typestamp «Wrong» = TypeStamp «Wrong» 4 5 ∧
  scheme_typestamp «PairP» = TypeStamp «PairP» 4 4 ∧ scheme_typestamp «Null» = TypeStamp «Null» 4 3 ∧
  scheme_typestamp «Prim» = TypeStamp «Prim» 4 2 ∧ scheme_typestamp «SBool» = TypeStamp «SBool» 4 1 ∧
  scheme_typestamp «SNum» = TypeStamp «SNum» 4 0 ∧ scheme_typestamp «IsPair» = TypeStamp «IsPair» 3 9 ∧
  scheme_typestamp «IsNull» = TypeStamp «IsNull» 3 8 ∧ scheme_typestamp «Cdr» = TypeStamp «Cdr» 3 7 ∧
  scheme_typestamp «Car» = TypeStamp «Car» 3 6 ∧ scheme_typestamp «Cons» = TypeStamp «Cons» 3 5 ∧
  scheme_typestamp «CallCC» = TypeStamp «CallCC» 3 4 ∧ scheme_typestamp «SEqv» = TypeStamp «SEqv» 3 3 ∧
  scheme_typestamp «SMinus» = TypeStamp «SMinus» 3 2 ∧ scheme_typestamp «SMul» = TypeStamp «SMul» 3 1 ∧
  scheme_typestamp «SAdd» = TypeStamp «SAdd» 3 0 ∧ scheme_typestamp «Some» = TypeStamp «Some» 2 1 ∧
  scheme_typestamp «None» = TypeStamp «None» 2 0 ∧ scheme_typestamp «::» = TypeStamp «::» 1 1 ∧
  scheme_typestamp «[]» = TypeStamp «[]» 1 0 ∧ scheme_typestamp «True» = TypeStamp «True» 0 1 ∧
  scheme_typestamp «False» = TypeStamp «False» 0 0 ∧ scheme_typestamp «Subscript» = ExnStamp 3 ∧
  scheme_typestamp «Div» = ExnStamp 2 ∧ scheme_typestamp «Chr» = ExnStamp 1 ∧ scheme_typestamp «Bind» = ExnStamp 0 -/
theorem scheme_typestamp_eq :
    scheme_typestamp (implode (lit "Throw")) = TypeStamp (implode (lit "Throw")) 4 8 ∧
      scheme_typestamp (implode (lit "Proc")) = TypeStamp (implode (lit "Proc")) 4 7 ∧
        scheme_typestamp (implode (lit "Ex")) = TypeStamp (implode (lit "Ex")) 4 6 ∧
          scheme_typestamp (implode (lit "Wrong")) = TypeStamp (implode (lit "Wrong")) 4 5 ∧
            scheme_typestamp (implode (lit "PairP")) = TypeStamp (implode (lit "PairP")) 4 4 ∧
              scheme_typestamp (implode (lit "Null")) = TypeStamp (implode (lit "Null")) 4 3 ∧
                scheme_typestamp (implode (lit "Prim")) = TypeStamp (implode (lit "Prim")) 4 2 ∧
                  scheme_typestamp (implode (lit "SBool")) = TypeStamp (implode (lit "SBool")) 4 1 ∧
                    scheme_typestamp (implode (lit "SNum")) = TypeStamp (implode (lit "SNum")) 4 0 ∧
                      scheme_typestamp (implode (lit "IsPair")) = TypeStamp (implode (lit "IsPair")) 3 9 ∧
                        scheme_typestamp (implode (lit "IsNull")) = TypeStamp (implode (lit "IsNull")) 3 8 ∧
                          scheme_typestamp (implode (lit "Cdr")) = TypeStamp (implode (lit "Cdr")) 3 7 ∧
                            scheme_typestamp (implode (lit "Car")) = TypeStamp (implode (lit "Car")) 3 6 ∧
                              scheme_typestamp (implode (lit "Cons")) = TypeStamp (implode (lit "Cons")) 3 5 ∧
                                scheme_typestamp (implode (lit "CallCC")) = TypeStamp (implode (lit "CallCC")) 3 4 ∧
                                  scheme_typestamp (implode (lit "SEqv")) = TypeStamp (implode (lit "SEqv")) 3 3 ∧
                                    scheme_typestamp (implode (lit "SMinus")) = TypeStamp (implode (lit "SMinus")) 3 2 ∧
                                      scheme_typestamp (implode (lit "SMul")) = TypeStamp (implode (lit "SMul")) 3 1 ∧
                                        scheme_typestamp (implode (lit "SAdd")) = TypeStamp (implode (lit "SAdd")) 3 0 ∧
                                          scheme_typestamp (implode (lit "Some")) = TypeStamp (implode (lit "Some")) 2 1 ∧
                                            scheme_typestamp (implode (lit "None")) =
                                                TypeStamp (implode (lit "None")) 2 0 ∧
                                              scheme_typestamp (implode (lit "::")) = TypeStamp (implode (lit "::")) 1 1 ∧
                                                scheme_typestamp (implode (lit "[]")) =
                                                    TypeStamp (implode (lit "[]")) 1 0 ∧
                                                  scheme_typestamp (implode (lit "True")) =
                                                      TypeStamp (implode (lit "True")) 0 1 ∧
                                                    scheme_typestamp (implode (lit "False")) =
                                                        TypeStamp (implode (lit "False")) 0 0 ∧
                                                      scheme_typestamp (implode (lit "Subscript")) = ExnStamp 3 ∧
                                                        scheme_typestamp (implode (lit "Div")) = ExnStamp 2 ∧
                                                          scheme_typestamp (implode (lit "Chr")) = ExnStamp 1 ∧
                                                            scheme_typestamp (implode (lit "Bind")) = ExnStamp 0 := by
  unfold scheme_typestamp scheme_cons_env
  simp +decide [scheme_to_cake_env.scheme_to_cake_env_env_1, scheme_to_cake_env.scheme_to_cake_env_env_0,
    scheme_to_cake_env.scheme_to_cake_env_env, ml_prog.write_cons, ml_prog.empty_env, ml_prog.init_env,
    «namespace».nsAppend, «namespace».nsSing, «namespace».nsEmpty, «namespace».nsLookup, ALOOKUP, THE, mlstring.mlit]

/- HOL4: vcons_list [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀v vs. vcons_list (v::vs) = Conv (SOME (TypeStamp «::» 1 1)) [v; vcons_list vs] -/
theorem vcons_list_def :
    vcons_list [] = Conv (some (TypeStamp (implode (lit "[]")) 1 0)) [] ∧
      ∀ (v : v) (vs : List semanticPrimitives.v),
        vcons_list (v :: vs) = Conv (some (TypeStamp (implode (lit "::")) 1 1)) [v, vcons_list vs] := by
  hol4 ⟨⟩ (exact ⟨rfl, fun _ _ => rfl⟩)

/- HOL4: ∀ml_v_vals' cont_rel'.
    (∀b mlb. bool_val_rel b mlb ⇒ ml_v_vals' (SBool b) (Conv (SOME (TypeStamp «SBool» 4 1)) [mlb])) ∧
    (∀i. ml_v_vals' (SNum i) (Conv (SOME (TypeStamp «SNum» 4 0)) [Litv (IntLit i)])) ∧
    (∀mlprim prim. prim_val_rel prim mlprim ⇒ ml_v_vals' (Prim prim) (Conv (SOME (TypeStamp «Prim» 4 2)) [mlprim])) ∧
    (∀s. ml_v_vals' (Wrong s) (Conv (SOME (TypeStamp «Wrong» 4 5)) [Litv (StrLit (implode s))])) ∧
    (∀e env se xp xs.
       scheme_env env ∧ env_rel se env ⇒
       ml_v_vals' (Proc se xs xp e)
         (Conv (SOME (TypeStamp «Proc» 4 7)) [Closure env «k» (Fun «ts» (proc_ml xs xp (cps_transform e «k»)))])) ∧
    (∀ks kv. cont_rel' ks kv ⇒ ml_v_vals' (Throw ks) (Conv (SOME (TypeStamp «Throw» 4 8)) [kv])) ∧
    (∀l. ml_v_vals' (PairP l) (Conv (SOME (TypeStamp «PairP» 4 4)) [Loc T l])) ∧
    ml_v_vals' Null (Conv (SOME (TypeStamp «Null» 4 3)) []) ∧
    (∀env. scheme_env env ⇒ cont_rel' [] (Closure env «t» (Var (Short «t»)))) ∧
    (∀env fe ks kv se te.
       cont_rel' ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧ scheme_env env ∧ env_rel se env ⇒
       cont_rel' ((se,CondK te fe)::ks)
         (Closure env «t»
            (Mat (Var (Short «t»))
               [(Pcon (SOME (Short «SBool»)) [Pcon (SOME (Short «False»)) []],cps_transform fe «k»);
                (Pany,cps_transform te «k»)]))) ∧
    (∀env es ks kv se.
       cont_rel' ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧ scheme_env env ∧ env_rel se env ⇒
       cont_rel' ((se,ApplyK NONE es)::ks) (Closure env «t» (cps_transform_app (Var (Short «t»)) [] es «k»))) ∧
    (∀env es fn ks kv mlfn mlvs se t ts vs.
       cont_rel' ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧ (t,ts) = cps_app_ts vs ∧ ml_v_vals' fn mlfn ∧
       nsLookup env.v (Short «t») = SOME mlfn ∧ LIST_REL ml_v_vals' vs mlvs ∧
       LIST_REL (λx mlv. nsLookup env.v (Short x) = SOME mlv) ts mlvs ∧ scheme_env env ∧ env_rel se env ⇒
       cont_rel' ((se,ApplyK (SOME (fn,vs)) es)::ks)
         (Closure env t (cps_transform_app (Var (Short «t»)) (Var (Short t)::MAP (Var ∘ Short) ts) es «k»))) ∧
    (∀e env es ks kv se.
       cont_rel' ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧ scheme_env env ∧ env_rel se env ⇒
       cont_rel' ((se,BeginK es e)::ks) (Closure env «_» (cps_transform_seq «k» es e))) ∧
    (∀env ks kv se x.
       cont_rel' ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧ scheme_env env ∧ env_rel se env ⇒
       cont_rel' ((se,SetK x)::ks) (Closure env «t» (refunc_set (Var (Short «t»)) «k» x))) ∧
    (∀bs e env ks kv mlvs se t ts x xvs.
       cont_rel' ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧ (t,ts) = cps_app_ts xvs ∧
       LIST_REL ml_v_vals' (MAP SND xvs) mlvs ∧ LIST_REL (λx mlv. nsLookup env.v (Short x) = SOME mlv) ts mlvs ∧
       scheme_env env ∧ env_rel se env ⇒
       cont_rel' ((se,LetinitK xvs x bs e)::ks)
         (Closure env t (cps_transform_letinit ((x,Var (Short t))::ZIP (MAP FST xvs,MAP (Var ∘ Short) ts)) bs e «k»))) ⇒
    (∀a0 a1. ml_v_vals a0 a1 ⇒ ml_v_vals' a0 a1) ∧ ∀a2 a3. cont_rel a2 a3 ⇒ cont_rel' a2 a3 -/
theorem val_cont_rels_ind (ml_v_vals' : val → v → Prop) (cont_rel' : List (fmap mlstring Nat × cont) → v → Prop) :
    ((∀ (b : Prop) (mlb : v),
          bool_val_rel b mlb → ml_v_vals' (val.SBool b) (Conv (some (TypeStamp (implode (lit "SBool")) 4 1)) [mlb])) ∧
        (∀ (i : Int), ml_v_vals' (val.SNum i) (Conv (some (TypeStamp (implode (lit "SNum")) 4 0)) [Litv (IntLit i)])) ∧
          (∀ (mlprim : v) (prim : prim),
              prim_val_rel prim mlprim →
                ml_v_vals' (val.Prim prim) (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [mlprim])) ∧
            (∀ (s : List char),
                ml_v_vals' (val.Wrong s)
                  (Conv (some (TypeStamp (implode (lit "Wrong")) 4 5)) [Litv (StrLit (implode s))])) ∧
              (∀ (e : scheme_ast.exp) (env : sem_env v) (se : fmap mlstring Nat) (xp : Option mlstring)
                  (xs : List mlstring),
                  scheme_env env ∧ env_rel se env →
                    ml_v_vals' (val.Proc se xs xp e)
                      (Conv (some (TypeStamp (implode (lit "Proc")) 4 7))
                        [Closure env (implode (lit "k"))
                            (Fun (implode (lit "ts")) (proc_ml xs xp (cps_transform e (implode (lit "k")))))])) ∧
                (∀ (ks : List (fmap mlstring Nat × cont)) (kv : v),
                    cont_rel' ks kv →
                      ml_v_vals' (val.Throw ks) (Conv (some (TypeStamp (implode (lit "Throw")) 4 8)) [kv])) ∧
                  (∀ (l : Nat),
                      ml_v_vals' (val.PairP l) (Conv (some (TypeStamp (implode (lit "PairP")) 4 4)) [Loc True l])) ∧
                    ml_v_vals' val.Null (Conv (some (TypeStamp (implode (lit "Null")) 4 3)) []) ∧
                      (∀ (env : sem_env v),
                          scheme_env env →
                            cont_rel' []
                              (Closure env (implode (lit "t")) (Ident («namespace».Short (implode (lit "t")))))) ∧
                        (∀ (env : sem_env v) (fe : scheme_ast.exp) (ks : List (fmap mlstring Nat × cont)) (kv : v)
                            (se : fmap mlstring Nat) (te : scheme_ast.exp),
                            cont_rel' ks kv ∧
                                «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv ∧
                                  scheme_env env ∧ env_rel se env →
                              cont_rel' ((se, cont.CondK te fe) :: ks)
                                (Closure env (implode (lit "t"))
                                  (Mat (Ident («namespace».Short (implode (lit "t"))))
                                    [(Pcon (some («namespace».Short (implode (lit "SBool"))))
                                          [Pcon (some («namespace».Short (implode (lit "False")))) []],
                                        cps_transform fe (implode (lit "k"))),
                                      (Pany, cps_transform te (implode (lit "k")))]))) ∧
                          (∀ (env : sem_env v) (es : List scheme_ast.exp) (ks : List (fmap mlstring Nat × cont)) (kv : v)
                              (se : fmap mlstring Nat),
                              cont_rel' ks kv ∧
                                  «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv ∧
                                    scheme_env env ∧ env_rel se env →
                                cont_rel' ((se, cont.ApplyK none es) :: ks)
                                  (Closure env (implode (lit "t"))
                                    (cps_transform_app (Ident («namespace».Short (implode (lit "t")))) [] es
                                      (implode (lit "k"))))) ∧
                            (∀ (env : sem_env v) (es : List scheme_ast.exp) (fn : val)
                                (ks : List (fmap mlstring Nat × cont)) (kv mlfn : v) (mlvs : List v)
                                (se : fmap mlstring Nat) (t : mlstring) (ts : List mlstring) (vs : List val),
                                cont_rel' ks kv ∧
                                    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) =
                                        some kv ∧
                                      (t, ts) = cps_app_ts vs ∧
                                        ml_v_vals' fn mlfn ∧
                                          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "t"))) =
                                              some mlfn ∧
                                            LIST_REL ml_v_vals' vs mlvs ∧
                                              LIST_REL
                                                  (fun x mlv =>
                                                    «namespace».nsLookup (sem_env.v env) («namespace».Short x) = some mlv)
                                                  ts mlvs ∧
                                                scheme_env env ∧ env_rel se env →
                                  cont_rel' ((se, cont.ApplyK (some (fn, vs)) es) :: ks)
                                    (Closure env t
                                      (cps_transform_app (Ident («namespace».Short (implode (lit "t"))))
                                        (Ident («namespace».Short t) :: MAP (Ident ∘ «namespace».Short) ts) es
                                        (implode (lit "k"))))) ∧
                              (∀ (e : scheme_ast.exp) (env : sem_env v) (es : List scheme_ast.exp)
                                  (ks : List (fmap mlstring Nat × cont)) (kv : v) (se : fmap mlstring Nat),
                                  cont_rel' ks kv ∧
                                      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) =
                                          some kv ∧
                                        scheme_env env ∧ env_rel se env →
                                    cont_rel' ((se, cont.BeginK es e) :: ks)
                                      (Closure env (implode (lit "_")) (cps_transform_seq (implode (lit "k")) es e))) ∧
                                (∀ (env : sem_env v) (ks : List (fmap mlstring Nat × cont)) (kv : v)
                                    (se : fmap mlstring Nat) (x : mlstring),
                                    cont_rel' ks kv ∧
                                        «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) =
                                            some kv ∧
                                          scheme_env env ∧ env_rel se env →
                                      cont_rel' ((se, cont.SetK x) :: ks)
                                        (Closure env (implode (lit "t"))
                                          (refunc_set (Ident («namespace».Short (implode (lit "t")))) (implode (lit "k"))
                                            x))) ∧
                                  ∀ (bs : List (mlstring × scheme_ast.exp)) (e : scheme_ast.exp) (env : sem_env v)
                                    (ks : List (fmap mlstring Nat × cont)) (kv : v) (mlvs : List v)
                                    (se : fmap mlstring Nat) (t : mlstring) (ts : List mlstring) (x : mlstring)
                                    (xvs : List (mlstring × val)),
                                    cont_rel' ks kv ∧
                                        «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) =
                                            some kv ∧
                                          (t, ts) = cps_app_ts xvs ∧
                                            LIST_REL ml_v_vals' (MAP Prod.snd xvs) mlvs ∧
                                              LIST_REL
                                                  (fun x mlv =>
                                                    «namespace».nsLookup (sem_env.v env) («namespace».Short x) = some mlv)
                                                  ts mlvs ∧
                                                scheme_env env ∧ env_rel se env →
                                      cont_rel' ((se, cont.LetinitK xvs x bs e) :: ks)
                                        (Closure env t
                                          (cps_transform_letinit
                                            ((x, Ident («namespace».Short t)) ::
                                              ZIP (MAP Prod.fst xvs, MAP (Ident ∘ «namespace».Short) ts))
                                            bs e (implode (lit "k"))))) →
      (∀ (a0 : val) (a1 : v), ml_v_vals a0 a1 → ml_v_vals' a0 a1) ∧
        ∀ (a2 : List (fmap mlstring Nat × cont)) (a3 : v), cont_rel a2 a3 → cont_rel' a2 a3 := by
  intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hrel : ∀ (R : val → v → Prop) (l1 : List val) (l2 : List v), List.length l1 = List.length l2 →
      (∀ x y, (x, y) ∈ List.zip l1 l2 → R x y) → LIST_REL R l1 l2 := by
    intro R l1
    induction l1 with
    | nil => intro l2 hl _; cases l2 <;> simp_all [LIST_REL]
    | cons a l1 ih =>
      intro l2 hl h
      cases l2 with
      | nil => simp at hl
      | cons b l2 =>
        exact ⟨h a b (by simp), ih l2 (by simpa using hl) (fun x y hm => h x y (by simp [hm]))⟩
  refine ⟨fun a0 a1 h => ?_, fun a0 a1 h => ?_⟩
  · apply ml_v_vals.rec (motive_1 := fun a b _ => ml_v_vals' a b) (motive_2 := fun a b _ => cont_rel' a b) (t := h)
    all_goals intros
    all_goals try simp only [scheme_typestamp_eq, List.map_cons, MAP] at *
    case rule1 => exact h1 _ _ ‹_›
    case rule2 => exact h2 _
    case rule3 => exact h3 _ _ ‹_›
    case rule4 => exact h4 _
    case rule5 => exact h5 _ _ _ _ _ ‹_›
    case rule6 => exact h6 _ _ ‹_›
    case rule7 => exact h7 _
    case rule8 => exact h8
    case rule9 => exact h9 _ ‹_›
    case rule10 => exact h10 _ _ _ _ _ _ ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    case rule11 => subst_vars; exact h11 _ _ _ _ _ ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    case rule12 => subst_vars; exact h12 _ _ _ _ _ _ _ _ _ _ _ ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hrel _ _ _ ‹_› ‹_›, ‹_›, ‹_›, ‹_›⟩
    case rule13 => subst_vars; exact h13 _ _ _ _ _ _ ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    case rule14 => subst_vars; exact h14 _ _ _ _ _ ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    case rule15 => subst_vars; exact h15 _ _ _ _ _ _ _ _ _ _ _ ⟨‹_›, ‹_›, ‹_›, hrel _ _ _ ‹_› ‹_›, ‹_›, ‹_›, ‹_›⟩
  · apply cont_rel.rec (motive_1 := fun a b _ => ml_v_vals' a b) (motive_2 := fun a b _ => cont_rel' a b) (t := h)
    all_goals intros
    all_goals try simp only [scheme_typestamp_eq, List.map_cons, MAP] at *
    case rule1 => exact h1 _ _ ‹_›
    case rule2 => exact h2 _
    case rule3 => exact h3 _ _ ‹_›
    case rule4 => exact h4 _
    case rule5 => exact h5 _ _ _ _ _ ‹_›
    case rule6 => exact h6 _ _ ‹_›
    case rule7 => exact h7 _
    case rule8 => exact h8
    case rule9 => exact h9 _ ‹_›
    case rule10 => exact h10 _ _ _ _ _ _ ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    case rule11 => subst_vars; exact h11 _ _ _ _ _ ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    case rule12 => subst_vars; exact h12 _ _ _ _ _ _ _ _ _ _ _ ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hrel _ _ _ ‹_› ‹_›, ‹_›, ‹_›, ‹_›⟩
    case rule13 => subst_vars; exact h13 _ _ _ _ _ _ ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    case rule14 => subst_vars; exact h14 _ _ _ _ _ ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    case rule15 => subst_vars; exact h15 _ _ _ _ _ _ _ _ _ _ _ ⟨‹_›, ‹_›, ‹_›, hrel _ _ _ ‹_› ‹_›, ‹_›, ‹_›, ‹_›⟩

/- HOL4: ∀a0 a1.
    ml_v_vals a0 a1 ⇔
    (∃b mlb. a0 = SBool b ∧ a1 = Conv (SOME (TypeStamp «SBool» 4 1)) [mlb] ∧ bool_val_rel b mlb) ∨
    (∃i. a0 = SNum i ∧ a1 = Conv (SOME (TypeStamp «SNum» 4 0)) [Litv (IntLit i)]) ∨
    (∃mlprim prim. a0 = Prim prim ∧ a1 = Conv (SOME (TypeStamp «Prim» 4 2)) [mlprim] ∧ prim_val_rel prim mlprim) ∨
    (∃s. a0 = Wrong s ∧ a1 = Conv (SOME (TypeStamp «Wrong» 4 5)) [Litv (StrLit (implode s))]) ∨
    (∃e env se xp xs.
       a0 = Proc se xs xp e ∧
       a1 = Conv (SOME (TypeStamp «Proc» 4 7)) [Closure env «k» (Fun «ts» (proc_ml xs xp (cps_transform e «k»)))] ∧
       scheme_env env ∧ env_rel se env) ∨
    (∃ks kv. a0 = Throw ks ∧ a1 = Conv (SOME (TypeStamp «Throw» 4 8)) [kv] ∧ cont_rel ks kv) ∨
    (∃l. a0 = PairP l ∧ a1 = Conv (SOME (TypeStamp «PairP» 4 4)) [Loc T l]) ∨
    a0 = Null ∧ a1 = Conv (SOME (TypeStamp «Null» 4 3)) [] -/
theorem ml_v_vals_cases (a0 : val) (a1 : v) :
    ml_v_vals a0 a1 =
      ((∃ b mlb, a0 = val.SBool b ∧ a1 = Conv (some (TypeStamp (implode (lit "SBool")) 4 1)) [mlb] ∧ bool_val_rel b mlb) ∨
        (∃ i, a0 = val.SNum i ∧ a1 = Conv (some (TypeStamp (implode (lit "SNum")) 4 0)) [Litv (IntLit i)]) ∨
          (∃ mlprim prim,
              a0 = val.Prim prim ∧
                a1 = Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [mlprim] ∧ prim_val_rel prim mlprim) ∨
            (∃ s,
                a0 = val.Wrong s ∧ a1 = Conv (some (TypeStamp (implode (lit "Wrong")) 4 5)) [Litv (StrLit (implode s))]) ∨
              (∃ e env se xp xs,
                  a0 = val.Proc se xs xp e ∧
                    a1 =
                        Conv (some (TypeStamp (implode (lit "Proc")) 4 7))
                          [Closure env (implode (lit "k"))
                              (Fun (implode (lit "ts")) (proc_ml xs xp (cps_transform e (implode (lit "k")))))] ∧
                      scheme_env env ∧ env_rel se env) ∨
                (∃ ks kv,
                    a0 = val.Throw ks ∧ a1 = Conv (some (TypeStamp (implode (lit "Throw")) 4 8)) [kv] ∧ cont_rel ks kv) ∨
                  (∃ l, a0 = val.PairP l ∧ a1 = Conv (some (TypeStamp (implode (lit "PairP")) 4 4)) [Loc True l]) ∨
                    a0 = val.Null ∧ a1 = Conv (some (TypeStamp (implode (lit "Null")) 4 3)) []) := by
  apply propext
  constructor
  · intro h
    cases h with
    | rule1 b mlb h => simp only [scheme_typestamp_eq]; exact Or.inl ⟨b, mlb, rfl, rfl, h⟩
    | rule2 i => simp only [scheme_typestamp_eq]; exact Or.inr (Or.inl ⟨i, rfl, rfl⟩)
    | rule3 m p h => simp only [scheme_typestamp_eq]; exact Or.inr (Or.inr (Or.inl ⟨m, p, rfl, rfl, h⟩))
    | rule4 s => simp only [scheme_typestamp_eq]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl, rfl⟩)))
    | rule5 e env se xp xs h => simp only [scheme_typestamp_eq]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, env, se, xp, xs, rfl, rfl, h⟩))))
    | rule6 ks kv h => simp only [scheme_typestamp_eq]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ks, kv, rfl, rfl, h⟩)))))
    | rule7 l => simp only [scheme_typestamp_eq]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩))))))
    | rule8 => simp only [scheme_typestamp_eq]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by constructor <;> first | rfl | trivial)))))))
  · rintro (⟨b, mlb, rfl, rfl, h⟩ | ⟨i, rfl, rfl⟩ | ⟨m, p, rfl, rfl, h⟩ | ⟨s, rfl, rfl⟩ | ⟨e, env, se, xp, xs, rfl, rfl, h⟩ |
      ⟨ks, kv, rfl, rfl, h⟩ | ⟨l, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simpa only [scheme_typestamp_eq] using ml_v_vals.rule1 b mlb h
    · simpa only [scheme_typestamp_eq] using ml_v_vals.rule2 i
    · simpa only [scheme_typestamp_eq] using ml_v_vals.rule3 m p h
    · simpa only [scheme_typestamp_eq] using ml_v_vals.rule4 s
    · simpa only [scheme_typestamp_eq] using ml_v_vals.rule5 e env se xp xs h
    · simpa only [scheme_typestamp_eq] using ml_v_vals.rule6 ks kv h
    · simpa only [scheme_typestamp_eq] using ml_v_vals.rule7 l
    · simpa only [scheme_typestamp_eq] using ml_v_vals.rule8

/- HOL4: ∀a2 a3.
    cont_rel a2 a3 ⇔
    (∃env. a2 = [] ∧ a3 = Closure env «t» (Var (Short «t»)) ∧ scheme_env env) ∨
    (∃env fe ks kv se te.
       a2 = (se,CondK te fe)::ks ∧
       a3 =
       Closure env «t»
         (Mat (Var (Short «t»))
            [(Pcon (SOME (Short «SBool»)) [Pcon (SOME (Short «False»)) []],cps_transform fe «k»);
             (Pany,cps_transform te «k»)]) ∧ cont_rel ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧ scheme_env env ∧
       env_rel se env) ∨
    (∃env es inner ks kv se.
       a2 = (se,ApplyK NONE es)::ks ∧ a3 = Closure env «t» inner ∧ cont_rel ks kv ∧
       nsLookup env.v (Short «k») = SOME kv ∧ inner = cps_transform_app (Var (Short «t»)) [] es «k» ∧ scheme_env env ∧
       env_rel se env) ∨
    (∃env es fn inner ks kv mlfn mlvs se t ts vs.
       a2 = (se,ApplyK (SOME (fn,vs)) es)::ks ∧ a3 = Closure env t inner ∧ cont_rel ks kv ∧
       nsLookup env.v (Short «k») = SOME kv ∧ (t,ts) = cps_app_ts vs ∧
       inner = cps_transform_app (Var (Short «t»)) (MAP (Var ∘ Short) (t::ts)) es «k» ∧ ml_v_vals fn mlfn ∧
       nsLookup env.v (Short «t») = SOME mlfn ∧ LIST_REL ml_v_vals vs mlvs ∧
       LIST_REL (λx mlv. nsLookup env.v (Short x) = SOME mlv) ts mlvs ∧ scheme_env env ∧ env_rel se env) ∨
    (∃e env es inner ks kv se.
       a2 = (se,BeginK es e)::ks ∧ a3 = Closure env «_» inner ∧ cont_rel ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧
       inner = cps_transform_seq «k» es e ∧ scheme_env env ∧ env_rel se env) ∨
    (∃env inner ks kv se x.
       a2 = (se,SetK x)::ks ∧ a3 = Closure env «t» inner ∧ cont_rel ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧
       inner = refunc_set (Var (Short «t»)) «k» x ∧ scheme_env env ∧ env_rel se env) ∨
    ∃bs e env inner ks kv mlvs se t ts x xvs.
      a2 = (se,LetinitK xvs x bs e)::ks ∧ a3 = Closure env t inner ∧ cont_rel ks kv ∧
      nsLookup env.v (Short «k») = SOME kv ∧ (t,ts) = cps_app_ts xvs ∧
      inner = cps_transform_letinit ((x,Var (Short t))::ZIP (MAP FST xvs,MAP (Var ∘ Short) ts)) bs e «k» ∧
      LIST_REL ml_v_vals (MAP SND xvs) mlvs ∧ LIST_REL (λx mlv. nsLookup env.v (Short x) = SOME mlv) ts mlvs ∧
      scheme_env env ∧ env_rel se env -/
theorem cont_rel_cases (a2 : List (fmap mlstring Nat × cont)) (a3 : v) :
    cont_rel a2 a3 =
      ((∃ env,
          a2 = [] ∧
            a3 = Closure env (implode (lit "t")) (Ident («namespace».Short (implode (lit "t")))) ∧ scheme_env env) ∨
        (∃ env fe ks kv se te,
            a2 = (se, cont.CondK te fe) :: ks ∧
              a3 =
                  Closure env (implode (lit "t"))
                    (Mat (Ident («namespace».Short (implode (lit "t"))))
                      [(Pcon (some («namespace».Short (implode (lit "SBool"))))
                            [Pcon (some («namespace».Short (implode (lit "False")))) []],
                          cps_transform fe (implode (lit "k"))),
                        (Pany, cps_transform te (implode (lit "k")))]) ∧
                cont_rel ks kv ∧
                  «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv ∧
                    scheme_env env ∧ env_rel se env) ∨
          (∃ env es inner ks kv se,
              a2 = (se, cont.ApplyK none es) :: ks ∧
                a3 = Closure env (implode (lit "t")) inner ∧
                  cont_rel ks kv ∧
                    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv ∧
                      inner =
                          cps_transform_app (Ident («namespace».Short (implode (lit "t")))) [] es (implode (lit "k")) ∧
                        scheme_env env ∧ env_rel se env) ∨
            (∃ env es fn inner ks kv mlfn mlvs se t ts vs,
                a2 = (se, cont.ApplyK (some (fn, vs)) es) :: ks ∧
                  a3 = Closure env t inner ∧
                    cont_rel ks kv ∧
                      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv ∧
                        (t, ts) = cps_app_ts vs ∧
                          inner =
                              cps_transform_app (Ident («namespace».Short (implode (lit "t"))))
                                (MAP (Ident ∘ «namespace».Short) (t :: ts)) es (implode (lit "k")) ∧
                            ml_v_vals fn mlfn ∧
                              «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "t"))) = some mlfn ∧
                                LIST_REL ml_v_vals vs mlvs ∧
                                  LIST_REL
                                      (fun x mlv => «namespace».nsLookup (sem_env.v env) («namespace».Short x) = some mlv)
                                      ts mlvs ∧
                                    scheme_env env ∧ env_rel se env) ∨
              (∃ e env es inner ks kv se,
                  a2 = (se, cont.BeginK es e) :: ks ∧
                    a3 = Closure env (implode (lit "_")) inner ∧
                      cont_rel ks kv ∧
                        «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv ∧
                          inner = cps_transform_seq (implode (lit "k")) es e ∧ scheme_env env ∧ env_rel se env) ∨
                (∃ env inner ks kv se x,
                    a2 = (se, cont.SetK x) :: ks ∧
                      a3 = Closure env (implode (lit "t")) inner ∧
                        cont_rel ks kv ∧
                          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv ∧
                            inner = refunc_set (Ident («namespace».Short (implode (lit "t")))) (implode (lit "k")) x ∧
                              scheme_env env ∧ env_rel se env) ∨
                  ∃ bs e env inner ks kv mlvs se t ts x xvs,
                    a2 = (se, cont.LetinitK xvs x bs e) :: ks ∧
                      a3 = Closure env t inner ∧
                        cont_rel ks kv ∧
                          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv ∧
                            (t, ts) = cps_app_ts xvs ∧
                              inner =
                                  cps_transform_letinit
                                    ((x, Ident («namespace».Short t)) ::
                                      ZIP (MAP Prod.fst xvs, MAP (Ident ∘ «namespace».Short) ts))
                                    bs e (implode (lit "k")) ∧
                                LIST_REL ml_v_vals (MAP Prod.snd xvs) mlvs ∧
                                  LIST_REL
                                      (fun x mlv => «namespace».nsLookup (sem_env.v env) («namespace».Short x) = some mlv)
                                      ts mlvs ∧
                                    scheme_env env ∧ env_rel se env) := by
  have hrel : ∀ (l1 : List val) (l2 : List v),
      LIST_REL ml_v_vals l1 l2 ↔ List.length l1 = List.length l2 ∧ ∀ x y, (x, y) ∈ List.zip l1 l2 → ml_v_vals x y := by
    intro l1
    induction l1 with
    | nil => intro l2; cases l2 <;> simp [LIST_REL]
    | cons a l1 ih =>
      intro l2
      cases l2 with
      | nil => simp [LIST_REL]
      | cons b l2 =>
        simp only [LIST_REL, ih l2, List.length_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, hl, h⟩
          refine ⟨by omega, fun x y hm => ?_⟩
          rcases hm with ⟨rfl, rfl⟩ | hm
          · exact hab
          · exact h x y hm
        · rintro ⟨hl, h⟩
          exact ⟨h a b (Or.inl ⟨rfl, rfl⟩), by omega, fun x y hm => h x y (Or.inr hm)⟩
  apply propext
  constructor
  · intro h
    cases h with
    | rule9 env h => exact Or.inl ⟨env, rfl, rfl, h⟩
    | rule10 env fe ks kv se te h1 h2 h3 h4 =>
      exact Or.inr (Or.inl ⟨env, fe, ks, kv, se, te, rfl, rfl, h1, h2, h3, h4⟩)
    | rule11 env es inner ks kv se h1 h2 h3 h4 h5 =>
      exact Or.inr (Or.inr (Or.inl ⟨env, es, inner, ks, kv, se, rfl, rfl, h1, h2, h3, h4, h5⟩))
    | rule12 env es fn inner ks kv mlfn mlvs se t ts vs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨env, es, fn, inner, ks, kv, mlfn, mlvs, se, t, ts, vs, rfl, rfl, h1, h2, h3, h4, h5,
        h6, (hrel _ _).2 ⟨h7, h8⟩, h9, h10, h11⟩)))
    | rule13 e env es inner ks kv se h1 h2 h3 h4 h5 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, env, es, inner, ks, kv, se, rfl, rfl, h1, h2, h3, h4, h5⟩))))
    | rule14 env inner ks kv se x h1 h2 h3 h4 h5 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨env, inner, ks, kv, se, x, rfl, rfl, h1, h2, h3, h4, h5⟩)))))
    | rule15 bs e env inner ks kv mlvs se t ts x xvs h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨bs, e, env, inner, ks, kv, mlvs, se, t, ts, x, xvs, rfl, rfl, h1, h2,
        h3, h4, (hrel _ _).2 ⟨h5, h6⟩, h7, h8, h9⟩)))))
  · rintro (⟨env, rfl, rfl, h⟩ | ⟨env, fe, ks, kv, se, te, rfl, rfl, h1, h2, h3, h4⟩ |
      ⟨env, es, inner, ks, kv, se, rfl, rfl, h1, h2, h3, h4, h5⟩ |
      ⟨env, es, fn, inner, ks, kv, mlfn, mlvs, se, t, ts, vs, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h9, h10, h11⟩ |
      ⟨e, env, es, inner, ks, kv, se, rfl, rfl, h1, h2, h3, h4, h5⟩ |
      ⟨env, inner, ks, kv, se, x, rfl, rfl, h1, h2, h3, h4, h5⟩ |
      ⟨bs, e, env, inner, ks, kv, mlvs, se, t, ts, x, xvs, rfl, rfl, h1, h2, h3, h4, h5, h7, h8, h9⟩)
    · exact cont_rel.rule9 env h
    · exact cont_rel.rule10 env fe ks kv se te h1 h2 h3 h4
    · exact cont_rel.rule11 env es inner ks kv se h1 h2 h3 h4 h5
    · exact cont_rel.rule12 env es fn inner ks kv mlfn mlvs se t ts vs h1 h2 h3 h4 h5 h6 ((hrel _ _).1 h7).1
        ((hrel _ _).1 h7).2 h9 h10 h11
    · exact cont_rel.rule13 e env es inner ks kv se h1 h2 h3 h4 h5
    · exact cont_rel.rule14 env inner ks kv se x h1 h2 h3 h4 h5
    · exact cont_rel.rule15 bs e env inner ks kv mlvs se t ts x xvs h1 h2 h3 h4 ((hrel _ _).1 h5).1 ((hrel _ _).1 h5).2 h7 h8 h9

/- HOL4: ∀v mlv.
    ml_v_vals v mlv ⇒
    ∃cons type pos vs.
      mlv = Conv (SOME (TypeStamp cons type pos)) vs ∧ (∃sbool_pos. TypeStamp «SBool» type sbool_pos = scheme_typestamp «SBool») ∧
      (cons = «SNum» ⇒ TypeStamp cons type pos = scheme_typestamp «SNum») ∧ (cons = «SBool» ⇒ TypeStamp cons type pos = scheme_typestamp «SBool») ∧
      (cons = «PairP» ⇒ TypeStamp cons type pos = scheme_typestamp «PairP») ∧ (cons = «Null» ⇒ TypeStamp cons type pos = scheme_typestamp «Null») -/
theorem mlv_always_conv (v : val) (mlv : semanticPrimitives.v) :
    ml_v_vals v mlv →
      ∃ cons type pos vs,
        mlv = Conv (some (TypeStamp cons type pos)) vs ∧
          (∃ sbool_pos, TypeStamp (implode (lit "SBool")) type sbool_pos = scheme_typestamp (implode (lit "SBool"))) ∧
            (cons = implode (lit "SNum") → TypeStamp cons type pos = scheme_typestamp (implode (lit "SNum"))) ∧
              (cons = implode (lit "SBool") → TypeStamp cons type pos = scheme_typestamp (implode (lit "SBool"))) ∧
                (cons = implode (lit "PairP") → TypeStamp cons type pos = scheme_typestamp (implode (lit "PairP"))) ∧
                  (cons = implode (lit "Null") → TypeStamp cons type pos = scheme_typestamp (implode (lit "Null"))) := by
  rw [ml_v_vals_cases]
  rintro (⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ |
    ⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩) <;>
    refine ⟨_, _, _, _, rfl, ⟨1, by simp only [scheme_typestamp_eq]⟩, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> simp +decide [mlstring.implode] at h <;> simp only [scheme_typestamp_eq]

/- HOL4: ∀v mlv.
    ml_v_vals v mlv ⇒
    ∃cons pos vs.
      mlv = Conv (SOME (TypeStamp cons 4 pos)) vs ∧ (cons = «SNum» ⇒ pos = 0) ∧ (cons = «SBool» ⇒ pos = 1) ∧
      (cons = «PairP» ⇒ pos = 4) ∧ (cons = «Null» ⇒ pos = 3) -/
theorem mlv_always_conv_2 (v : val) (mlv : semanticPrimitives.v) :
    ml_v_vals v mlv →
      ∃ cons pos vs,
        mlv = Conv (some (TypeStamp cons 4 pos)) vs ∧
          (cons = implode (lit "SNum") → pos = 0) ∧
            (cons = implode (lit "SBool") → pos = 1) ∧
              (cons = implode (lit "PairP") → pos = 4) ∧ (cons = implode (lit "Null") → pos = 3) := by
  rw [ml_v_vals_cases]
  rintro (⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ |
    ⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩) <;>
    refine ⟨_, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> simp +decide [mlstring.implode] at h <;> rfl

/- HOL4: helper -/
theorem scheme_LIST_REL_eval {ffi : Type} [Nonempty ffi] (env : sem_env v) :
    ∀ (es : List ast.exp) (vs : List v),
      LIST_REL (fun e v => ∀ (st : state ffi), evaluate st env [e] = (st, Rval [v])) es vs →
        ∀ (st : state ffi), evaluate st env es = (st, Rval vs) := by
  intro es
  induction es with
  | nil => intro vs h st; cases vs <;> simp [LIST_REL] at h; exact evaluateProps.evaluate_nil st env
  | cons e es ih =>
    intro vs h st
    cases vs with
    | nil => simp [LIST_REL] at h
    | cons x vs =>
      rw [evaluateProps.evaluate_cons, h.1 st]
      simp [ih vs h.2 st]

/- HOL4: helper -/
theorem scheme_LIST_REL_reverse {α β : Type} (R : α → β → Prop) :
    ∀ (es : List α) (vs : List β), LIST_REL R es vs → LIST_REL R (List.reverse es) (List.reverse vs) := by
  have snoc : ∀ (l : List α) (ws : List β) a b, LIST_REL R l ws → R a b → LIST_REL R (l ++ [a]) (ws ++ [b]) := by
    intro l
    induction l with
    | nil => intro ws a b h hr; cases ws <;> simp_all [LIST_REL]
    | cons x l ih =>
      intro ws a b h hr
      cases ws with
      | nil => simp [LIST_REL] at h
      | cons y ws => exact ⟨h.1, ih ws a b h.2 hr⟩
  intro es
  induction es with
  | nil => intro vs h; cases vs <;> simp_all [LIST_REL]
  | cons e es ih =>
    intro vs h
    cases vs with
    | nil => simp [LIST_REL] at h
    | cons x vs =>
      rw [List.reverse_cons, List.reverse_cons]
      exact snoc _ _ _ _ (ih vs h.2) h.1

/- HOL4: helper: the seven operations of `do_app` that the ML code of Scheme uses (Lean unfolds the whole function too slowly) -/
theorem scheme_do_app {φ : Type} (s : List (store_v v)) (t : ffi_state φ) :
    (∀ x y, semanticPrimitives.do_app (s, t) Equality [x, y] = (match semanticPrimitives.do_eq x y with
        | .Eq_type_error => none
        | .Eq_val r => some ((s, t), Rval (semanticPrimitives.Boolv r)))) ∧
      (∀ b n x, semanticPrimitives.do_app (s, t) ast.op.Opassign [Loc b n, x] = (match semanticPrimitives.store_assign n (Refv x) s with
          | some s' => some ((s', t), Rval (Conv none []))
          | none => none)) ∧
        (∀ x, semanticPrimitives.do_app (s, t) ast.op.Opref [x] = (let (s', k) := semanticPrimitives.store_alloc (Refv x) s;
            some ((s', t), Rval (Loc True k)))) ∧
          (∀ b n, semanticPrimitives.do_app (s, t) ast.op.Opderef [Loc b n] = (match semanticPrimitives.store_lookup n s with
              | some (.Refv x) => some ((s, t), Rval x)
              | _ => none)) ∧
            (∀ vs, semanticPrimitives.do_app (s, t) AallocFixed vs = (let (s', k) := semanticPrimitives.store_alloc (semanticPrimitives.store_v.Varray vs) s;
                some ((s', t), Rval (Loc True k)))) ∧
              (∀ b n i, semanticPrimitives.do_app (s, t) Asub [Loc b n, Litv (ast.lit.IntLit i)] = (match semanticPrimitives.store_lookup n s with
                  | some (.Varray vs) =>
                    if i < 0 then some ((s, t), Rerr (.Rraise semanticPrimitives.sub_exn_v))
                    else if Num (ABS (I i)) ≥ LENGTH vs then some ((s, t), Rerr (.Rraise semanticPrimitives.sub_exn_v))
                    else some ((s, t), Rval (EL (Num (ABS (I i))) vs))
                  | _ => none)) ∧
                (∀ a ty vs, semanticPrimitives.do_app (s, t) (Arith a ty) vs = (if EVERY (semanticPrimitives.check_type ty) vs then
                    match semanticPrimitives.do_arith a ty vs with
                    | some (Sum.inr r) => some ((s, t), Rval r)
                    | some (Sum.inl e) => some ((s, t), Rerr (.Rraise e))
                    | none => none
                  else none)) := by
  exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/- HOL4: helper -/
theorem scheme_con_eval {ffi : Type} [Nonempty ffi] (env : sem_env v) (st : state ffi) (c : mlstring)
    (es : List ast.exp) (vs : List v) (n : Nat) (s : stamp) :
    «namespace».nsLookup scheme_cons_env («namespace».Short c) = some (n, s) →
      sem_env.c env = scheme_cons_env →
        LIST_REL (fun e v => ∀ (st : state ffi), evaluate st env [e] = (st, Rval [v])) es vs →
          List.length es = n →
            evaluate st env [Con (some («namespace».Short c)) es] = (st, Rval [Conv (some s) vs]) := by
  intro hl hc hr hn
  have h1 := scheme_LIST_REL_eval env _ _ (scheme_LIST_REL_reverse _ es vs hr) st
  have h2 : semanticPrimitives.do_con_check (sem_env.c env) (some («namespace».Short c)) (LENGTH es) := by
    simp [semanticPrimitives.do_con_check, hc, hl, LENGTH, hn]
  rw [evaluate, if_pos h2, h1]
  simp [semanticPrimitives.build_conv, hc, hl, REVERSE]

/- HOL4: ∀env. scheme_env env ⇒ EVERY (λc. nsLookup env.c (Short c) = nsLookup scheme_cons_env (Short c)) scheme_conses -/
theorem scheme_cons_lookup (env : sem_env v) :
    scheme_env env →
      EVERY
        (fun c =>
          «namespace».nsLookup (sem_env.c env) («namespace».Short c) =
            «namespace».nsLookup scheme_cons_env («namespace».Short c))
        scheme_conses := by
  have h : ∀ l : List mlstring, EVERY (fun c => True) l := by
    intro l; induction l with
    | nil => trivial
    | cons a l ih => exact ⟨trivial, ih⟩
  intro he
  have hc : sem_env.c env = scheme_cons_env := he.1
  simp only [hc]
  exact h _

/- HOL4: ∀env. scheme_env_app env ⇒ EVERY (λc. nsLookup env.c (Short c) = nsLookup scheme_cons_env (Short c)) scheme_conses -/
theorem scheme_app_cons_lookup (env : sem_env v) :
    scheme_env_app env →
      EVERY
        (fun c =>
          «namespace».nsLookup (sem_env.c env) («namespace».Short c) =
            «namespace».nsLookup scheme_cons_env («namespace».Short c))
        scheme_conses := by
  have h : ∀ l : List mlstring, EVERY (fun c => True) l := by
    intro l; induction l with
    | nil => trivial
    | cons a l ih => exact ⟨trivial, ih⟩
  intro he
  have hc : sem_env.c env = scheme_cons_env := he.1
  simp only [hc]
  exact h _

/- HOL4: EVERY (λc. nsLookup scheme_cons_env (Short c) = nsLookup scheme_cons_env (Short c)) scheme_conses -/
theorem scheme_env_cons_lookup :
    EVERY
      (fun c =>
        «namespace».nsLookup scheme_cons_env («namespace».Short c) =
          «namespace».nsLookup scheme_cons_env («namespace».Short c))
      scheme_conses := by
  generalize scheme_conses = l
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨rfl, ih⟩

/- HOL4: ∀P Q n.
    0 < n ⇒
    ((∀es vs. LIST_REL P es vs ∧ LENGTH es = n ⇒ Q es vs) ⇔
     ∀e v es vs. LIST_REL P es vs ∧ LENGTH es = n − 1 ⇒ P e v ⇒ Q (e::es) (v::vs)) -/
theorem factor_LIST_REL {α β : Type} [Nonempty α] [Nonempty β] (P : α → β → Prop) (Q : List α → List β → Prop) (n : Nat) :
    0 < n →
      (∀ (es : List α) (vs : List β), LIST_REL P es vs ∧ LENGTH es = n → Q es vs) =
        ∀ (e : α) (v : β) (es : List α) (vs : List β),
          LIST_REL P es vs ∧ LENGTH es = n - 1 → P e v → Q (e :: es) (v :: vs) := by
  intro hn
  apply propext
  constructor
  · intro h e v es vs ⟨hr, hl⟩ hp
    refine h (e :: es) (v :: vs) ⟨⟨hp, hr⟩, ?_⟩
    simp only [LENGTH, List.length_cons] at hl ⊢
    omega
  · intro h es vs ⟨hr, hl⟩
    cases es with
    | nil => simp [LENGTH] at hl; omega
    | cons e es =>
      cases vs with
      | nil => simp [LIST_REL] at hr
      | cons v vs =>
        refine h e v es vs ⟨hr.2, ?_⟩ hr.1
        simp only [LENGTH, List.length_cons] at hl ⊢
        omega

/- HOL4: ∀env.
    scheme_env env ⇒
    EVERY
      (λc.
         ∀es vs.
           case nsLookup scheme_cons_env (Short c) of
             NONE => ARB
           | SOME (l,ts) =>
             LIST_REL (λe v. ∀st. trivial_eval st env e v) es vs ∧ LENGTH es = l ⇒
             ∀st. trivial_eval st env (Con (SOME (Short c)) es) (Conv (SOME (scheme_typestamp c)) vs)) scheme_conses -/
theorem cons_trivial_eval {ffi : Type} [Nonempty ffi] (env : sem_env v) :
    scheme_env env →
      EVERY
        (fun c =>
          ∀ (es : List ast.exp) (vs : List v),
            match «namespace».nsLookup scheme_cons_env («namespace».Short c) with
            | none => ARB
            | some v1 =>
              match v1 with
              | (l, _) =>
                LIST_REL (fun e v => ∀ (st : state ffi), trivial_eval st env e v) es vs ∧ LENGTH es = l →
                  ∀ (st : state ffi),
                    trivial_eval st env (Con (some («namespace».Short c)) es) (Conv (some (scheme_typestamp c)) vs))
        scheme_conses := by
  intro h
  have hc : sem_env.c env = scheme_cons_env := h.1
  have hs : EVERY (fun c => ∃ x, «namespace».nsLookup scheme_cons_env («namespace».Short c) = some x) scheme_conses := by
    simp +decide [EVERY, scheme_conses, scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]
  revert hs
  generalize scheme_conses = l
  induction l with
  | nil => intro _; trivial
  | cons c l ih =>
    intro ⟨⟨⟨n, s⟩, hl⟩, hs⟩
    refine ⟨fun es vs => ?_, ih hs⟩
    have ht : scheme_typestamp c = s := by simp [scheme_typestamp, hl, THE]
    rw [hl, ht]
    intro ⟨hr, hn⟩ st
    exact scheme_con_eval env st c es vs n s hl hc hr (by simpa [LENGTH] using hn)
attribute [hol_ss] cons_trivial_eval

/- HOL4: (∀env e v st.
     scheme_env env ⇒
     (∀st. evaluate st env [e] = (st,Rval [v])) ⇒
     evaluate st env [Con (SOME (Short «Throw»)) [e]] = (st,Rval [Conv (SOME (TypeStamp «Throw» 4 8)) [v]])) ∧
  (∀env e v st.
     scheme_env env ⇒
     (∀st. evaluate st env [e] = (st,Rval [v])) ⇒
     evaluate st env [Con (SOME (Short «Proc»)) [e]] = (st,Rval [Conv (SOME (TypeStamp «Proc» 4 7)) [v]])) ∧
  (∀env e v st.
     scheme_env env ⇒
     (∀st. evaluate st env [e] = (st,Rval [v])) ⇒
     evaluate st env [Con (SOME (Short «Ex»)) [e]] = (st,Rval [Conv (SOME (TypeStamp «Ex» 4 6)) [v]])) ∧
  (∀env e v st.
     scheme_env env ⇒
     (∀st. evaluate st env [e] = (st,Rval [v])) ⇒
     evaluate st env [Con (SOME (Short «Wrong»)) [e]] = (st,Rval [Conv (SOME (TypeStamp «Wrong» 4 5)) [v]])) ∧
  (∀env e v st.
     scheme_env env ⇒
     (∀st. evaluate st env [e] = (st,Rval [v])) ⇒
     evaluate st env [Con (SOME (Short «PairP»)) [e]] = (st,Rval [Conv (SOME (TypeStamp «PairP» 4 4)) [v]])) ∧
  (∀env st.
     scheme_env env ⇒ evaluate st env [Con (SOME (Short «Null»)) []] = (st,Rval [Conv (SOME (TypeStamp «Null» 4 3)) []])) ∧
  (∀env e v st.
     scheme_env env ⇒
     (∀st. evaluate st env [e] = (st,Rval [v])) ⇒
     evaluate st env [Con (SOME (Short «Prim»)) [e]] = (st,Rval [Conv (SOME (TypeStamp «Prim» 4 2)) [v]])) ∧
  (∀env e v st.
     scheme_env env ⇒
     (∀st. evaluate st env [e] = (st,Rval [v])) ⇒
     evaluate st env [Con (SOME (Short «SBool»)) [e]] = (st,Rval [Conv (SOME (TypeStamp «SBool» 4 1)) [v]])) ∧
  (∀env e v st.
     scheme_env env ⇒
     (∀st. evaluate st env [e] = (st,Rval [v])) ⇒
     evaluate st env [Con (SOME (Short «SNum»)) [e]] = (st,Rval [Conv (SOME (TypeStamp «SNum» 4 0)) [v]])) ∧
  (∀env st.
     scheme_env env ⇒
     evaluate st env [Con (SOME (Short «IsPair»)) []] = (st,Rval [Conv (SOME (TypeStamp «IsPair» 3 9)) []])) ∧
  (∀env st.
     scheme_env env ⇒
     evaluate st env [Con (SOME (Short «IsNull»)) []] = (st,Rval [Conv (SOME (TypeStamp «IsNull» 3 8)) []])) ∧
  (∀env st.
     scheme_env env ⇒ evaluate st env [Con (SOME (Short «Cdr»)) []] = (st,Rval [Conv (SOME (TypeStamp «Cdr» 3 7)) []])) ∧
  (∀env st.
     scheme_env env ⇒ evaluate st env [Con (SOME (Short «Car»)) []] = (st,Rval [Conv (SOME (TypeStamp «Car» 3 6)) []])) ∧
  (∀env st.
     scheme_env env ⇒ evaluate st env [Con (SOME (Short «Cons»)) []] = (st,Rval [Conv (SOME (TypeStamp «Cons» 3 5)) []])) ∧
  (∀env st.
     scheme_env env ⇒
     evaluate st env [Con (SOME (Short «CallCC»)) []] = (st,Rval [Conv (SOME (TypeStamp «CallCC» 3 4)) []])) ∧
  (∀env st.
     scheme_env env ⇒ evaluate st env [Con (SOME (Short «SEqv»)) []] = (st,Rval [Conv (SOME (TypeStamp «SEqv» 3 3)) []])) ∧
  (∀env st.
     scheme_env env ⇒
     evaluate st env [Con (SOME (Short «SMinus»)) []] = (st,Rval [Conv (SOME (TypeStamp «SMinus» 3 2)) []])) ∧
  (∀env st.
     scheme_env env ⇒ evaluate st env [Con (SOME (Short «SMul»)) []] = (st,Rval [Conv (SOME (TypeStamp «SMul» 3 1)) []])) ∧
  (∀env st.
     scheme_env env ⇒ evaluate st env [Con (SOME (Short «SAdd»)) []] = (st,Rval [Conv (SOME (TypeStamp «SAdd» 3 0)) []])) ∧
  (∀env e v st.
     scheme_env env ⇒
     (∀st. evaluate st env [e] = (st,Rval [v])) ⇒
     evaluate st env [Con (SOME (Short «Some»)) [e]] = (st,Rval [Conv (SOME (TypeStamp «Some» 2 1)) [v]])) ∧
  (∀env st.
     scheme_env env ⇒ evaluate st env [Con (SOME (Short «None»)) []] = (st,Rval [Conv (SOME (TypeStamp «None» 2 0)) []])) ∧
  (∀env e v e' v' st.
     scheme_env env ⇒
     (∀st. evaluate st env [e'] = (st,Rval [v'])) ⇒
     (∀st. evaluate st env [e] = (st,Rval [v])) ⇒
     evaluate st env [Con (SOME (Short «::»)) [e; e']] = (st,Rval [Conv (SOME (TypeStamp «::» 1 1)) [v; v']])) ∧
  (∀env st.
     scheme_env env ⇒ evaluate st env [Con (SOME (Short «[]»)) []] = (st,Rval [Conv (SOME (TypeStamp «[]» 1 0)) []])) ∧
  (∀env st.
     scheme_env env ⇒ evaluate st env [Con (SOME (Short «True»)) []] = (st,Rval [Conv (SOME (TypeStamp «True» 0 1)) []])) ∧
  (∀env st.
     scheme_env env ⇒
     evaluate st env [Con (SOME (Short «False»)) []] = (st,Rval [Conv (SOME (TypeStamp «False» 0 0)) []])) ∧
  (∀env st.
     scheme_env env ⇒ evaluate st env [Con (SOME (Short «Subscript»)) []] = (st,Rval [Conv (SOME (ExnStamp 3)) []])) ∧
  (∀env st. scheme_env env ⇒ evaluate st env [Con (SOME (Short «Div»)) []] = (st,Rval [Conv (SOME (ExnStamp 2)) []])) ∧
  (∀env st. scheme_env env ⇒ evaluate st env [Con (SOME (Short «Chr»)) []] = (st,Rval [Conv (SOME (ExnStamp 1)) []])) ∧
  ∀env st. scheme_env env ⇒ evaluate st env [Con (SOME (Short «Bind»)) []] = (st,Rval [Conv (SOME (ExnStamp 0)) []]) -/
theorem cons_trivial_eval_2 {ffi : Type} [Nonempty ffi] :
    (∀ (env : sem_env v) (e : ast.exp) (v : v) (st : state ffi),
        scheme_env env →
          (∀ (st : state ffi), evaluate st env [e] = (st, Rval [v])) →
            evaluate st env [Con (some («namespace».Short (implode (lit "Throw")))) [e]] =
              (st, Rval [Conv (some (TypeStamp (implode (lit "Throw")) 4 8)) [v]])) ∧
      (∀ (env : sem_env v) (e : ast.exp) (v : v) (st : state ffi),
          scheme_env env →
            (∀ (st : state ffi), evaluate st env [e] = (st, Rval [v])) →
              evaluate st env [Con (some («namespace».Short (implode (lit "Proc")))) [e]] =
                (st, Rval [Conv (some (TypeStamp (implode (lit "Proc")) 4 7)) [v]])) ∧
        (∀ (env : sem_env v) (e : ast.exp) (v : v) (st : state ffi),
            scheme_env env →
              (∀ (st : state ffi), evaluate st env [e] = (st, Rval [v])) →
                evaluate st env [Con (some («namespace».Short (implode (lit "Ex")))) [e]] =
                  (st, Rval [Conv (some (TypeStamp (implode (lit "Ex")) 4 6)) [v]])) ∧
          (∀ (env : sem_env v) (e : ast.exp) (v : v) (st : state ffi),
              scheme_env env →
                (∀ (st : state ffi), evaluate st env [e] = (st, Rval [v])) →
                  evaluate st env [Con (some («namespace».Short (implode (lit "Wrong")))) [e]] =
                    (st, Rval [Conv (some (TypeStamp (implode (lit "Wrong")) 4 5)) [v]])) ∧
            (∀ (env : sem_env v) (e : ast.exp) (v : v) (st : state ffi),
                scheme_env env →
                  (∀ (st : state ffi), evaluate st env [e] = (st, Rval [v])) →
                    evaluate st env [Con (some («namespace».Short (implode (lit "PairP")))) [e]] =
                      (st, Rval [Conv (some (TypeStamp (implode (lit "PairP")) 4 4)) [v]])) ∧
              (∀ (env : sem_env v) (st : state ffi),
                  scheme_env env →
                    evaluate st env [Con (some («namespace».Short (implode (lit "Null")))) []] =
                      (st, Rval [Conv (some (TypeStamp (implode (lit "Null")) 4 3)) []])) ∧
                (∀ (env : sem_env v) (e : ast.exp) (v : v) (st : state ffi),
                    scheme_env env →
                      (∀ (st : state ffi), evaluate st env [e] = (st, Rval [v])) →
                        evaluate st env [Con (some («namespace».Short (implode (lit "Prim")))) [e]] =
                          (st, Rval [Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [v]])) ∧
                  (∀ (env : sem_env v) (e : ast.exp) (v : v) (st : state ffi),
                      scheme_env env →
                        (∀ (st : state ffi), evaluate st env [e] = (st, Rval [v])) →
                          evaluate st env [Con (some («namespace».Short (implode (lit "SBool")))) [e]] =
                            (st, Rval [Conv (some (TypeStamp (implode (lit "SBool")) 4 1)) [v]])) ∧
                    (∀ (env : sem_env v) (e : ast.exp) (v : v) (st : state ffi),
                        scheme_env env →
                          (∀ (st : state ffi), evaluate st env [e] = (st, Rval [v])) →
                            evaluate st env [Con (some («namespace».Short (implode (lit "SNum")))) [e]] =
                              (st, Rval [Conv (some (TypeStamp (implode (lit "SNum")) 4 0)) [v]])) ∧
                      (∀ (env : sem_env v) (st : state ffi),
                          scheme_env env →
                            evaluate st env [Con (some («namespace».Short (implode (lit "IsPair")))) []] =
                              (st, Rval [Conv (some (TypeStamp (implode (lit "IsPair")) 3 9)) []])) ∧
                        (∀ (env : sem_env v) (st : state ffi),
                            scheme_env env →
                              evaluate st env [Con (some («namespace».Short (implode (lit "IsNull")))) []] =
                                (st, Rval [Conv (some (TypeStamp (implode (lit "IsNull")) 3 8)) []])) ∧
                          (∀ (env : sem_env v) (st : state ffi),
                              scheme_env env →
                                evaluate st env [Con (some («namespace».Short (implode (lit "Cdr")))) []] =
                                  (st, Rval [Conv (some (TypeStamp (implode (lit "Cdr")) 3 7)) []])) ∧
                            (∀ (env : sem_env v) (st : state ffi),
                                scheme_env env →
                                  evaluate st env [Con (some («namespace».Short (implode (lit "Car")))) []] =
                                    (st, Rval [Conv (some (TypeStamp (implode (lit "Car")) 3 6)) []])) ∧
                              (∀ (env : sem_env v) (st : state ffi),
                                  scheme_env env →
                                    evaluate st env [Con (some («namespace».Short (implode (lit "Cons")))) []] =
                                      (st, Rval [Conv (some (TypeStamp (implode (lit "Cons")) 3 5)) []])) ∧
                                (∀ (env : sem_env v) (st : state ffi),
                                    scheme_env env →
                                      evaluate st env [Con (some («namespace».Short (implode (lit "CallCC")))) []] =
                                        (st, Rval [Conv (some (TypeStamp (implode (lit "CallCC")) 3 4)) []])) ∧
                                  (∀ (env : sem_env v) (st : state ffi),
                                      scheme_env env →
                                        evaluate st env [Con (some («namespace».Short (implode (lit "SEqv")))) []] =
                                          (st, Rval [Conv (some (TypeStamp (implode (lit "SEqv")) 3 3)) []])) ∧
                                    (∀ (env : sem_env v) (st : state ffi),
                                        scheme_env env →
                                          evaluate st env [Con (some («namespace».Short (implode (lit "SMinus")))) []] =
                                            (st, Rval [Conv (some (TypeStamp (implode (lit "SMinus")) 3 2)) []])) ∧
                                      (∀ (env : sem_env v) (st : state ffi),
                                          scheme_env env →
                                            evaluate st env [Con (some («namespace».Short (implode (lit "SMul")))) []] =
                                              (st, Rval [Conv (some (TypeStamp (implode (lit "SMul")) 3 1)) []])) ∧
                                        (∀ (env : sem_env v) (st : state ffi),
                                            scheme_env env →
                                              evaluate st env [Con (some («namespace».Short (implode (lit "SAdd")))) []] =
                                                (st, Rval [Conv (some (TypeStamp (implode (lit "SAdd")) 3 0)) []])) ∧
                                          (∀ (env : sem_env v) (e : ast.exp) (v : v) (st : state ffi),
                                              scheme_env env →
                                                (∀ (st : state ffi), evaluate st env [e] = (st, Rval [v])) →
                                                  evaluate st env
                                                      [Con (some («namespace».Short (implode (lit "Some")))) [e]] =
                                                    (st, Rval [Conv (some (TypeStamp (implode (lit "Some")) 2 1)) [v]])) ∧
                                            (∀ (env : sem_env v) (st : state ffi),
                                                scheme_env env →
                                                  evaluate st env
                                                      [Con (some («namespace».Short (implode (lit "None")))) []] =
                                                    (st, Rval [Conv (some (TypeStamp (implode (lit "None")) 2 0)) []])) ∧
                                              (∀ (env : sem_env v) (e : ast.exp) (v : v) (e' : ast.exp)
                                                  (v' : semanticPrimitives.v) (st : state ffi),
                                                  scheme_env env →
                                                    (∀ (st : state ffi), evaluate st env [e'] = (st, Rval [v'])) →
                                                      (∀ (st : state ffi), evaluate st env [e] = (st, Rval [v])) →
                                                        evaluate st env
                                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                                [e, e']] =
                                                          (st,
                                                            Rval
                                                              [Conv (some (TypeStamp (implode (lit "::")) 1 1))
                                                                  [v, v']])) ∧
                                                (∀ (env : sem_env v) (st : state ffi),
                                                    scheme_env env →
                                                      evaluate st env
                                                          [Con (some («namespace».Short (implode (lit "[]")))) []] =
                                                        (st,
                                                          Rval [Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []])) ∧
                                                  (∀ (env : sem_env v) (st : state ffi),
                                                      scheme_env env →
                                                        evaluate st env
                                                            [Con (some («namespace».Short (implode (lit "True")))) []] =
                                                          (st,
                                                            Rval
                                                              [Conv (some (TypeStamp (implode (lit "True")) 0 1)) []])) ∧
                                                    (∀ (env : sem_env v) (st : state ffi),
                                                        scheme_env env →
                                                          evaluate st env
                                                              [Con (some («namespace».Short (implode (lit "False"))))
                                                                  []] =
                                                            (st,
                                                              Rval
                                                                [Conv (some (TypeStamp (implode (lit "False")) 0 0))
                                                                    []])) ∧
                                                      (∀ (env : sem_env v) (st : state ffi),
                                                          scheme_env env →
                                                            evaluate st env
                                                                [Con
                                                                    (some («namespace».Short (implode (lit "Subscript"))))
                                                                    []] =
                                                              (st, Rval [Conv (some (ExnStamp 3)) []])) ∧
                                                        (∀ (env : sem_env v) (st : state ffi),
                                                            scheme_env env →
                                                              evaluate st env
                                                                  [Con (some («namespace».Short (implode (lit "Div"))))
                                                                      []] =
                                                                (st, Rval [Conv (some (ExnStamp 2)) []])) ∧
                                                          (∀ (env : sem_env v) (st : state ffi),
                                                              scheme_env env →
                                                                evaluate st env
                                                                    [Con (some («namespace».Short (implode (lit "Chr"))))
                                                                        []] =
                                                                  (st, Rval [Conv (some (ExnStamp 1)) []])) ∧
                                                            ∀ (env : sem_env v) (st : state ffi),
                                                              scheme_env env →
                                                                evaluate st env
                                                                    [Con (some («namespace».Short (implode (lit "Bind"))))
                                                                        []] =
                                                                  (st, Rval [Conv (some (ExnStamp 0)) []]) := by
  have lk : ∀ (env : sem_env v), scheme_env env → sem_env.c env = scheme_cons_env := fun env h => h.1
  repeat' (apply And.intro)
  all_goals intros
  all_goals first
    | (refine scheme_con_eval _ _ _ [] [] 0 _ ?_ (lk _ ‹_›) trivial rfl
       simp +decide [scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]; done)
    | (refine scheme_con_eval _ _ _ [_] [_] 1 _ ?_ (lk _ ‹_›) ⟨‹_›, trivial⟩ rfl
       simp +decide [scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]; done)
    | (refine scheme_con_eval _ _ _ [_, _] [_, _] 2 _ ?_ (lk _ ‹_›) ⟨by assumption, by assumption, trivial⟩ rfl
       simp +decide [scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]; done)

/- HOL4: ∀env st l. trivial_eval st env (Lit l) (Litv l) -/
theorem lit_trivial_eval {ffi : Type} [Nonempty ffi] (env : sem_env v) (st : state ffi) (l : ast.lit) :
    trivial_eval st env (Lit l) (Litv l) := by
  hol4 ⟨env st l⟩ (simp_ [trivial_eval, evaluate])

/- HOL4: ∀env st l. evaluate st env [Lit l] = (st,Rval [Litv l]) -/
theorem lit_trivial_eval_2 {ffi : Type} [Nonempty ffi] (env : sem_env v) (st : state ffi) (l : ast.lit) :
    evaluate st env [Lit l] = (st, Rval [Litv l]) := by
  simp [evaluate]

/- HOL4: ∀env st x v. nsLookup env.v (Short x) = SOME v ⇒ trivial_eval st env (Var (Short x)) v -/
theorem var_trivial_eval {ffi : Type} [Nonempty ffi] (env : sem_env v) (st : state ffi) (x : mlstring) (v : semanticPrimitives.v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short x) = some v →
      trivial_eval st env (Ident («namespace».Short x)) v := by
  intro h; simp [trivial_eval, evaluate, h]
attribute [hol_ss] var_trivial_eval

/- HOL4: ∀env st x v. nsLookup env.v (Short x) = SOME v ⇒ evaluate st env [Var (Short x)] = (st,Rval [v]) -/
theorem var_trivial_eval_2 {ffi : Type} [Nonempty ffi] (env : sem_env v) (st : state ffi) (x : mlstring) (v : semanticPrimitives.v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short x) = some v →
      evaluate st env [Ident («namespace».Short x)] = (st, Rval [v]) := by
  intro h; simp [evaluate, h]

/- HOL4: ∀env. env_rel FEMPTY env -/
theorem env_rel_FEMPTY (env : sem_env v) : env_rel FEMPTY env := by
  exact env_rel.rule1 _ _ (fun x hx => by simp [FDOM, FEMPTY] at hx)
attribute [hol_ss] env_rel_FEMPTY

/- HOL4: ∀se env env_v x l.
    env_rel se (env with v := env_v) ⇒ env_rel se⟨x ↦ l⟩ (env with v := nsBind («var» ^ x) (Loc T l) env_v) -/
theorem env_rel_FUPDATE {α : Type} [Nonempty α] (se : fmap mlstring Nat) (env : sem_env α) (env_v : «namespace».namespace mlstring mlstring v) (x : mlstring) (l : Nat) :
    env_rel se { env with v := env_v } →
      env_rel (FUPDATE se (x, l)) { env with v := «namespace».nsBind (strcat (implode (lit "var")) x) (Loc True l) env_v } := by
  intro h
  cases h with
  | rule1 h =>
    constructor
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      simp [FAPPLY, FUPDATE, «namespace».nsLookup, «namespace».nsBind] 
      cases env_v; simp [«namespace».nsBind, «namespace».nsLookup, ALOOKUP]
    · have hy' : FDOM se y := by simpa [FDOM, FUPDATE, hyx] using hy
      have ha : FAPPLY (FUPDATE se (x, l)) y = FAPPLY se y := by simp [FAPPLY, FUPDATE, hyx]
      have hn : strcat (implode (lit "var")) y ≠ strcat (implode (lit "var")) x := by
        intro hc
        have := congrArg mlstring.explode hc
        rw [mlstring.explode_strcat, mlstring.explode_strcat] at this
        have := congrArg mlstring.implode (List.append_cancel_left this)
        rw [mlstring.implode_explode, mlstring.implode_explode] at this
        exact hyx this
      have := h y hy'
      simp only [ha] at this ⊢
      rw [(namespaceProps.nsLookup_nsBind (α := mlstring) (β := mlstring) (γ := v) (δ := mlstring) (ε := mlstring) (ζ := v)).2
        _ _ _ _ (fun e => hn (by injection e))]
      exact this

/- HOL4: ∀se env envv var v.
    (∀x. var ≠ «var» ^ x) ⇒ (env_rel se (env with v := nsBind var v envv) ⇔ env_rel se (env with v := envv)) -/
theorem env_rel_non_var {α : Type} [Nonempty α] (se : fmap mlstring Nat) (env : sem_env α) (envv : «namespace».namespace mlstring mlstring v) (var : mlstring) (v : semanticPrimitives.v) :
    (∀ (x : mlstring), ¬var = strcat (implode (lit "var")) x) →
      env_rel se { env with v := «namespace».nsBind var v envv } = env_rel se { env with v := envv } := by
  intro h
  have hl : ∀ y : mlstring, «namespace».nsLookup («namespace».nsBind var v envv) («namespace».Short (strcat (implode (lit "var")) y))
      = «namespace».nsLookup envv («namespace».Short (strcat (implode (lit "var")) y)) := by
    intro y
    exact (namespaceProps.nsLookup_nsBind (α := mlstring) (β := mlstring) (γ := semanticPrimitives.v) (δ := mlstring) (ε := mlstring)
      (ζ := semanticPrimitives.v)).2 _ _ _ _ (fun e => h y (by injection e with e; exact e.symm))
  apply propext
  constructor <;> intro hr <;> cases hr with
  | rule1 hr =>
    constructor
    intro y hy
    have := hr y hy
    simpa only [hl] using this
attribute [hol_ss] env_rel_non_var

/- HOL4: ∀env envv var v.
    ¬MEM var scheme_runtime_funs ⇒ (scheme_env (env with v := nsBind var v envv) ⇔ scheme_env (env with v := envv)) -/
theorem scheme_env_sub {α : Type} [Nonempty α] (env : sem_env α) (envv : «namespace».namespace mlstring mlstring v) (var : mlstring) (v : semanticPrimitives.v) :
    ¬MEM var scheme_runtime_funs →
      scheme_env { env with v := «namespace».nsBind var v envv } = scheme_env { env with v := envv } := by
  intro h
  have hk : ∀ n, MEM n scheme_runtime_funs → «namespace».nsLookup («namespace».nsBind var v envv) («namespace».Short n)
      = «namespace».nsLookup envv («namespace».Short n) := by
    intro n hn
    exact (namespaceProps.nsLookup_nsBind (α := mlstring) (β := mlstring) (γ := semanticPrimitives.v) (δ := mlstring) (ε := mlstring)
      (ζ := semanticPrimitives.v)).2 _ _ _ _ (fun e => h (by injection e with e; exact e ▸ hn))
  simp only [scheme_env, scheme_env_app,
    hk (implode (lit "sadd")) (by simp [scheme_runtime_funs, MEM]), hk (implode (lit "smul")) (by simp [scheme_runtime_funs, MEM]),
    hk (implode (lit "sminus")) (by simp [scheme_runtime_funs, MEM]), hk (implode (lit "seqv")) (by simp [scheme_runtime_funs, MEM]),
    hk (implode (lit "cons")) (by simp [scheme_runtime_funs, MEM]), hk (implode (lit "car")) (by simp [scheme_runtime_funs, MEM]),
    hk (implode (lit "cdr")) (by simp [scheme_runtime_funs, MEM]), hk (implode (lit "isnull")) (by simp [scheme_runtime_funs, MEM]),
    hk (implode (lit "ispair")) (by simp [scheme_runtime_funs, MEM]), hk (implode (lit "throw")) (by simp [scheme_runtime_funs, MEM]),
    hk (implode (lit "allocate_list")) (by simp [scheme_runtime_funs, MEM]), hk (implode (lit "callcc")) (by simp [scheme_runtime_funs, MEM]),
    hk (implode (lit "app")) (by simp [scheme_runtime_funs, MEM])]

/- HOL4: ∀p st env.
    scheme_env env ⇒
    ∃st' env' var mle ks kv.
      cps_rel st (Exp FEMPTY p) var env' kv mle ∧ cont_rel ks kv ∧
      evaluate st env [compile_scheme_prog p] = evaluate st' env' [mle] -/
theorem compile_in_rel {α : Type} [Nonempty α] (p : scheme_ast.exp) (st : state α) (env : sem_env v) :
    scheme_env env →
      ∃ st' env' var mle ks kv,
        cps_rel st (e_or_v.Exp FEMPTY p) var env' kv mle ∧
          cont_rel ks kv ∧ evaluate st env [compile_scheme_prog p] = evaluate st' env' [mle] := by
  intro h
  have he : scheme_env { env with v := «namespace».nsBind (implode (lit "k")) (Closure env (implode (lit "t")) (Ident («namespace».Short (implode (lit "t"))))) (sem_env.v env) } := by
    rw [scheme_env_sub env (sem_env.v env) _ _ (by simp +decide [scheme_runtime_funs, MEM, mlstring.implode])]
    exact h
  refine ⟨st, { env with v := «namespace».nsBind (implode (lit "k")) (Closure env (implode (lit "t")) (Ident («namespace».Short (implode (lit "t"))))) (sem_env.v env) },
    implode (lit "k"), cps_transform p (implode (lit "k")), [], Closure env (implode (lit "t")) (Ident («namespace».Short (implode (lit "t")))), ?_, ?_, ?_⟩
  · refine cps_rel.rule2 st p _ _ FEMPTY _ ⟨?_, he, env_rel_FEMPTY _⟩
    exact (namespaceProps.nsLookup_nsBind (α := mlstring) (β := mlstring) (γ := v) (δ := mlstring) (ε := mlstring) (ζ := v)).1 _ _ _
  · exact cont_rel.rule9 env h
  · have hf : evaluate st env [Fun (implode (lit "t")) (Ident («namespace».Short (implode (lit "t"))))]
        = (st, Rval [Closure env (implode (lit "t")) (Ident («namespace».Short (implode (lit "t"))))]) := by simp [evaluate]
    simp [compile_scheme_prog, evaluate.evaluate_def, hf, «namespace».nsOptBind, HD]

/- HOL4: ∀t ts vs.
    (t,ts) = cps_app_ts vs ⇒
    t = «t» ^ toString (LENGTH ts) ∧ (∀n. n ≥ LENGTH ts ⇒ ¬MEM («t» ^ toString n) ts) ∧ LENGTH vs = LENGTH ts -/
theorem cps_app_ts_res {α : Type} [Nonempty α] (t : mlstring) (ts : List mlstring) (vs : List α) :
    (t, ts) = cps_app_ts vs →
      t = strcat (implode (lit "t")) (num_to_str (LENGTH ts)) ∧
        (∀ (n : Nat), n ≥ LENGTH ts → ¬MEM (strcat (implode (lit "t")) (num_to_str n)) ts) ∧
          LENGTH vs = LENGTH ts := by
  have inj : ∀ n m : Nat, strcat (implode (lit "t")) (num_to_str n) = strcat (implode (lit "t")) (num_to_str m) → n = m := by
    intro n m h
    have := congrArg mlstring.explode h
    rw [mlstring.explode_strcat, mlstring.explode_strcat] at this
    have := congrArg mlstring.implode (List.append_cancel_left this)
    rw [mlstring.implode_explode, mlstring.implode_explode] at this
    exact (mlint.num_to_str_11 _ _).1 this
  revert t ts
  induction vs with
  | nil =>
    intro t ts h
    simp only [cps_app_ts, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, fun n _ => by simp [MEM], rfl⟩
    have e : lit "t0" = lit "t" ++ num_to_dec_string 0 := by
      simp +decide [num_to_dec_string, n2s, n2l, HEX, lit]
    simp [LENGTH, mlint.num_to_str_thm, mlstring.strcat_thm, mlstring.explode_implode, e]
  | cons v vs ih =>
    intro t ts h
    rcases hc : (cps_app_ts vs : mlstring × List mlstring) with ⟨t', ts'⟩
    simp only [cps_app_ts, hc, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := ih t' ts' hc.symm
    refine ⟨by simp [LENGTH], fun n hn hm => ?_, by simpa [LENGTH] using h3⟩
    simp only [LENGTH, List.length_cons] at hn h2
    simp only [MEM, List.mem_cons] at hm
    rcases hm with hm | hm
    · rw [h1] at hm
      have := inj _ _ hm
      simp only [LENGTH] at this
      omega
    · exact h2 n (by omega) hm

/- HOL4: ∀n str. ¬EVERY isDigit str ⇒ toString n ≠ str -/
theorem str_not_num (n : Nat) (str : List char) : ¬EVERY isDigit str → ¬num_to_dec_string n = str := by
  intro h e
  apply h
  have : ∀ l : List char, (∀ c ∈ l, isDigit c) → EVERY isDigit l := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a l ih => intro h; exact ⟨h a (by simp), ih (fun c hc => h c (by simp [hc]))⟩
  exact e ▸ this _ (Aux.M3PartC.decimal_digits n)

/- HOL4: ∀t ts vs.
    (t,ts) = cps_app_ts vs ⇒
    ¬MEM t ts ∧ ALL_DISTINCT ts ∧ t ≠ «t» ∧ t ≠ «k» ∧ ¬MEM «t» ts ∧ ¬MEM «k» ts ∧ ¬MEM t scheme_runtime_funs ∧
    EVERY (λt. ¬MEM t scheme_runtime_funs) ts ∧ (∀x. t ≠ «var» ^ x) ∧ EVERY (λt. ∀x. t ≠ «var» ^ x) ts -/
theorem cps_app_ts_distinct {α : Type} [Nonempty α] (t : mlstring) (ts : List mlstring) (vs : List α) :
    (t, ts) = cps_app_ts vs →
      ¬MEM t ts ∧
        ALL_DISTINCT ts ∧
          ¬t = implode (lit "t") ∧
            ¬t = implode (lit "k") ∧
              ¬MEM (implode (lit "t")) ts ∧
                ¬MEM (implode (lit "k")) ts ∧
                  ¬MEM t scheme_runtime_funs ∧
                    EVERY (fun t => ¬MEM t scheme_runtime_funs) ts ∧
                      (∀ (x : mlstring), ¬t = strcat (implode (lit "var")) x) ∧
                        EVERY (fun t => ∀ (x : mlstring), ¬t = strcat (implode (lit "var")) x) ts := by
  intro h0
  have expl : ∀ n : Nat, mlstring.explode (strcat (implode (lit "t")) (num_to_str n)) = lit "t" ++ num_to_dec_string n := by
    intro n; simp [mlint.num_to_str_thm, mlstring.explode_strcat, mlstring.explode_implode]
  have ne : ∀ (n : Nat) (s : mlstring), (∀ d, mlstring.explode s = lit "t" ++ d → ¬EVERY isDigit d ∨ d = []) →
      (∀ d, mlstring.explode s ≠ lit "t" ++ d → True) → ¬strcat (implode (lit "t")) (num_to_str n) = s := by
    intro n s hs _ e
    rcases hs _ (e ▸ expl n) with h | h
    · exact str_not_num n _ h rfl
    · exact Aux.M3PartC.decimal_nonempty n h
  have shape : ∀ (vs : List α) (t : mlstring) (ts : List mlstring), (t, ts) = cps_app_ts vs →
      (∃ n, t = strcat (implode (lit "t")) (num_to_str n)) ∧ (∀ x ∈ ts, ∃ n, x = strcat (implode (lit "t")) (num_to_str n)) ∧
        ¬t ∈ ts ∧ ALL_DISTINCT ts := by
    intro vs t ts h
    obtain ⟨h1, h2, -⟩ := cps_app_ts_res t ts vs h
    have hn : ¬t ∈ ts := by rw [h1]; exact h2 _ (Nat.le_refl _)
    refine ⟨⟨_, h1⟩, ?_⟩
    clear h1 h2
    induction vs generalizing t ts with
    | nil =>
      simp only [cps_app_ts, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [ALL_DISTINCT]
    | cons v vs ih =>
      rcases hc : (cps_app_ts vs : mlstring × List mlstring) with ⟨t', ts'⟩
      simp only [cps_app_ts, hc, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨g1, g2, -⟩ := cps_app_ts_res t' ts' vs hc.symm
      have hn' : ¬t' ∈ ts' := by rw [g1]; exact g2 _ (Nat.le_refl _)
      obtain ⟨i1, _, i3⟩ := ih t' ts' hc.symm hn'
      refine ⟨?_, hn, hn', i3⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, g1⟩
      · exact i1 x hx
  obtain ⟨⟨n, ht⟩, hts, hn, hd⟩ := shape vs t ts h0
  have key : ∀ (x : mlstring), (∃ n, x = strcat (implode (lit "t")) (num_to_str n)) →
      ¬x = implode (lit "t") ∧ ¬x = implode (lit "k") ∧ ¬MEM x scheme_runtime_funs ∧
        (∀ (y : mlstring), ¬x = strcat (implode (lit "var")) y) := by
    rintro x ⟨n, rfl⟩
    have no : ∀ s : mlstring, (∀ d, mlstring.explode s = lit "t" ++ d → ¬EVERY isDigit d ∨ d = []) →
        ¬strcat (implode (lit "t")) (num_to_str n) = s := fun s hs => ne n s hs (fun _ _ => trivial)
    have head : ∀ (s : mlstring), (mlstring.explode s).head? ≠ some (HOL.chr 't') →
        ¬strcat (implode (lit "t")) (num_to_str n) = s := by
      intro s hs e
      apply hs
      rw [← e, expl]
      rfl
    have lits : ∀ (s : String) (r : String), s.toList = 't' :: r.toList → (¬EVERY isDigit (lit r) ∨ lit r = []) →
        ¬strcat (implode (lit "t")) (num_to_str n) = implode (lit s) := by
      intro s r hs hr
      apply no
      intro d hd
      have e : lit s = lit "t" ++ lit r := by unfold lit; rw [hs]; rfl
      rw [mlstring.explode_implode, e] at hd
      exact (List.append_cancel_left hd) ▸ hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact lits "t" "" (by decide) (Or.inr (by decide))
    · exact head _ (by rw [mlstring.explode_implode]; decide)
    · have thr : ¬strcat (implode (lit "t")) (num_to_str n) = implode (lit "throw") :=
        lits "throw" "hrow" (by decide) (Or.inl (by rw [show lit "hrow" = [CHR 104, CHR 114, CHR 111, CHR 119] from rfl]; simp +decide [EVERY, isDigit]))
      simp only [scheme_runtime_funs, MEM, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, thr, ?_, ?_, ?_⟩ <;>
        exact head _ (by rw [mlstring.explode_implode]; decide)
    · intro y
      apply head
      rw [mlstring.explode_strcat, mlstring.explode_implode]
      have : (lit "var" ++ mlstring.explode y).head? = some (HOL.chr 'v') := rfl
      rw [this]; decide
  have every : ∀ (P : mlstring → Prop) (l : List mlstring), (∀ x ∈ l, P x) → EVERY P l := by
    intro P l
    induction l with
    | nil => intro _; trivial
    | cons a l ih => intro h; exact ⟨h a (by simp), ih (fun c hc => h c (by simp [hc]))⟩
  have k := key t ⟨n, ht⟩
  refine ⟨hn, hd, k.1, k.2.1, fun h => (key _ (hts _ h)).1 rfl, fun h => (key _ (hts _ h)).2.1 rfl, k.2.2.1,
    every _ _ (fun x hx => (key x (hts x hx)).2.2.1), k.2.2.2, every _ _ (fun x hx => (key x (hts x hx)).2.2.2)⟩

/- HOL4: ∀st env ts vs.
    scheme_env env ∧ LIST_REL (λx v. nsLookup env.v (Short x) = SOME v) ts vs ⇒
    evaluate st env [cons_list (MAP (Var ∘ Short) ts)] = (st,Rval [vcons_list vs]) -/
theorem cons_list_val {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (ts : List mlstring) (vs : List v) :
    scheme_env env ∧ LIST_REL (fun x v => «namespace».nsLookup (sem_env.v env) («namespace».Short x) = some v) ts vs →
      evaluate st env [cons_list (MAP (Ident ∘ «namespace».Short) ts)] = (st, Rval [vcons_list vs]) := by
  intro ⟨h, hr⟩
  have hc : sem_env.c env = scheme_cons_env := h.1
  have key : ∀ (ts : List mlstring) (vs : List v),
      LIST_REL (fun x v => «namespace».nsLookup (sem_env.v env) («namespace».Short x) = some v) ts vs →
        ∀ (st : state ffi), evaluate st env [cons_list (MAP (Ident ∘ «namespace».Short) ts)] = (st, Rval [vcons_list vs]) := by
    intro ts
    induction ts with
    | nil =>
      intro vs hr st
      cases vs with
      | cons => simp [LIST_REL] at hr
      | nil =>
        refine scheme_con_eval env st _ [] [] 0 _ ?_ hc trivial rfl
        simp +decide [scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]
    | cons x ts ih =>
      intro vs hr st
      cases vs with
      | nil => simp [LIST_REL] at hr
      | cons w vs =>
        have hx : ∀ (st : state ffi), evaluate st env [Ident («namespace».Short x)] = (st, Rval [w]) :=
          fun st => var_trivial_eval_2 env st x w hr.1
        refine scheme_con_eval env st _ [_, _] [w, vcons_list vs] 2 _ ?_ hc ⟨hx, ih vs hr.2, trivial⟩ rfl
        simp +decide [scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]
  exact key ts vs hr st

/- HOL4: ∀st mlenv mle. eval_eq st mlenv mle st mlenv mle 0 -/
theorem eval_eq_trivial {α : Type} [Nonempty α] (st : state α) (mlenv : sem_env v) (mle : ast.exp) :
    eval_eq st mlenv mle st mlenv mle 0 := by
  hol4 ⟨st mlenv mle⟩ (simp_ [eval_eq_def])

/- HOL4: ∀st mlenv mle st' mlenv' mle' st'' mlenv'' mle'' ck ck'.
    eval_eq st mlenv mle st' mlenv' mle' ck ∧ eval_eq st' mlenv' mle' st'' mlenv'' mle'' ck' ⇒
    eval_eq st mlenv mle st'' mlenv'' mle'' (ck + ck') -/
theorem eval_eq_trans {α : Type} [Nonempty α] (st : state α) (mlenv : sem_env v) (mle : ast.exp) (st' : state α) (mlenv' : sem_env v) (mle' : ast.exp) (st'' : state α) (mlenv'' : sem_env v) (mle'' : ast.exp) (ck : Nat) (ck' : Nat) :
    eval_eq st mlenv mle st' mlenv' mle' ck ∧ eval_eq st' mlenv' mle' st'' mlenv'' mle'' ck' →
      eval_eq st mlenv mle st'' mlenv'' mle'' (ck + ck') := by
  hol4 ⟨st mlenv mle st' mlenv' mle' st'' mlenv'' mle'' ck ck'⟩ (simp_ [eval_eq_def])

/- HOL4: ∀st. st with ffi := st.ffi = st -/
theorem state_ffi_trivial {ffi : Type} [Nonempty ffi] (st : state ffi) :
    { st with ffi := state.ffi st } = st := by
  hol4 ⟨st⟩ (simp_ [state_component_equality])

/- HOL4: ∀st. st with refs := st.refs = st -/
theorem state_refs_trivial {ffi : Type} [Nonempty ffi] (st : state ffi) :
    { st with refs := state.refs st } = st := by
  hol4 ⟨st⟩ (simp_ [state_component_equality])

/- HOL4: ∀st. st with clock := st.clock = st -/
theorem state_clock_trivial {ffi : Type} [Nonempty ffi] (st : state ffi) :
    { st with clock := state.clock st } = st := by
  hol4 ⟨st⟩ (simp_ [state_component_equality])

/- HOL4: helper -/
theorem letpreinit_step {ffi : Type} (st : state ffi) (env : sem_env v) (x : mlstring) (body : ast.exp) (ts : stamp) :
    «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "None"))) = some (0, ts) →
      evaluate st env [Let (some x) (App ast.op.Opref [Con (some («namespace».Short (implode (lit "None")))) []]) body] =
        evaluate { st with refs := APPEND (state.refs st) [Refv (Conv (some ts) [])] }
          { env with v := «namespace».nsBind x (Loc True (LENGTH (state.refs st))) (sem_env.v env) } [body] := by
  intro h
  simp [evaluate.evaluate_def, semanticPrimitives.do_con_check, h, semanticPrimitives.build_conv,
    scheme_do_app, semanticPrimitives.store_alloc, evaluate.list_result, «namespace».nsOptBind]
  rfl

/- HOL4: helper -/
theorem letpreinit_mlenv_nil (mlenv : sem_env v) (l : Nat) : letpreinit_mlenv mlenv [] l = mlenv := by
  obtain ⟨⟨a, b⟩, c⟩ := mlenv
  simp [letpreinit_mlenv, ZIP, «namespace».nsAppend]

/- HOL4: helper -/
theorem letpreinit_mlenv_cons (mlenv : sem_env v) (h : mlstring) (xs : List mlstring) (l : Nat) :
    letpreinit_mlenv mlenv (h :: xs) l =
      letpreinit_mlenv { mlenv with v := «namespace».nsBind (strcat (implode (lit "var")) h) (Loc True l) (sem_env.v mlenv) } xs (l + 1) := by
  have hz : ∀ (a : List mlstring) (b : List Nat), ZIP (a, b.map (fun i => i + 1)) = (ZIP (a, b)).map (fun p => (p.1, p.2 + 1)) := by
    intro a
    induction a with
    | nil => intro b; simp [ZIP]
    | cons x a ih => intro b; cases b <;> simp [ZIP, ih]
  have hg : ∀ n : Nat, GENLIST (fun i => I (i + 1)) n = (GENLIST I n).map (fun i => i + 1) := by
    have hs : ∀ (x : Nat) (l : List Nat), SNOC x l = l ++ [x] := by
      intro x l; induction l <;> simp [SNOC, *]
    intro n
    induction n with
    | zero => simp [GENLIST]
    | succ n ih => simp [I] at ih; simp [GENLIST, hs, I, ih]
  obtain ⟨⟨a, b⟩, c⟩ := mlenv
  simp only [letpreinit_mlenv, LENGTH, List.length_cons, scheme_semanticsProps.GENLIST_CONS]
  rw [hg, ZIP, hz]
  simp [«namespace».nsAppend, «namespace».nsBind, I, Function.comp_def, Nat.add_comm, Nat.add_left_comm]

/- HOL4: helper -/
theorem letrec_preinit_env_cons (env : fmap mlstring Nat) (h : mlstring) (xs : List mlstring) (l : Nat) :
    letrec_preinit_env env (h :: xs) l = letrec_preinit_env (FUPDATE env (h, l)) xs (l + 1) := by
  have hz : ∀ (a : List mlstring) (b : List Nat), ZIP (a, b.map (fun i => i + 1)) = (ZIP (a, b)).map (fun p => (p.1, p.2 + 1)) := by
    intro a
    induction a with
    | nil => intro b; simp [ZIP]
    | cons x a ih => intro b; cases b <;> simp [ZIP, ih]
  have hg : ∀ n : Nat, GENLIST (fun i => I (i + 1)) n = (GENLIST I n).map (fun i => i + 1) := by
    have hs : ∀ (x : Nat) (l : List Nat), SNOC x l = l ++ [x] := by
      intro x l; induction l <;> simp [SNOC, *]
    intro n
    induction n with
    | zero => simp [GENLIST]
    | succ n ih => simp [I] at ih; simp [GENLIST, hs, I, ih]
  simp only [letrec_preinit_env, LENGTH, List.length_cons, scheme_semanticsProps.GENLIST_CONS]
  rw [hg, ZIP, hz]
  simp [FUPDATE_LIST, I, Function.comp_def, Nat.add_comm, Nat.add_left_comm]

/- HOL4: helper -/
theorem letrec_preinit_env_nil (env : fmap mlstring Nat) (l : Nat) : letrec_preinit_env env [] l = env := by
  simp [letrec_preinit_env, ZIP, FUPDATE_LIST]

/- HOL4: helper -/
theorem var_not_runtime (h : mlstring) : ¬MEM (strcat (implode (lit "var")) h) scheme_runtime_funs := by
  have key : ∀ x ∈ scheme_runtime_funs, (mlstring.explode x).head? ≠ some (chr 'v') := by
    rw [scheme_runtime_funs_def]; decide
  intro hm
  refine key _ hm ?_
  rw [mlstring.strcat_thm, mlstring.explode_implode, mlstring.explode_implode]
  rfl

/- HOL4: helper -/
theorem scheme_cons_None : «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "None"))) =
    some (0, scheme_typestamp (implode (lit "None"))) := by
  have h : ∃ ts, «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "None"))) = some (0, ts) := by
    simp +decide [scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]
  obtain ⟨ts, h⟩ := h
  simp [scheme_typestamp, h, THE]

/- HOL4: helper -/
theorem scheme_typestamp_None : scheme_typestamp (implode (lit "None")) = TypeStamp (implode (lit "None")) 2 0 := by
  simp +decide [scheme_typestamp, THE, scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]

/- HOL4: ∀xs st mlenv e.
    scheme_env mlenv ⇒
    evaluate st mlenv [letpreinit_ml xs e] =
    evaluate (st with refs := st.refs ++ GENLIST (K (Refv (Conv (SOME (scheme_typestamp «None»)) []))) (LENGTH xs)) (letpreinit_mlenv mlenv xs (LENGTH st.refs))
      [e] -/
theorem letpreinit_ml_eval {ffi : Type} [Nonempty ffi] (xs : List mlstring) (st : state ffi) (mlenv : sem_env v) (e : ast.exp) :
    scheme_env mlenv →
      evaluate st mlenv [letpreinit_ml xs e] =
        evaluate
          { st with
            refs :=
              APPEND (state.refs st)
                (GENLIST (K (Refv (Conv (some (scheme_typestamp (implode (lit "None")))) []))) (LENGTH xs)) }
          (letpreinit_mlenv mlenv xs (LENGTH (state.refs st))) [e] := by
  hol4 ⟨xs st mlenv e⟩ (Induct_on xs
  >- (rw_ [letpreinit_ml_def, letpreinit_mlenv_nil, GENLIST_def])
  \\ rpt strip_tac
  \\ hol_have («namespace».nsLookup (sem_env.c mlenv) («namespace».Short (implode (lit "None"))) = some (0, scheme_typestamp (implode (lit "None")))) by_ (fs [scheme_env_def, scheme_cons_None])
  \\ hol_have (∀ (a : store_v v) n, GENLIST (K a) n ++ [a] = a :: GENLIST (K a) n) by_
       (gen_tac
        \\ Induct
        \\ gvs [GENLIST_def])
  \\ hol_have (scheme_env { mlenv with v := «namespace».nsBind (strcat (implode (lit "var")) h) (Loc True (LENGTH (state.refs st))) (sem_env.v mlenv) }) by_ (simp_ [scheme_env_sub, var_not_runtime])
  \\ imp_res_tac letpreinit_step
  \\ simp_ [letpreinit_ml_def, letpreinit_mlenv_cons]
  \\ first_x_assum (qspecl_then [{ st with refs := APPEND (state.refs st) [Refv (Conv (some (scheme_typestamp (implode (lit "None")))) [])] }, { mlenv with v := «namespace».nsBind (strcat (implode (lit "var")) h) (Loc True (LENGTH (state.refs st))) (sem_env.v mlenv) }, e] mp_tac)
  \\ simp_ [])

/- HOL4: ∀xs st mlenv e.
    scheme_env mlenv ⇒
    evaluate st mlenv [letpreinit_ml xs e] =
    evaluate (st with refs := st.refs ++ GENLIST (K (Refv (Conv (SOME (TypeStamp «None» 2 0)) []))) (LENGTH xs))
      (letpreinit_mlenv mlenv xs (LENGTH st.refs)) [e] -/
theorem letpreinit_ml_eval_2 {ffi : Type} [Nonempty ffi] (xs : List mlstring) (st : state ffi) (mlenv : sem_env v) (e : ast.exp) :
    scheme_env mlenv →
      evaluate st mlenv [letpreinit_ml xs e] =
        evaluate
          { st with
            refs :=
              APPEND (state.refs st)
                (GENLIST (K (Refv (Conv (some (TypeStamp (implode (lit "None")) 2 0)) []))) (LENGTH xs)) }
          (letpreinit_mlenv mlenv xs (LENGTH (state.refs st))) [e] := by
  hol4 ⟨xs st mlenv e⟩ (rpt gen_tac
  \\ mp_tac_spec letpreinit_ml_eval [xs, st, mlenv, e] mp_tac
  \\ simp_ [scheme_typestamp_None])

/- HOL4: ∀mlenv xs env l. env_rel env mlenv ⇒ env_rel (letrec_preinit_env env xs l) (letpreinit_mlenv mlenv xs l) -/
theorem letpreinit_env_rel (mlenv : sem_env v) (xs : List mlstring) (env : fmap mlstring Nat) (l : Nat) :
    env_rel env mlenv → env_rel (letrec_preinit_env env xs l) (letpreinit_mlenv mlenv xs l) := by
  hol4 ⟨mlenv xs env l⟩ (Induct_on xs
  >- (simp_ [letrec_preinit_env_nil, letpreinit_mlenv_nil])
  \\ rpt strip_tac
  \\ simp_ [letrec_preinit_env_cons, letpreinit_mlenv_cons]
  \\ first_x_assum irule
  \\ irule env_rel_FUPDATE
  \\ Cases_on mlenv
  \\ fs [])

/- HOL4: helper -/
theorem alloc_nil {ffi : Type} (st : state ffi) (env env_list : sem_env v) (ts : mlstring) (n : Nat) :
    sem_env.c env_list = scheme_cons_env → closure_in_env env scheme_basis_list env_list →
      «namespace».nsLookup (sem_env.v env) («namespace».Short ts) = some (vcons_list []) →
        evaluate { st with clock := n + 1 } env
            [App Opapp [Ident («namespace».Short (implode (lit "allocate_list"))), Ident («namespace».Short ts)]] =
          ({ st with clock := n }, Rval [Conv (some (scheme_typestamp (implode (lit "Null")))) []]) := by
  intro hc hcl hts
  have hal := by
    have := hcl
    simp +decide [closure_in_env, scheme_basis_list, EVERY] at this
    exact this
  have hN : «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "Null"))) =
      some (0, scheme_typestamp (implode (lit "Null"))) := by
    simp +decide [scheme_typestamp, THE, scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]
  have hnil : «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "[]"))) =
      some (0, TypeStamp (implode (lit "[]")) 1 0) := by
    simp +decide [scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]
  have hcons : «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "::"))) =
      some (2, TypeStamp (implode (lit "::")) 1 1) := by
    simp +decide [scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]
  obtain ⟨⟨a, b⟩, c⟩ := env_list
  replace hc : c = scheme_cons_env := hc
  subst c
  simp +decide [evaluate.evaluate_def, hal, hts, semanticPrimitives.do_opapp, semanticPrimitives.find_recfun,
    semanticPrimitives.build_rec_env, FOLDR, ALL_DISTINCT, «namespace».nsBind, «namespace».nsLookup,
    ALOOKUP, vcons_list, semanticPrimitives.can_pmatch_all, semanticPrimitives.pmatch,
    semanticPrimitives.pmatch_list, ast.pat_bindings, ast.pats_bindings, semanticPrimitives.same_type,
    semanticPrimitives.same_ctor, semanticPrimitives.do_con_check, semanticPrimitives.build_conv,
    evaluate.dec_clock, HD, hN, hnil, hcons]

/- HOL4: helper -/
theorem alloc_cons (ffi : Type) (env env_list : sem_env v) (ts : mlstring) (mx : v) (mxs : List v) :
    sem_env.c env_list = scheme_cons_env → closure_in_env env scheme_basis_list env_list →
      «namespace».nsLookup (sem_env.v env) («namespace».Short ts) = some (vcons_list (mx :: mxs)) →
        ∃ env2 : sem_env v,
          sem_env.c env2 = scheme_cons_env ∧ closure_in_env env2 scheme_basis_list env_list ∧
            «namespace».nsLookup (sem_env.v env2) («namespace».Short (implode (lit "ts'"))) = some (vcons_list mxs) ∧
              ∀ (st : state ffi) (n : Nat) (s2 : state ffi) (r : v),
                evaluate { st with clock := n } env2
                    [App Opapp [Ident («namespace».Short (implode (lit "allocate_list"))), Ident («namespace».Short (implode (lit "ts'")))]] =
                  (s2, Rval [r]) →
                  evaluate { st with clock := n + 1 } env
                      [App Opapp [Ident («namespace».Short (implode (lit "allocate_list"))), Ident («namespace».Short ts)]] =
                    ({ s2 with refs := APPEND (state.refs s2) [semanticPrimitives.Varray [mx, r]] },
                      Rval [Conv (some (scheme_typestamp (implode (lit "PairP")))) [Loc True (LENGTH (state.refs s2))]]) := by
  intro hc hcl hts
  have hal := by
    have := hcl
    simp +decide [closure_in_env, scheme_basis_list, EVERY] at this
    exact this
  have hP : «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "PairP"))) =
      some (1, scheme_typestamp (implode (lit "PairP"))) := by
    simp +decide [scheme_typestamp, THE, scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]
  have hnil : «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "[]"))) =
      some (0, TypeStamp (implode (lit "[]")) 1 0) := by
    simp +decide [scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]
  have hcons : «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "::"))) =
      some (2, TypeStamp (implode (lit "::")) 1 1) := by
    simp +decide [scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]
  obtain ⟨⟨a, b⟩, c⟩ := env_list
  replace hc : c = scheme_cons_env := hc
  subst c
  refine ⟨{ v := «namespace».Bind ((implode (lit "ts'"), vcons_list mxs) :: (implode (lit "t"), mx) ::
      (implode (lit "ts"), vcons_list (mx :: mxs)) ::
      (implode (lit "allocate_list"), Recclosure { v := «namespace».Bind a b, c := scheme_cons_env }
        [(implode (lit "allocate_list"), implode (lit "ts"),
          Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Null")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                Con (some («namespace».Short (implode (lit "PairP"))))
                  [App AallocFixed
                      [ast.Ident («namespace».Short (implode (lit "t"))),
                        App Opapp
                          [ast.Ident («namespace».Short (implode (lit "allocate_list"))),
                            ast.Ident («namespace».Short (implode (lit "ts'")))]]])])]
        (implode (lit "allocate_list"))) :: a) b, c := scheme_cons_env }, rfl, ?_, ?_, ?_⟩
  · simp +decide [closure_in_env, scheme_basis_list, EVERY, «namespace».nsLookup, ALOOKUP]
  · simp +decide [«namespace».nsLookup, ALOOKUP]
  · intro st n s2 r h
    obtain ⟨e1, e2, _, _, _, e6, e7, _, eapp, _, _, e12, _, _, _, _, _, _, _, e20⟩ := @evaluate.evaluate_def ffi
    rw [show vcons_list (mx :: mxs) = Conv (some (TypeStamp (implode (lit "::")) 1 1)) [mx, vcons_list mxs] from rfl] at h
    have eA := fun (s : state ffi) es env => eapp s AallocFixed es env
    rw [eapp _ Opapp [Ident («namespace».Short (implode (lit "allocate_list"))), Ident («namespace».Short ts)] env]
    simp +decide [e1, e2, e6, e7, e12, e20, eA, h, hal, hts, semanticPrimitives.do_opapp,
      semanticPrimitives.find_recfun, semanticPrimitives.build_rec_env, FOLDR, ALL_DISTINCT,
      «namespace».nsBind, «namespace».nsLookup, ALOOKUP, vcons_list,
      semanticPrimitives.can_pmatch_all, semanticPrimitives.pmatch, semanticPrimitives.pmatch_list,
      ast.pat_bindings, ast.pats_bindings, semanticPrimitives.same_type, semanticPrimitives.same_ctor,
      semanticPrimitives.do_con_check, semanticPrimitives.build_conv, evaluate.dec_clock, HD, hP, hnil, hcons,
      scheme_do_app, semanticPrimitives.store_alloc, evaluate.list_result,
      «namespace».nsAppend, «namespace».nsOptBind, «namespace».alist_to_ns]

/- HOL4: helper -/
theorem ts'_not_runtime : ¬MEM (implode (lit "ts'")) scheme_runtime_funs := by
  simp +decide [MEM, scheme_runtime_funs_def]

/- HOL4: ∀store store' st env env_list vs mlvs tail ts ck.
    env.c = scheme_cons_env ∧ env_list.c = scheme_cons_env ∧ closure_in_env env scheme_basis_list env_list ∧
    nsLookup env.v (Short ts) = SOME (vcons_list mlvs) ∧ allocate_list store vs = (store',tail) ∧
    LIST_REL ml_v_vals vs mlvs ∧ LIST_REL store_entry_rel store st.refs ∧ ¬MEM ts scheme_runtime_funs ⇒
    ∃ck st' mltail.
      (∀start.
         evaluate (st with clock := ck + start) env [App Opapp [Var (Short «allocate_list»); Var (Short ts)]] =
         (st' with clock := start,Rval [mltail])) ∧ LIST_REL store_entry_rel store' st'.refs ∧ ml_v_vals tail mltail ∧
      st.ffi = st'.ffi -/
theorem allocate_list_ml {α ffi : Type} [Nonempty α] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (st : state ffi) (env : sem_env v) (env_list : sem_env v) (vs : List val) (mlvs : List v) (tail : val) (ts : mlstring) (ck : α) :
    sem_env.c env = scheme_cons_env ∧
        sem_env.c env_list = scheme_cons_env ∧
          closure_in_env env scheme_basis_list env_list ∧
            «namespace».nsLookup (sem_env.v env) («namespace».Short ts) = some (vcons_list mlvs) ∧
              allocate_list store vs = (store', tail) ∧
                LIST_REL ml_v_vals vs mlvs ∧
                  LIST_REL store_entry_rel store (state.refs st) ∧ ¬MEM ts scheme_runtime_funs →
      ∃ ck st' mltail,
        (∀ (start : Nat),
            evaluate { st with clock := ck + start } env
                [App Opapp [Ident («namespace».Short (implode (lit "allocate_list"))), Ident («namespace».Short ts)]] =
              ({ st' with clock := start }, Rval [mltail])) ∧
          LIST_REL store_entry_rel store' (state.refs st') ∧ ml_v_vals tail mltail ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨store store' st env env_list vs mlvs tail ts ck⟩ (Induct_on vs
  \\ rpt strip_tac
  >- (gvs [allocate_list_def]
      \\ qexists_tac (1)
      \\ qexists_tac (st)
      \\ qexists_tac (Conv (some (scheme_typestamp (implode (lit "Null")))) [])
      \\ conj_tac
      >- (gen_tac
          \\ simp_ [Nat.one_add]
          \\ mp_tac_spec alloc_nil [st, env, env_list, ts, start] mp_tac
          \\ fs [])
      \\ simp_ [ml_v_vals.rule8])
  \\ Cases_on mlvs
  \\ fs []
  \\ Cases_on (allocate_list store vs)
  \\ gvs [allocate_list_def, fresh_loc_def]
  \\ mp_tac_spec alloc_cons [ffi, env, env_list, ts, h', t] mp_tac
  \\ simp_ []
  \\ strip_tac
  \\ rename1 (closure_in_env env2 scheme_basis_list env_list)
  \\ pop_assum mp_tac
  \\ qpat_x_assum (∀ a, _) assume_tac
  \\ first_x_assum (qspecl_then [store, q] assume_tac)
  \\ first_x_assum (qspecl_then [st, env2, env_list] assume_tac)
  \\ first_x_assum (qspecl_then [t, r, (implode (lit "ts'"))] mp_tac)
  \\ hol_have (¬MEM (implode (lit "ts'")) scheme_runtime_funs) by_ (simp_ [ts'_not_runtime])
  \\ simp_ []
  \\ strip_tac
  \\ strip_tac
  \\ imp_res_tac LIST_REL_LENGTH
  \\ qexists_tac (ck' + 1)
  \\ qexists_tac ({ st' with refs := APPEND (state.refs st') [semanticPrimitives.Varray [h', mltail]] })
  \\ qexists_tac (Conv (some (scheme_typestamp (implode (lit "PairP")))) [Loc True (LENGTH (state.refs st'))])
  \\ rpt conj_tac
  >- (gen_tac
   \\ simp_ [Nat.add_right_comm]
   \\ first_x_assum (qspecl_then [st, (ck' + start), { st' with clock := start }, mltail] mp_tac)
   \\ simp_ [])
  >- (simp_ [LIST_REL_APPEND_EQ, store_entry_rel.rule3])
  >- (hol_have (LENGTH q = LENGTH (state.refs st')) by_ (imp_res_tac LIST_REL_LENGTH)
      \\ simp_ [ml_v_vals.rule7])
  \\ fs [])

/- HOL4: helper -/
theorem LIST_REL_LUPDATE_both {α β : Type} (R : α → β → Prop) (a : α) (b : β) (h : R a b) (l1 : List α) :
    ∀ (l2 : List β) (n : Nat), LIST_REL R l1 l2 → LIST_REL R (LUPDATE a n l1) (LUPDATE b n l2) := by
  induction l1 with
  | nil => intro l2 n; cases l2 <;> simp [LIST_REL, LUPDATE]
  | cons x l1 ih =>
    intro l2 n
    cases l2 with
    | nil => simp [LIST_REL]
    | cons y l2 =>
      cases n with
      | zero => simp [LIST_REL, LUPDATE]; intro _ h2; exact ⟨h, h2⟩
      | succ n => simp [LIST_REL, LUPDATE]; intro h1 h2; exact ⟨h1, ih l2 n h2⟩

/- HOL4: helper -/
theorem store_entry_rel_Mut (store : List store_entry) :
    ∀ (refs : List (store_v v)) (n : Nat) (o : Option val), LIST_REL store_entry_rel store refs → n < LENGTH store →
      EL n store = store_entry.Mut o → ∃ w, EL n refs = Refv w := by
  induction store with
  | nil => intro refs n o _ h; simp at h
  | cons x store ih =>
    intro refs n o hr hn he
    cases refs with
    | nil => simp [LIST_REL] at hr
    | cons y refs =>
      simp [LIST_REL] at hr
      cases n with
      | zero =>
        simp [EL, HD] at he ⊢
        subst he
        cases hr.1 <;> exact ⟨_, rfl⟩
      | succ n =>
        simp [EL, TL] at he ⊢
        exact ih refs n o hr.2 (by simpa using hn) he

/- HOL4: helper -/
theorem letinit_step {ffi : Type} (st : state ffi) (env : sem_env v) (x t : mlstring) (body : ast.exp) (n : Nat) (w mv : v) :
    sem_env.c env = scheme_cons_env → «namespace».nsLookup (sem_env.v env) («namespace».Short x) = some (Loc True n) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short t) = some mv → n < LENGTH (state.refs st) →
      EL n (state.refs st) = Refv w →
      evaluate st env [Let none (App ast.op.Opassign [ast.Ident («namespace».Short x),
          Con (some («namespace».Short (implode (lit "Some")))) [ast.Ident («namespace».Short t)]]) body] =
        evaluate { st with refs := LUPDATE (Refv (Conv (some (scheme_typestamp (implode (lit "Some")))) [mv])) n (state.refs st) }
          env [body] := by
  intro hc hx ht hn hw
  have hS : «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "Some"))) =
      some (1, scheme_typestamp (implode (lit "Some"))) := by
    simp +decide [scheme_typestamp, THE, scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]
  have hn' : n < st.refs.length := hn
  simp [evaluate.evaluate_def, hc, hx, ht, hS, semanticPrimitives.do_con_check, semanticPrimitives.build_conv,
    scheme_do_app, semanticPrimitives.store_assign, semanticPrimitives.store_v_same_type, hn', hw,
    evaluate.list_result, «namespace».nsOptBind, HD]
  rw [← hc]

/- HOL4: helper -/
theorem env_rel_lookup (env : fmap mlstring Nat) (mlenv : sem_env v) (x : mlstring) :
    env_rel env mlenv → FDOM env x →
      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short (strcat (implode (lit "var")) x)) = some (Loc True (FAPPLY env x)) := by
  intro h hx
  cases h with
  | rule1 h' => exact h' x hx

/- HOL4: helper -/
theorem can_lookup_lookup (env : fmap mlstring Nat) (store : List store_entry) (x : mlstring) :
    can_lookup env store → FDOM env x →
      FAPPLY env x < LENGTH store ∧ ∃ w, EL (FAPPLY env x) store = store_entry.Mut w := by
  intro h hx
  cases h with
  | rule1 h' =>
    obtain ⟨w, h1, h2⟩ := h' x hx
    exact ⟨h1, w, h2⟩

/- HOL4: ∀st mlenv mlvs store env e k kv xvs ts.
    EVERY (FDOM env) (MAP FST xvs) ∧ EVERY (valid_val store) (MAP SND xvs) ∧ LIST_REL ml_v_vals (MAP SND xvs) mlvs ∧
    LIST_REL (λx mlv. nsLookup mlenv.v (Short x) = SOME mlv) ts mlvs ∧ cont_rel k kv ∧
    nsLookup mlenv.v (Short «k») = SOME kv ∧ scheme_env mlenv ∧ env_rel env mlenv ∧ can_lookup env store ∧
    LIST_REL store_entry_rel store st.refs ⇒
    ∃ck st' mlenv' var' kv' mle'.
      (∀start.
         evaluate (st with clock := ck + start) mlenv
           [letinit_ml (ZIP (MAP FST xvs,MAP (Var ∘ Short) ts)) (cps_transform e «k»)] =
         evaluate (st' with clock := start) mlenv' [mle']) ∧ cont_rel k kv' ∧
      cps_rel st' (Exp env e) var' mlenv' kv' mle' ∧ LIST_REL store_entry_rel (letinit store env xvs) st'.refs ∧
      st.ffi = st'.ffi -/
theorem letinit_preservation {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv : sem_env v) (mlvs : List v) (store : List store_entry) (env : fmap mlstring Nat) (e : scheme_ast.exp) (k : List (fmap mlstring Nat × cont)) (kv : v) (xvs : List (mlstring × val)) (ts : List mlstring) :
    EVERY (FDOM env) (MAP Prod.fst xvs) ∧
        EVERY (valid_val store) (MAP Prod.snd xvs) ∧
          LIST_REL ml_v_vals (MAP Prod.snd xvs) mlvs ∧
            LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv) ts mlvs ∧
              cont_rel k kv ∧
                «namespace».nsLookup (sem_env.v mlenv) («namespace».Short (implode (lit "k"))) = some kv ∧
                  scheme_env mlenv ∧
                    env_rel env mlenv ∧ can_lookup env store ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' var' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := ck + start } mlenv
                [letinit_ml (ZIP (MAP Prod.fst xvs, MAP (Ident ∘ «namespace».Short) ts))
                    (cps_transform e (implode (lit "k")))] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel k kv' ∧
            cps_rel st' (e_or_v.Exp env e) var' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel (letinit store env xvs) (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨st mlenv mlvs store env e k kv xvs ts⟩ (Induct_on xvs
  \\ rpt strip_tac
  >- (gvs [letinit_ml_def, letinit_def, ZIP]
      \\ qexists_tac (0)
      \\ qexists_tac (st)
      \\ qexists_tac (mlenv)
      \\ qexists_tac (implode (lit "k"))
      \\ qexists_tac (kv)
      \\ qexists_tac (cps_transform e (implode (lit "k")))
      \\ simp_ []
      \\ irule cps_rel.rule2
      \\ fs [scheme_env_def]
      \\ metis_tac [])
  \\ rename1 (h :: xvs)
  \\ PairCases_on h
  \\ Cases_on mlvs
  \\ Cases_on ts
  \\ gvs []
  \\ rename1 (ml_v_vals h1 h)
  \\ mp_tac_spec env_rel_lookup [env, mlenv, h0] mp_tac
  \\ simp_ []
  \\ strip_tac
  \\ mp_tac_spec can_lookup_lookup [env, store, h0] mp_tac
  \\ simp_ []
  \\ strip_tac
  \\ gvs []
  \\ imp_res_tac LIST_REL_LENGTH
  \\ mp_tac_spec store_entry_rel_Mut [store, (state.refs st), (FAPPLY env h0), w] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (fs [scheme_env_def])
  \\ hol_have (EVERY (valid_val (LUPDATE (store_entry.Mut (some h1)) (FAPPLY env h0) store)) (MAP Prod.snd xvs)) by_
       (irule EVERY_MONOTONIC
        \\ qexists_tac (valid_val store)
        \\ conj_tac
        >- (rpt strip_tac
            \\ irule valid_val_LUPDATE_same
            \\ simp_ []
            \\ metis_tac [])
        \\ fs [])
  \\ hol_have (can_lookup env (LUPDATE (store_entry.Mut (some h1)) (FAPPLY env h0) store)) by_
       (irule can_lookup_LUPDATE_same
        \\ metis_tac [])
  \\ hol_have (LIST_REL store_entry_rel (LUPDATE (store_entry.Mut (some h1)) (FAPPLY env h0) store) (LUPDATE (Refv (Conv (some (scheme_typestamp (implode (lit "Some")))) [h])) (FAPPLY env h0) (state.refs st))) by_
       (irule LIST_REL_LUPDATE_both
        \\ simp_ []
        \\ irule store_entry_rel.rule2
        \\ simp_ [])
  \\ first_x_assum (qspecl_then [{ st with refs := LUPDATE (Refv (Conv (some (scheme_typestamp (implode (lit "Some")))) [h])) (FAPPLY env h0) (state.refs st) }, mlenv, t] assume_tac)
  \\ first_x_assum (qspecl_then [(LUPDATE (store_entry.Mut (some h1)) (FAPPLY env h0) store), env, e, k, kv, t'] mp_tac)
  \\ simp_ []
  \\ strip_tac
  \\ qexists_tac (ck)
  \\ qexists_tac (st')
  \\ qexists_tac (mlenv')
  \\ qexists_tac (var')
  \\ qexists_tac (kv')
  \\ qexists_tac (mle')
  \\ simp_ [letinit_def, letinit_ml_def]
  \\ gen_tac
  \\ mp_tac_spec letinit_step [{ st with clock := ck + start }, mlenv, (strcat (implode (lit "var")) h0), h', (letinit_ml (ZIP (MAP Prod.fst xvs, MAP (Ident ∘ «namespace».Short) t')) (cps_transform e (implode (lit "k")))), (FAPPLY env h0), w', h] mp_tac
  \\ simp_ [])

/- HOL4: helper -/
def application_preservation_body : ast.exp :=
  (Mat (Ident («namespace».Short (implode (lit "fn"))))
                              [(Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "SAdd")))) []],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "sadd"))),
                                          Ident («namespace».Short (implode (lit "k")))],
                                      Lit (IntLit (int_of_num 0))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "SMul")))) []],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "smul"))),
                                          Ident («namespace».Short (implode (lit "k")))],
                                      Lit (IntLit (int_of_num 1))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "SMinus")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "sminus"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "SEqv")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "seqv"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "Cons")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "cons"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "Car")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "car"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "Cdr")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "cdr"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "IsNull")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "isnull"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "IsPair")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "ispair"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                    [Pcon (some («namespace».Short (implode (lit "CallCC")))) []],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "callcc"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Proc")))) [Pvar (implode (lit "e"))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "e"))),
                                      Ident («namespace».Short (implode (lit "k")))]),
                                (Pcon (some («namespace».Short (implode (lit "Throw")))) [Pvar (implode (lit "k'"))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "throw"))),
                                      Ident («namespace».Short (implode (lit "k'")))]),
                                (Pany,
                                  Fun (implode (lit "_"))
                                    (Con (some («namespace».Short (implode (lit "Ex"))))
                                      [Lit (StrLit (implode (lit "Not a procedure")))]))])

def application_preservation_funs : List (mlstring × mlstring × ast.exp) :=
  [(implode (lit "callcc"), implode (lit "k"),
                          Fun (implode (lit "ts"))
                            (Mat (Ident («namespace».Short (implode (lit "ts"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                    [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))],
                                  Mat (Ident («namespace».Short (implode (lit "ts"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "k'")))
                                          (Fun (implode (lit "t0"))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "app"))),
                                                        Ident («namespace».Short (implode (lit "k")))],
                                                    Ident («namespace».Short (implode (lit "t")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "t0"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]))
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "k'"))),
                                              Con (some («namespace».Short (implode (lit "Throw"))))
                                                [Ident («namespace».Short (implode (lit "k")))]])),
                                      (Pany,
                                        Con (some («namespace».Short (implode (lit "Ex"))))
                                          [Lit (StrLit (implode (lit "Arity mismatch")))])])])),
                        (implode (lit "app"), implode (lit "k"),
                          Fun (implode (lit "fn"))
                            application_preservation_body)]

theorem application_preservation_opapp {ffi : Type} [Nonempty ffi] (s s1 st : state ffi) (env env' : sem_env v) (e1 e2 e : ast.exp) (a f : v) (d : Nat) :
    evaluate s env [e2] = (s1, Rval [a]) →
      evaluate s1 env [e1] = ({ st with clock := d + 1 }, Rval [f]) →
        semanticPrimitives.do_opapp [f, a] = some (env', e) →
          evaluate s env [App Opapp [e1, e2]] = evaluate { st with clock := d } env' [e] := by
  hol4 ⟨⟩ ((rpt strip_tac
            \\ simp_ [evaluate_def, dec_clock_def]))

/- HOL4: helper -/
theorem application_preservation_app {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv : sem_env v) (t k : mlstring) (ts : List mlstring) (mlvs : List v) (mlfn kv : v) :
    scheme_env mlenv ∧
        «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
          «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
            LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv) ts mlvs →
      ∃ env_app, env_app.c = scheme_cons_env ∧ (∀ e0 : sem_env v, e0 = env_app → scheme_env_app e0) ∧
        ∀ (cenv : sem_env v) (x : mlstring) (body : ast.exp) (n : Nat),
          (∀ (s : Nat),
              evaluate { st with clock := s + n }
                  { env_app with v := «namespace».nsBind (implode (lit "fn")) mlfn («namespace».nsBind (implode (lit "k")) kv
                        (semanticPrimitives.build_rec_env application_preservation_funs env_app (sem_env.v env_app))) }
                  [application_preservation_body] =
                ({ st with clock := s }, Rval [Closure cenv x body])) →
            ∀ (start : Nat),
              evaluate { st with clock := start + (n + 3) } mlenv
                  [App Opapp
                      [App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                            Ident («namespace».Short t)],
                        cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
                evaluate { st with clock := start } { cenv with v := «namespace».nsBind x (vcons_list mlvs) (sem_env.v cenv) } [body] := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ hol_have (∀ s : state ffi, evaluate s mlenv [cons_list (MAP (Ident ∘ «namespace».Short) ts)] = (s,Rval [vcons_list mlvs])) by_ (gen_tac \\ match_mp_tac cons_list_val \\ simp_ [])
 \\ fs [scheme_env_def]
 \\ rename1 (scheme_env_app env_app)
 \\ qexists_tac (env_app)
 \\ conj_tac >- (fs [scheme_env_app_def])
 \\ conj_tac >- (rpt strip_tac \\ subst_vars \\ simp_ [])
 \\ rpt strip_tac
 \\ hol_have («namespace».nsLookup (sem_env.v mlenv) («namespace».Short (implode (lit "app"))) = some (Recclosure env_app application_preservation_funs (implode (lit "app")))) by_ (simp_ [application_preservation_funs, application_preservation_body])
 \\ hol_have (start + (n + 3) = start + 1 + n + 1 + 1) by_ decide_tac
 \\ hol_have (evaluate { st with clock := start + (n + 3) } mlenv [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)]] = evaluate { st with clock := start + 1 + n + 1 } { env_app with v := «namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v) } [Fun (implode (lit "fn")) application_preservation_body])
     by_ (irule application_preservation_opapp
          \\ qexists_tac ({ st with clock := start + (n + 3) })
          \\ qexists_tac (kv)
          \\ conj_tac >- (simp_ [evaluate_def, application_preservation_lookup_k])
          \\ qexists_tac (Recclosure env_app application_preservation_funs (implode (lit "app")))
          \\ simp_ [evaluate_def, do_opapp_def, find_recfun_def]
          \\ hol_have (¬ lit "callcc" = lit "app") by_ decide \\ simp_ [application_preservation_funs, semanticPrimitives.find_recfun])
 \\ hol_have (evaluate { st with clock := start + (n + 3) } mlenv [App Opapp [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)], Ident («namespace».Short t)]] = evaluate { st with clock := start + 1 + n } { env_app with v := «namespace».nsBind (implode (lit "fn")) mlfn («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v)) } [application_preservation_body])
     by_ (irule application_preservation_opapp
          \\ qexists_tac ({ st with clock := start + (n + 3) })
          \\ qexists_tac (mlfn)
          \\ conj_tac >- (simp_ [evaluate_def, application_preservation_lookup_k])
          \\ qexists_tac (Closure { env_app with v := «namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v) } (implode (lit "fn")) application_preservation_body)
          \\ simp_ [evaluate_def, do_opapp_def])
 \\ irule application_preservation_opapp
 \\ qexists_tac ({ st with clock := start + (n + 3) })
 \\ qexists_tac (vcons_list mlvs)
          \\ conj_tac >- (simp_ [evaluate_def, application_preservation_lookup_k])
 \\ qexists_tac (Closure cenv x body)
 \\ simp_ [do_opapp_def]
 \\ simp_ [evaluate_def, do_opapp_def]))

/- HOL4: helper -/
theorem application_preservation_lookup (env_app : sem_env v) (mlfn kv : v) (name : HOL.string) :
    name ≠ lit "fn" → name ≠ lit "k" → name ≠ lit "callcc" → name ≠ lit "app" →
      «namespace».nsLookup («namespace».nsBind (implode (lit "fn")) mlfn («namespace».nsBind (implode (lit "k")) kv
            (semanticPrimitives.build_rec_env application_preservation_funs env_app (sem_env.v env_app))))
          («namespace».Short (implode name)) =
        «namespace».nsLookup (sem_env.v env_app) («namespace».Short (implode name)) := by
  intro h1 h2 h3 h4
  have hi : ∀ a b : HOL.string, a ≠ b → implode a ≠ implode b := fun a b h e => h (mlstring.mlstring.implode.inj e)
  simp [namespaceProps.Aux.nsLookup_nsBind_eq, semanticPrimitives.build_rec_env, application_preservation_funs,
    hi _ _ h1, hi _ _ h2, hi _ _ h3, hi _ _ h4]

/- HOL4: helper -/
theorem application_preservation_lookup_k (env_app : sem_env v) (mlfn kv : v) :
      «namespace».nsLookup («namespace».nsBind (implode (lit "fn")) mlfn («namespace».nsBind (implode (lit "k")) kv
            (semanticPrimitives.build_rec_env application_preservation_funs env_app (sem_env.v env_app))))
          («namespace».Short (implode (lit "k"))) = some kv ∧
      «namespace».nsLookup («namespace».nsBind (implode (lit "fn")) mlfn («namespace».nsBind (implode (lit "k")) kv
            (semanticPrimitives.build_rec_env application_preservation_funs env_app (sem_env.v env_app))))
          («namespace».Short (implode (lit "fn"))) = some mlfn := by
  have hkf : implode (lit "k") ≠ implode (lit "fn") := fun h => (by decide : lit "k" ≠ lit "fn") (mlstring.mlstring.implode.inj h)
  simp [namespaceProps.Aux.nsLookup_nsBind_eq, hkf]

/- HOL4: helper -/
theorem application_preservation_prim {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv : sem_env v) (t k : mlstring) (ts : List mlstring) (mlvs : List v) (mlfn kv : v) :
    scheme_env mlenv ∧
        «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
          «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
            LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv) ts mlvs →
      ∃ env_app, scheme_env_app env_app ∧
        ∀ (name : HOL.string) (envp : sem_env v) (body : ast.exp),
          «namespace».nsLookup (sem_env.v env_app) («namespace».Short (implode name)) = some (Closure envp (implode (lit "k")) (Fun (implode (lit "ts")) body)) →
            name ≠ lit "fn" ∧ name ≠ lit "k" ∧ name ≠ lit "callcc" ∧ name ≠ lit "app" →
            (∀ (s : state ffi),
                evaluate s { env_app with v := «namespace».nsBind (implode (lit "fn")) mlfn («namespace».nsBind (implode (lit "k")) kv
                      (semanticPrimitives.build_rec_env application_preservation_funs env_app (sem_env.v env_app))) }
                    [application_preservation_body] =
                  evaluate s { env_app with v := «namespace».nsBind (implode (lit "fn")) mlfn («namespace».nsBind (implode (lit "k")) kv
                      (semanticPrimitives.build_rec_env application_preservation_funs env_app (sem_env.v env_app))) }
                    [App Opapp [Ident («namespace».Short (implode name)), Ident («namespace».Short (implode (lit "k")))]]) →
              ∀ (start : Nat),
                evaluate { st with clock := start + 4 } mlenv
                    [App Opapp
                        [App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                              Ident («namespace».Short t)],
                          cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
                  evaluate { st with clock := start }
                    { envp with v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv (sem_env.v envp)) }
                    [body] := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ mp_tac_spec application_preservation_app [st, mlenv, t, k, ts, mlvs, mlfn, kv] mp_tac
 \\ impl_tac >- (simp_ [])
 \\ strip_tac
 \\ qexists_tac (env_app)
 \\ simp_ []
 \\ rpt strip_tac
 \\ hol_have («namespace».nsLookup («namespace».nsBind (implode (lit "fn")) mlfn («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app (sem_env.v env_app)))) («namespace».Short (implode name)) = some (Closure envp (implode (lit "k")) (Fun (implode (lit "ts")) body))) by_ (mp_tac_spec application_preservation_lookup [env_app, mlfn, kv, name] mp_tac \\ gvs [])
 \\ first_x_assum (qspecl_then [{ envp with v := «namespace».nsBind (implode (lit "k")) kv (sem_env.v envp) }, implode (lit "ts"), body, 1] mp_tac)
 \\ impl_tac >- (gen_tac
   \\ hol_have (evaluate { st with clock := s + 1 } { env_app with v := «namespace».nsBind (implode (lit "fn")) mlfn («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app (sem_env.v env_app))) } [App Opapp [Ident («namespace».Short (implode name)), Ident («namespace».Short (implode (lit "k")))]] = evaluate { st with clock := s } { envp with v := «namespace».nsBind (implode (lit "k")) kv (sem_env.v envp) } [Fun (implode (lit "ts")) body])
       by_ (irule application_preservation_opapp
            \\ qexists_tac ({ st with clock := s + 1 })
            \\ qexists_tac (kv)
            \\ conj_tac >- (simp_ [evaluate_def, application_preservation_lookup_k])
            \\ qexists_tac (Closure envp (implode (lit "k")) (Fun (implode (lit "ts")) body))
            \\ simp_ [evaluate_def, do_opapp_def])
   \\ simp_ [evaluate_def])
 \\ simp_ []))

/- HOL4: helper -/
theorem application_preservation_val {ffi : Type} [Nonempty ffi] (st st' : state ffi) (mlenv envb env2 : sem_env v) (k2 : mlstring) (kv mlv : v) (w : val) (ve X body : ast.exp) (ks : List (fmap mlstring Nat × cont)) (store : List store_entry) (ck : Nat) :
    (∀ (start : Nat), evaluate { st with clock := start + ck } mlenv [X] =
        evaluate { st' with clock := start } envb [body]) →
    cont_rel ks kv →
    LIST_REL store_entry_rel store (state.refs st') →
    state.ffi st = state.ffi st' →
    «namespace».nsLookup (sem_env.v env2) («namespace».Short k2) = some kv →
    ml_v_vals w mlv →
    (∀ s : state ffi, evaluate s env2 [ve] = (s, Rval [mlv])) →
    (∀ s : state ffi, evaluate s envb [body] = evaluate s env2 [App Opapp [Ident («namespace».Short k2), ve]]) →
    ∃ ck st' mlenv' k' kv' mle',
      (∀ (start : Nat), evaluate { st with clock := start + ck } mlenv [X] = evaluate { st' with clock := start } mlenv' [mle']) ∧
        cont_rel ks kv' ∧ cps_rel st' (e_or_v.Val w) k' mlenv' kv' mle' ∧
          LIST_REL store_entry_rel store (state.refs st') ∧ state.ffi st = state.ffi st' := by
  intro h9 h1 h2 h3 h5 h6 h8 h10
  refine ⟨ck, st', env2, k2, kv, App Opapp [Ident («namespace».Short k2), ve], ?_, h1,
    cps_rel.rule1 _ _ _ _ _ _ _ ⟨h6, fun s => h8 s, h5⟩, h2, h3⟩
  intro start
  rw [h9 start, h10]

/- HOL4: helper -/
theorem application_preservation_ex {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv env2 envb : sem_env v) (msg : mlstring) (kv : v) (X body : ast.exp) (ks : List (fmap mlstring Nat × cont)) (store : List store_entry) (ck : Nat) :
    (∀ (start : Nat), evaluate { st with clock := start + ck } mlenv [X] =
        evaluate { st with clock := start } envb [body]) →
    cont_rel ks kv →
    LIST_REL store_entry_rel store (state.refs st) →
    sem_env.c mlenv = scheme_cons_env →
    sem_env.c env2 = scheme_cons_env →
    (∀ s : state ffi, evaluate s envb [body] = evaluate s env2 [Con (some («namespace».Short (implode (lit "Ex")))) [ast.Lit (StrLit msg)]]) →
    ∃ ck st' mlenv' k' kv' mle',
      (∀ (start : Nat), evaluate { st with clock := start + ck } mlenv [X] = evaluate { st' with clock := start } mlenv' [mle']) ∧
        cont_rel ks kv' ∧ cps_rel st' (e_or_v.Exception msg) k' mlenv' kv' mle' ∧
          LIST_REL store_entry_rel store (state.refs st') ∧ state.ffi st = state.ffi st' := by
  intro h5 h1 h2 h3 h4 h6
  refine ⟨ck, st, mlenv, implode (lit "k"), kv, _, ?_, h1, cps_rel.rule3 _ _ _ _ _ h3, h2, rfl⟩
  intro start
  rw [h5 start, h6]
  simp [_root_.evaluate.evaluate_def, h3, h4]

/- HOL4: helper -/
theorem application_preservation_stamps :
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "Throw"))) = some (1, TypeStamp (implode (lit "Throw")) 4 8) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "Proc"))) = some (1, TypeStamp (implode (lit "Proc")) 4 7) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "Ex"))) = some (1, TypeStamp (implode (lit "Ex")) 4 6) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "Wrong"))) = some (1, TypeStamp (implode (lit "Wrong")) 4 5) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "PairP"))) = some (1, TypeStamp (implode (lit "PairP")) 4 4) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "Null"))) = some (0, TypeStamp (implode (lit "Null")) 4 3) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "Prim"))) = some (1, TypeStamp (implode (lit "Prim")) 4 2) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "SBool"))) = some (1, TypeStamp (implode (lit "SBool")) 4 1) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "SNum"))) = some (1, TypeStamp (implode (lit "SNum")) 4 0) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "IsPair"))) = some (0, TypeStamp (implode (lit "IsPair")) 3 9) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "IsNull"))) = some (0, TypeStamp (implode (lit "IsNull")) 3 8) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "Cdr"))) = some (0, TypeStamp (implode (lit "Cdr")) 3 7) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "Car"))) = some (0, TypeStamp (implode (lit "Car")) 3 6) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "Cons"))) = some (0, TypeStamp (implode (lit "Cons")) 3 5) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "CallCC"))) = some (0, TypeStamp (implode (lit "CallCC")) 3 4) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "SEqv"))) = some (0, TypeStamp (implode (lit "SEqv")) 3 3) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "SMinus"))) = some (0, TypeStamp (implode (lit "SMinus")) 3 2) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "SMul"))) = some (0, TypeStamp (implode (lit "SMul")) 3 1) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "SAdd"))) = some (0, TypeStamp (implode (lit "SAdd")) 3 0) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "Some"))) = some (1, TypeStamp (implode (lit "Some")) 2 1) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "None"))) = some (0, TypeStamp (implode (lit "None")) 2 0) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "::"))) = some (2, TypeStamp (implode (lit "::")) 1 1) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "[]"))) = some (0, TypeStamp (implode (lit "[]")) 1 0) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "True"))) = some (0, TypeStamp (implode (lit "True")) 0 1) ∧
      «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "False"))) = some (0, TypeStamp (implode (lit "False")) 0 0) := by
  rw [scheme_cons_env_simp]
  simp (config := { decide := true }) [namespaceProps.Aux.nsLookup_Short, ALOOKUP, mlstring.mlstring.implode.injEq]

/- HOL4: helper -/
theorem application_preservation_step {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv envb env2 : sem_env v) (X body body2 : ast.exp) (ck : Nat) :
    (∀ (start : Nat), evaluate { st with clock := start + ck } mlenv [X] =
        evaluate { st with clock := start } envb [body]) →
    (∀ (start : Nat), evaluate { st with clock := start } envb [body] =
        evaluate { st with clock := start } env2 [body2]) →
    ∀ (start : Nat), evaluate { st with clock := start + ck } mlenv [X] =
        evaluate { st with clock := start } env2 [body2] := by
  intro h1 h2 start
  rw [h1 start, h2 start]

/- HOL4: helper -/
theorem application_preservation_pair (store : List store_entry) (refs : List (semanticPrimitives.store_v v)) (l : Nat) :
    valid_val store (val.PairP l) → LIST_REL store_entry_rel store refs →
    ∃ v1 v2 mlv1 mlv2, scheme_semantics.pair_entry (EL l store) = (v1, v2) ∧
      semanticPrimitives.store_lookup l refs = some (semanticPrimitives.Varray [mlv1, mlv2]) ∧ ml_v_vals v1 mlv1 ∧ ml_v_vals v2 mlv2 := by
  intro hv hr
  rw [scheme_semanticsProps.valid_val_cases] at hv
  have h : ∃ v1 v2, l < LENGTH store ∧ EL l store = store_entry.Pair (v1, v2) := by
    simpa using hv
  obtain ⟨v1, v2, hl, he⟩ := h
  rw [Hol4Facts.LIST_REL_EL_EQN] at hr
  have h2 := hr.2 l hl
  rw [he] at h2
  have hl2 : l < LENGTH refs := by rw [show LENGTH refs = refs.length from rfl, ← hr.1]; exact hl
  generalize hx : EL l refs = x at h2
  cases h2 with
  | rule3 m1 m2 _ _ hm =>
    refine ⟨v1, v2, m1, m2, by rw [he]; rfl, ?_, hm.1, hm.2⟩
    unfold semanticPrimitives.store_lookup
    rw [if_pos hl2, hx]

/- HOL4: helper -/
theorem application_preservation_num : Num (ABS (0 : Int)) = 0 ∧ Num (ABS (1 : Int)) = 1 := by
  have h : ∀ k : Nat, Num (ABS (int_of_num k)) = k := by
    intro k
    have e : ABS (int_of_num k) = (k : Int) := by
      unfold ABS int_of_num
      rw [if_neg (by omega)]
    rw [e]
    unfold Num
    have hx : ∃ n : Nat, (if (0 : Int) ≤ k then (k : Int) = n else (k : Int) = -(n : Int)) :=
      ⟨k, by rw [if_pos (by omega)]⟩
    have hs := Classical.epsilon_spec hx
    rw [if_pos (by omega)] at hs
    omega
  exact ⟨by simpa [int_of_num] using h 0, by simpa [int_of_num] using h 1⟩

/- HOL4: helper -/
theorem application_preservation_snoc (store : List store_entry) (refs : List (semanticPrimitives.store_v v)) (v1 v2 : val) (m1 m2 : v) :
    LIST_REL store_entry_rel store refs → ml_v_vals v1 m1 → ml_v_vals v2 m2 →
    LIST_REL store_entry_rel (store ++ [store_entry.Pair (v1, v2)]) (refs ++ [semanticPrimitives.Varray [m1, m2]]) ∧
      LENGTH store = refs.length := by
  intro h h1 h2
  have hl := Hol4Facts.LIST_REL_LENGTH _ _ _ h
  refine ⟨?_, hl⟩
  rw [Hol4Facts.LIST_REL_APPEND_EQ _ _ _ _ _ hl]
  exact ⟨h, store_entry_rel.rule3 _ _ _ _ ⟨h1, h2⟩, trivial⟩

/- HOL4: helper -/
theorem application_preservation_step2 {ffi : Type} [Nonempty ffi] (st st' : state ffi) (mlenv envb env2 : sem_env v) (X body body2 : ast.exp) (ck : Nat) :
    (∀ (start : Nat), evaluate { st with clock := start + ck } mlenv [X] =
        evaluate { st with clock := start } envb [body]) →
    (∀ (start : Nat), evaluate { st with clock := start } envb [body] =
        evaluate { st' with clock := start } env2 [body2]) →
    ∀ (start : Nat), evaluate { st with clock := start + ck } mlenv [X] =
        evaluate { st' with clock := start } env2 [body2] := by
  intro h1 h2 start
  rw [h1 start, h2 start]

/- HOL4: helper -/
theorem application_preservation_snum_val (x : Int) (m : v) :
    ml_v_vals (val.SNum x) m → m = Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)] := by
  intro h
  cases h
  rfl

/- HOL4: helper -/
theorem application_preservation_sbool_val (b : Prop) (m : v) :
    ml_v_vals (val.SBool b) m →
      (b = True ∧ m = Conv (some (scheme_typestamp (implode (lit "SBool")))) [Conv (some (scheme_typestamp (implode (lit "True")))) []]) ∨
      (b = False ∧ m = Conv (some (scheme_typestamp (implode (lit "SBool")))) [Conv (some (scheme_typestamp (implode (lit "False")))) []]) := by
  intro h
  cases h with
  | rule1 _ mlb hb =>
    cases hb with
    | rule1 => exact Or.inl ⟨rfl, rfl⟩
    | rule2 => exact Or.inr ⟨rfl, rfl⟩

/- HOL4: helper -/
theorem application_preservation_chain {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv envb env2 : sem_env v) (X body body2 : ast.exp) (a b : Nat) :
    (∀ (start : Nat), evaluate { st with clock := start + a } mlenv [X] =
        evaluate { st with clock := start } envb [body]) →
    (∀ (start : Nat), evaluate { st with clock := start + b } envb [body] =
        evaluate { st with clock := start } env2 [body2]) →
    ∀ (start : Nat), evaluate { st with clock := start + (b + a) } mlenv [X] =
        evaluate { st with clock := start } env2 [body2] := by
  intro h1 h2 start
  rw [← Nat.add_assoc, h1 (start + b), h2 start]

/- HOL4: helper -/
theorem application_preservation_rec_lookup (env_app : sem_env v) (name : HOL.string) :
    name ≠ lit "callcc" → name ≠ lit "app" →
      «namespace».nsLookup (semanticPrimitives.build_rec_env application_preservation_funs env_app (sem_env.v env_app))
          («namespace».Short (implode name)) =
        «namespace».nsLookup (sem_env.v env_app) («namespace».Short (implode name)) := by
  intro h3 h4
  have hi : ∀ a b : HOL.string, a ≠ b → implode a ≠ implode b := fun a b h e => h (mlstring.mlstring.implode.inj e)
  simp [namespaceProps.Aux.nsLookup_nsBind_eq, semanticPrimitives.build_rec_env, application_preservation_funs,
    hi _ _ h3, hi _ _ h4]

/- HOL4: helper -/
def application_preservation_sminus : ast.exp :=
  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Ex"))))
                                [Lit (StrLit (implode (lit "Arity mismatch")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                              Mat (Ident («namespace».Short (implode (lit "t"))))
                                [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "n"))],
                                    Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Con (some («namespace».Short (implode (lit "SNum"))))
                                                [App (Arith ast.Sub IntT)
                                                    [Lit (IntLit (int_of_num 0)),
                                                      Ident («namespace».Short (implode (lit "n")))]]]),
                                        (Pany,
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "sadd"))),
                                                      Fun (implode (lit "t"))
                                                        (Mat (Ident («namespace».Short (implode (lit "t"))))
                                                          [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                                [Pvar (implode (lit "m"))],
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "k"))),
                                                                  Con (some («namespace».Short (implode (lit "SNum"))))
                                                                    [App (Arith ast.Sub IntT)
                                                                        [Ident («namespace».Short (implode (lit "n"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "m")))]]]),
                                                            (Pany,
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "k"))),
                                                                  Ident («namespace».Short (implode (lit "t")))])])],
                                                  Lit (IntLit (int_of_num 0))],
                                              Ident («namespace».Short (implode (lit "ts'")))])]),
                                  (Pany,
                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                      [Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])

theorem application_preservation_body_sminus {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv : sem_env v) (t k : mlstring) (ts : List mlstring) (mlvs : List v) (kv : v) :
    scheme_env mlenv ∧
        «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
          «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "SMinus")))) []]) ∧
            LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv) ts mlvs →
      ∃ envp : sem_env v, sem_env.c envp = scheme_cons_env ∧
        ∀ (start : Nat),
          evaluate { st with clock := start + 4 } mlenv
              [App Opapp
                  [App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                        Ident («namespace».Short t)],
                    cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
            evaluate { st with clock := start }
              { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv (sem_env.v envp)), c := sem_env.c envp }
              [application_preservation_sminus] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec application_preservation_prim [st, mlenv, t, k, ts, mlvs, (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "SMinus")))) []]), kv] mp_tac
  \\ impl_tac
  >- (simp_ [])
  \\ strip_tac
  \\ fs [scheme_env_app_def]
  \\ first_x_assum (qspecl_then [(lit "sminus")] mp_tac)
  \\ disch_then drule
  \\ hol_have (lit "sminus" ≠ lit "fn" ∧ lit "sminus" ≠ lit "k" ∧ lit "sminus" ≠ lit "callcc" ∧ lit "sminus" ≠ lit "app") by_ decide
  \\ impl_tac
  >- (simp_ [])
  \\ impl_tac
  >- (gen_tac
      \\ ml_eval [application_preservation_body, application_preservation_lookup_k])
  \\ strip_tac
  \\ refine ⟨?_, ?_, ‹∀ (start : Nat), evaluate _ mlenv _ = evaluate _ _ _›⟩
  \\ assumption)

/- HOL4: helper -/
def application_preservation_seqv : ast.exp :=
  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                    [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "t1")), Pvar (implode (lit "ts'"))],
                                  Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con (some («namespace».Short (implode (lit "Ex"))))
                                          [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "t2")), Pvar (implode (lit "ts''"))],
                                        Mat (Ident («namespace».Short (implode (lit "ts''"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Mat (Ident («namespace».Short (implode (lit "t1"))))
                                                [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                      [Pvar (implode (lit "n"))],
                                                    Mat (Ident («namespace».Short (implode (lit "t2"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                            [Pvar (implode (lit "m"))],
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Con (some («namespace».Short (implode (lit "SBool"))))
                                                                [App Equality
                                                                    [Ident («namespace».Short (implode (lit "n"))),
                                                                      Ident («namespace».Short (implode (lit "m")))]]]),
                                                        (Pany,
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Con (some («namespace».Short (implode (lit "SBool"))))
                                                                [Con (some («namespace».Short (implode (lit "False"))))
                                                                    []]])]),
                                                  (Pcon (some («namespace».Short (implode (lit "SBool"))))
                                                      [Pvar (implode (lit "b"))],
                                                    Mat (Ident («namespace».Short (implode (lit "t2"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "SBool"))))
                                                            [Pvar (implode (lit "b'"))],
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Con (some («namespace».Short (implode (lit "SBool"))))
                                                                [App Equality
                                                                    [Ident («namespace».Short (implode (lit "b"))),
                                                                      Ident («namespace».Short (implode (lit "b'")))]]]),
                                                        (Pany,
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Con (some («namespace».Short (implode (lit "SBool"))))
                                                                [Con (some («namespace».Short (implode (lit "False"))))
                                                                    []]])]),
                                                  (Pany,
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Con (some («namespace».Short (implode (lit "SBool"))))
                                                          [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                                            (Pany,
                                              Con (some («namespace».Short (implode (lit "Ex"))))
                                                [Lit (StrLit (implode (lit "Arity mismatch")))])])])])

theorem application_preservation_body_seqv {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv : sem_env v) (t k : mlstring) (ts : List mlstring) (mlvs : List v) (kv : v) :
    scheme_env mlenv ∧
        «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
          «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "SEqv")))) []]) ∧
            LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv) ts mlvs →
      ∃ envp : sem_env v, sem_env.c envp = scheme_cons_env ∧
        ∀ (start : Nat),
          evaluate { st with clock := start + 4 } mlenv
              [App Opapp
                  [App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                        Ident («namespace».Short t)],
                    cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
            evaluate { st with clock := start }
              { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv (sem_env.v envp)), c := sem_env.c envp }
              [application_preservation_seqv] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec application_preservation_prim [st, mlenv, t, k, ts, mlvs, (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "SEqv")))) []]), kv] mp_tac
  \\ impl_tac
  >- (simp_ [])
  \\ strip_tac
  \\ fs [scheme_env_app_def]
  \\ first_x_assum (qspecl_then [(lit "seqv")] mp_tac)
  \\ disch_then drule
  \\ hol_have (lit "seqv" ≠ lit "fn" ∧ lit "seqv" ≠ lit "k" ∧ lit "seqv" ≠ lit "callcc" ∧ lit "seqv" ≠ lit "app") by_ decide
  \\ impl_tac
  >- (simp_ [])
  \\ impl_tac
  >- (gen_tac
      \\ ml_eval [application_preservation_body, application_preservation_lookup_k])
  \\ strip_tac
  \\ refine ⟨?_, ?_, ‹∀ (start : Nat), evaluate _ mlenv _ = evaluate _ _ _›⟩
  \\ assumption)

/- HOL4: helper -/
def application_preservation_cons : ast.exp :=
  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                      [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "t1")), Pvar (implode (lit "ts'"))],
                                    Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Con (some («namespace».Short (implode (lit "Ex"))))
                                            [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "t2")), Pvar (implode (lit "ts''"))],
                                          Mat (Ident («namespace».Short (implode (lit "ts''"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Let (some (implode (lit "t")))
                                                  (Con (some («namespace».Short (implode (lit "PairP"))))
                                                    [App AallocFixed
                                                        [Ident («namespace».Short (implode (lit "t1"))),
                                                          Ident («namespace».Short (implode (lit "t2")))]])
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                      Ident («namespace».Short (implode (lit "t")))])),
                                              (Pany,
                                                Con (some («namespace».Short (implode (lit "Ex"))))
                                                  [Lit (StrLit (implode (lit "Arity mismatch")))])])])])

theorem application_preservation_body_cons {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv : sem_env v) (t k : mlstring) (ts : List mlstring) (mlvs : List v) (kv : v) :
    scheme_env mlenv ∧
        «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
          «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "Cons")))) []]) ∧
            LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv) ts mlvs →
      ∃ envp : sem_env v, sem_env.c envp = scheme_cons_env ∧
        ∀ (start : Nat),
          evaluate { st with clock := start + 4 } mlenv
              [App Opapp
                  [App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                        Ident («namespace».Short t)],
                    cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
            evaluate { st with clock := start }
              { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv (sem_env.v envp)), c := sem_env.c envp }
              [application_preservation_cons] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec application_preservation_prim [st, mlenv, t, k, ts, mlvs, (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "Cons")))) []]), kv] mp_tac
  \\ impl_tac
  >- (simp_ [])
  \\ strip_tac
  \\ fs [scheme_env_app_def]
  \\ first_x_assum (qspecl_then [(lit "cons")] mp_tac)
  \\ disch_then drule
  \\ hol_have (lit "cons" ≠ lit "fn" ∧ lit "cons" ≠ lit "k" ∧ lit "cons" ≠ lit "callcc" ∧ lit "cons" ≠ lit "app") by_ decide
  \\ impl_tac
  >- (simp_ [])
  \\ impl_tac
  >- (gen_tac
      \\ ml_eval [application_preservation_body, application_preservation_lookup_k])
  \\ strip_tac
  \\ refine ⟨?_, ?_, ‹∀ (start : Nat), evaluate _ mlenv _ = evaluate _ _ _›⟩
  \\ assumption)

/- HOL4: helper -/
def application_preservation_car : ast.exp :=
  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "Ex"))))
                                        [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                      Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Mat (Ident («namespace».Short (implode (lit "t"))))
                                              [(Pcon (some («namespace».Short (implode (lit "PairP"))))
                                                    [Pvar (implode (lit "pp"))],
                                                  Let (some (implode (lit "t")))
                                                    (App Asub
                                                      [Ident («namespace».Short (implode (lit "pp"))),
                                                        Lit (IntLit (int_of_num 0))])
                                                    (App Opapp
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Ident («namespace».Short (implode (lit "t")))])),
                                                (Pany,
                                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                                    [Lit (StrLit (implode (lit "Can't take car of non-pair")))])]),
                                          (Pany,
                                            Con (some («namespace».Short (implode (lit "Ex"))))
                                              [Lit (StrLit (implode (lit "Arity mismatch")))])])])

theorem application_preservation_body_car {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv : sem_env v) (t k : mlstring) (ts : List mlstring) (mlvs : List v) (kv : v) :
    scheme_env mlenv ∧
        «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
          «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "Car")))) []]) ∧
            LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv) ts mlvs →
      ∃ envp : sem_env v, sem_env.c envp = scheme_cons_env ∧
        ∀ (start : Nat),
          evaluate { st with clock := start + 4 } mlenv
              [App Opapp
                  [App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                        Ident («namespace».Short t)],
                    cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
            evaluate { st with clock := start }
              { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv (sem_env.v envp)), c := sem_env.c envp }
              [application_preservation_car] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec application_preservation_prim [st, mlenv, t, k, ts, mlvs, (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "Car")))) []]), kv] mp_tac
  \\ impl_tac
  >- (simp_ [])
  \\ strip_tac
  \\ fs [scheme_env_app_def]
  \\ first_x_assum (qspecl_then [(lit "car")] mp_tac)
  \\ disch_then drule
  \\ hol_have (lit "car" ≠ lit "fn" ∧ lit "car" ≠ lit "k" ∧ lit "car" ≠ lit "callcc" ∧ lit "car" ≠ lit "app") by_ decide
  \\ impl_tac
  >- (simp_ [])
  \\ impl_tac
  >- (gen_tac
      \\ ml_eval [application_preservation_body, application_preservation_lookup_k])
  \\ strip_tac
  \\ refine ⟨?_, ?_, ‹∀ (start : Nat), evaluate _ mlenv _ = evaluate _ _ _›⟩
  \\ assumption)

/- HOL4: helper -/
def application_preservation_cdr : ast.exp :=
  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con (some («namespace».Short (implode (lit "Ex"))))
                                          [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                        Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Mat (Ident («namespace».Short (implode (lit "t"))))
                                                [(Pcon (some («namespace».Short (implode (lit "PairP"))))
                                                      [Pvar (implode (lit "pp"))],
                                                    Let (some (implode (lit "t")))
                                                      (App Asub
                                                        [Ident («namespace».Short (implode (lit "pp"))),
                                                          Lit (IntLit (int_of_num 1))])
                                                      (App Opapp
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Ident («namespace».Short (implode (lit "t")))])),
                                                  (Pany,
                                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                                      [Lit (StrLit (implode (lit "Can't take cdr of non-pair")))])]),
                                            (Pany,
                                              Con (some («namespace».Short (implode (lit "Ex"))))
                                                [Lit (StrLit (implode (lit "Arity mismatch")))])])])

theorem application_preservation_body_cdr {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv : sem_env v) (t k : mlstring) (ts : List mlstring) (mlvs : List v) (kv : v) :
    scheme_env mlenv ∧
        «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
          «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "Cdr")))) []]) ∧
            LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv) ts mlvs →
      ∃ envp : sem_env v, sem_env.c envp = scheme_cons_env ∧
        ∀ (start : Nat),
          evaluate { st with clock := start + 4 } mlenv
              [App Opapp
                  [App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                        Ident («namespace».Short t)],
                    cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
            evaluate { st with clock := start }
              { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv (sem_env.v envp)), c := sem_env.c envp }
              [application_preservation_cdr] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec application_preservation_prim [st, mlenv, t, k, ts, mlvs, (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "Cdr")))) []]), kv] mp_tac
  \\ impl_tac
  >- (simp_ [])
  \\ strip_tac
  \\ fs [scheme_env_app_def]
  \\ first_x_assum (qspecl_then [(lit "cdr")] mp_tac)
  \\ disch_then drule
  \\ hol_have (lit "cdr" ≠ lit "fn" ∧ lit "cdr" ≠ lit "k" ∧ lit "cdr" ≠ lit "callcc" ∧ lit "cdr" ≠ lit "app") by_ decide
  \\ impl_tac
  >- (simp_ [])
  \\ impl_tac
  >- (gen_tac
      \\ ml_eval [application_preservation_body, application_preservation_lookup_k])
  \\ strip_tac
  \\ refine ⟨?_, ?_, ‹∀ (start : Nat), evaluate _ mlenv _ = evaluate _ _ _›⟩
  \\ assumption)

/- HOL4: helper -/
def application_preservation_isnull : ast.exp :=
  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Con (some («namespace».Short (implode (lit "Ex"))))
                                            [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                          Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Mat (Ident («namespace».Short (implode (lit "t"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "Null")))) [],
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Con (some («namespace».Short (implode (lit "SBool"))))
                                                            [Con (some («namespace».Short (implode (lit "True")))) []]]),
                                                    (Pany,
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Con (some («namespace».Short (implode (lit "SBool"))))
                                                            [Con (some («namespace».Short (implode (lit "False"))))
                                                                []]])]),
                                              (Pany,
                                                Con (some («namespace».Short (implode (lit "Ex"))))
                                                  [Lit (StrLit (implode (lit "Arity mismatch")))])])])

theorem application_preservation_body_isnull {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv : sem_env v) (t k : mlstring) (ts : List mlstring) (mlvs : List v) (kv : v) :
    scheme_env mlenv ∧
        «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
          «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "IsNull")))) []]) ∧
            LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv) ts mlvs →
      ∃ envp : sem_env v, sem_env.c envp = scheme_cons_env ∧
        ∀ (start : Nat),
          evaluate { st with clock := start + 4 } mlenv
              [App Opapp
                  [App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                        Ident («namespace».Short t)],
                    cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
            evaluate { st with clock := start }
              { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv (sem_env.v envp)), c := sem_env.c envp }
              [application_preservation_isnull] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec application_preservation_prim [st, mlenv, t, k, ts, mlvs, (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "IsNull")))) []]), kv] mp_tac
  \\ impl_tac
  >- (simp_ [])
  \\ strip_tac
  \\ fs [scheme_env_app_def]
  \\ first_x_assum (qspecl_then [(lit "isnull")] mp_tac)
  \\ disch_then drule
  \\ hol_have (lit "isnull" ≠ lit "fn" ∧ lit "isnull" ≠ lit "k" ∧ lit "isnull" ≠ lit "callcc" ∧ lit "isnull" ≠ lit "app") by_ decide
  \\ impl_tac
  >- (simp_ [])
  \\ impl_tac
  >- (gen_tac
      \\ ml_eval [application_preservation_body, application_preservation_lookup_k])
  \\ strip_tac
  \\ refine ⟨?_, ?_, ‹∀ (start : Nat), evaluate _ mlenv _ = evaluate _ _ _›⟩
  \\ assumption)

/- HOL4: helper -/
def application_preservation_ispair : ast.exp :=
  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con (some («namespace».Short (implode (lit "Ex"))))
                                              [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                            Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                  Mat (Ident («namespace».Short (implode (lit "t"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "PairP")))) [Pany],
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Con (some («namespace».Short (implode (lit "SBool"))))
                                                              [Con (some («namespace».Short (implode (lit "True"))))
                                                                  []]]),
                                                      (Pany,
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Con (some («namespace».Short (implode (lit "SBool"))))
                                                              [Con (some («namespace».Short (implode (lit "False"))))
                                                                  []]])]),
                                                (Pany,
                                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                                    [Lit (StrLit (implode (lit "Arity mismatch")))])])])

theorem application_preservation_body_ispair {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv : sem_env v) (t k : mlstring) (ts : List mlstring) (mlvs : List v) (kv : v) :
    scheme_env mlenv ∧
        «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
          «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "IsPair")))) []]) ∧
            LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv) ts mlvs →
      ∃ envp : sem_env v, sem_env.c envp = scheme_cons_env ∧
        ∀ (start : Nat),
          evaluate { st with clock := start + 4 } mlenv
              [App Opapp
                  [App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                        Ident («namespace».Short t)],
                    cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
            evaluate { st with clock := start }
              { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv (sem_env.v envp)), c := sem_env.c envp }
              [application_preservation_ispair] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec application_preservation_prim [st, mlenv, t, k, ts, mlvs, (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "IsPair")))) []]), kv] mp_tac
  \\ impl_tac
  >- (simp_ [])
  \\ strip_tac
  \\ fs [scheme_env_app_def]
  \\ first_x_assum (qspecl_then [(lit "ispair")] mp_tac)
  \\ disch_then drule
  \\ hol_have (lit "ispair" ≠ lit "fn" ∧ lit "ispair" ≠ lit "k" ∧ lit "ispair" ≠ lit "callcc" ∧ lit "ispair" ≠ lit "app") by_ decide
  \\ impl_tac
  >- (simp_ [])
  \\ impl_tac
  >- (gen_tac
      \\ ml_eval [application_preservation_body, application_preservation_lookup_k])
  \\ strip_tac
  \\ refine ⟨?_, ?_, ‹∀ (start : Nat), evaluate _ mlenv _ = evaluate _ _ _›⟩
  \\ assumption)

/- HOL4: helper -/
def application_preservation_throw : ast.exp :=
  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con (some («namespace».Short (implode (lit "Ex"))))
                                                [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                              Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Ident («namespace».Short (implode (lit "t")))]),
                                                  (Pany,
                                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                                      [Lit (StrLit (implode (lit "Arity mismatch")))])])])

theorem application_preservation_body_throw {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv : sem_env v) (t k : mlstring) (ts : List mlstring) (mlvs : List v) (kv kv0 : v) :
    scheme_env mlenv ∧
        «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
          «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some (Conv (some (TypeStamp (implode (lit "Throw")) 4 8)) [kv0]) ∧
            LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv) ts mlvs →
      ∃ envp : sem_env v, sem_env.c envp = scheme_cons_env ∧
        ∀ (start : Nat),
          evaluate { st with clock := start + 4 } mlenv
              [App Opapp [App Opapp [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)], Ident («namespace».Short t)], cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
            evaluate { st with clock := start }
              { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv0 (sem_env.v envp)), c := sem_env.c envp }
              [application_preservation_throw] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec application_preservation_app [st, mlenv, t, k, ts, mlvs, (Conv (some (TypeStamp (implode (lit "Throw")) 4 8)) [kv0]), kv] mp_tac
  \\ impl_tac
  >- (simp_ [])
  \\ strip_tac
  \\ hol_have (scheme_env_app env_app) by_ (exact ‹∀ e0 : sem_env v, e0 = env_app → scheme_env_app e0› env_app rfl)
  \\ fs [scheme_env_app_def]
  \\ hol_have (∃ envp : sem_env v, «namespace».nsLookup (sem_env.v env_app) («namespace».Short (implode (lit "throw"))) = some (Closure envp (implode (lit "k")) (Fun (implode (lit "ts")) application_preservation_throw)) ∧ sem_env.c envp = scheme_cons_env) by_ (unfold application_preservation_throw; refine ⟨_, by assumption, by assumption⟩)
  \\ rename1 (sem_env.c envp = scheme_cons_env)
  \\ hol_have (lit "throw" ≠ lit "fn" ∧ lit "throw" ≠ lit "k" ∧ lit "throw" ≠ lit "callcc" ∧ lit "throw" ≠ lit "app") by_ decide
  \\ hol_have («namespace».nsLookup (sem_env.v { env_app with v := «namespace».nsBind (implode (lit "fn")) (Conv (some (TypeStamp (implode (lit "Throw")) 4 8)) [kv0]) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v)) }) («namespace».Short (implode (lit "throw"))) = some (Closure envp (implode (lit "k")) (Fun (implode (lit "ts")) application_preservation_throw))) by_ (rw [application_preservation_lookup env_app _ kv (lit "throw") (by decide) (by decide) (by decide) (by decide)]; assumption)
  \\ hol_have («namespace».nsLookup (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v) («namespace».Short (implode (lit "throw"))) = some (Closure envp (implode (lit "k")) (Fun (implode (lit "ts")) application_preservation_throw))) by_ (simp [semanticPrimitives.build_rec_env, application_preservation_funs, namespaceProps.Aux.nsLookup_nsBind_eq, mlstring.mlstring.implode.injEq, show lit "throw" ≠ lit "callcc" by decide, show lit "throw" ≠ lit "app" by decide]; assumption)
  \\ first_x_assum (qspecl_then [{ envp with v := «namespace».nsBind (implode (lit "k")) kv0 envp.v }, (implode (lit "ts")), application_preservation_throw, 1] mp_tac)
  \\ impl_tac
  >- (gen_tac
      \\ ml_eval [application_preservation_body, application_preservation_lookup_k, do_opapp_def, dec_clock_def])
  \\ strip_tac
  \\ qexists_tac (envp)
  \\ fs [])

/- HOL4: helper -/
theorem application_preservation_scheme_env (env_app envB : sem_env v) :
    scheme_env_app env_app ∧ sem_env.c envB = scheme_cons_env ∧
      «namespace».nsLookup (sem_env.v envB) («namespace».Short (implode (lit "callcc"))) = some (Recclosure env_app application_preservation_funs (implode (lit "callcc"))) ∧
      «namespace».nsLookup (sem_env.v envB) («namespace».Short (implode (lit "app"))) = some (Recclosure env_app application_preservation_funs (implode (lit "app"))) ∧
      «namespace».nsLookup (sem_env.v envB) («namespace».Short (implode (lit "allocate_list"))) = «namespace».nsLookup (sem_env.v env_app) («namespace».Short (implode (lit "allocate_list"))) →
    scheme_env envB := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ [scheme_env_def, application_preservation_funs, application_preservation_body]
  \\ fs [scheme_env_app_def]
  \\ metis_tac [])

/- HOL4: helper -/
def application_preservation_callcc : ast.exp :=
  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                    [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))],
                                  Mat (Ident («namespace».Short (implode (lit "ts"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "k'")))
                                          (Fun (implode (lit "t0"))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "app"))),
                                                        Ident («namespace».Short (implode (lit "k")))],
                                                    Ident («namespace».Short (implode (lit "t")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "t0"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]))
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "k'"))),
                                              Con (some («namespace».Short (implode (lit "Throw"))))
                                                [Ident («namespace».Short (implode (lit "k")))]])),
                                      (Pany,
                                        Con (some («namespace».Short (implode (lit "Ex"))))
                                          [Lit (StrLit (implode (lit "Arity mismatch")))])])])

theorem application_preservation_body_callcc {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv : sem_env v) (t k : mlstring) (ts : List mlstring) (mlvs : List v) (kv : v) :
    scheme_env mlenv ∧
        «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
          «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "CallCC")))) []]) ∧
            LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv) ts mlvs →
      ∃ env_app : sem_env v, sem_env.c env_app = scheme_cons_env ∧ (∀ e0 : sem_env v, e0 = env_app → scheme_env_app e0) ∧
        ∀ (start : Nat),
          evaluate { st with clock := start + 4 } mlenv
              [App Opapp [App Opapp [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)], Ident («namespace».Short t)], cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
            evaluate { st with clock := start }
              { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v)), c := sem_env.c env_app }
              [application_preservation_callcc] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec application_preservation_app [st, mlenv, t, k, ts, mlvs, (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "CallCC")))) []]), kv] mp_tac
  \\ impl_tac
  >- (subst_vars
      \\ simp_ [])
  \\ strip_tac
  \\ hol_have (scheme_env_app env_app) by_ (exact ‹∀ e0 : sem_env v, e0 = env_app → scheme_env_app e0› env_app rfl)
  \\ first_x_assum (qspecl_then [{ env_app with v := «namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v) }, (implode (lit "ts")), application_preservation_callcc, 1] mp_tac)
  \\ impl_tac
  >- (gen_tac
      \\ ml_eval [application_preservation_body, application_preservation_lookup_k, do_opapp_def, dec_clock_def, application_preservation_funs, semanticPrimitives.build_rec_env, semanticPrimitives.find_recfun, application_preservation_callcc])
  \\ strip_tac
  \\ qexists_tac (env_app)
  \\ conj_tac
  >- (simp_ [])
  \\ conj_tac
  >- (rpt strip_tac
      \\ subst_vars
      \\ simp_ [])
  \\ fs [])

/- HOL4: helper -/
theorem application_preservation_cont (ks : List (fmap mlstring Nat × cont)) (kv m : v) (h : val) (envB : sem_env v) :
    cont_rel ks kv → ml_v_vals h m →
    «namespace».nsLookup (sem_env.v envB) («namespace».Short (implode (lit "k"))) = some kv →
    «namespace».nsLookup (sem_env.v envB) («namespace».Short (implode (lit "t"))) = some m →
    scheme_env envB →
    cont_rel ((FEMPTY, cont.ApplyK (some (h, [])) []) :: ks)
      (semanticPrimitives.Closure envB (implode (lit "t0"))
        (App Opapp [App Opapp [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short (implode (lit "k")))], Ident («namespace».Short (implode (lit "t")))],
          Con (some («namespace».Short (implode (lit "::")))) [Ident («namespace».Short (implode (lit "t0"))), Con (some («namespace».Short (implode (lit "[]")))) []]])) := by
  intro h1 h2 h3 h4 h5
  refine cont_rel.rule12 envB [] h _ ks kv m [] FEMPTY (implode (lit "t0")) [] [] h1 h3 (by simp [cps_app_ts]) ?_ h2 h4 rfl (by simp) (by simp [HOL.LIST_REL]) h5 (env_rel_FEMPTY _)
  simp [scheme_to_cake.cps_transform_app, scheme_to_cake.cons_list, HOL.MAP, HOL.REVERSE]

/- HOL4: helper -/
def application_preservation_sadd : ast.exp :=
  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "k"))),
                                        Con (some («namespace».Short (implode (lit "SNum"))))
                                          [Ident («namespace».Short (implode (lit "n")))]]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                    Mat (Ident («namespace».Short (implode (lit "t"))))
                                      [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                            [Pvar (implode (lit "tn"))],
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "sadd"))),
                                                      Ident («namespace».Short (implode (lit "k")))],
                                                  App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "n"))),
                                                      Ident («namespace».Short (implode (lit "tn")))]],
                                              Ident («namespace».Short (implode (lit "ts'")))]),
                                        (Pany,
                                          Con (some («namespace».Short (implode (lit "Ex"))))
                                            [Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])

def application_preservation_sadd_res (r : e_or_v) (kv : v) (env2 : sem_env v) (body2 : ast.exp) : Prop :=
  (∃ m : Int, r = e_or_v.Val (val.SNum m) ∧ body2 = (App Opapp [(Ident («namespace».Short (implode (lit "k")))), Con (some («namespace».Short (implode (lit "SNum")))) [(Ident («namespace».Short (implode (lit "n"))))]]) ∧
      «namespace».nsLookup (sem_env.v env2) («namespace».Short (implode (lit "k"))) = some kv ∧ «namespace».nsLookup (sem_env.v env2) («namespace».Short (implode (lit "n"))) = some (Litv (IntLit m))) ∨
    (r = e_or_v.Exception (implode (lit "Arith-op applied to non-number")) ∧ body2 = (Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arith-op applied to non-number")))]))

def application_preservation_sadd_funs (rb : ast.exp) : List (mlstring × mlstring × ast.exp) :=
  [((implode (lit "sadd")), (implode (lit "k")), Fun (implode (lit "n")) (Fun (implode (lit "ts")) rb))]

theorem application_preservation_sadd_step {ffi : Type} [Nonempty ffi] (st : state ffi) (env_cl : sem_env v) (kv : v) (rb : ast.exp) (x n : Int) (rest : List v) :
    sem_env.c env_cl = scheme_cons_env →
    ∀ (s : Nat), evaluate { st with clock := s + 3 } { env_cl with v := «namespace».nsBind (implode (lit "ts")) (vcons_list ((Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) :: rest)) («namespace».nsBind (implode (lit "n")) (Litv (IntLit n)) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env (application_preservation_sadd_funs rb) env_cl env_cl.v))) } [application_preservation_sadd] =
      evaluate { st with clock := s } { env_cl with v := «namespace».nsBind (implode (lit "ts")) (vcons_list rest) («namespace».nsBind (implode (lit "n")) (Litv (IntLit (x + n))) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env (application_preservation_sadd_funs rb) env_cl env_cl.v))) } [rb] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ ml_eval [application_preservation_sadd, application_preservation_sadd_funs, semanticPrimitives.build_rec_env, semanticPrimitives.find_recfun, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type])

/- HOL4: helper -/
theorem application_preservation_sadd_loop {ffi : Type} [Nonempty ffi] (st : state ffi) (env_cl : sem_env v) (kv : v) :
    sem_env.c env_cl = scheme_cons_env →
    ∀ (vs : List val) (mlvs : List v) (n : Int), LIST_REL ml_v_vals vs mlvs →
      ∃ (ck : Nat) (env2 : sem_env v) (body2 : ast.exp),
        (∀ (start : Nat), evaluate { st with clock := start + ck } { env_cl with v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "n")) (Litv (IntLit n)) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env (application_preservation_sadd_funs application_preservation_sadd) env_cl env_cl.v))) } [application_preservation_sadd] =
          evaluate { st with clock := start } env2 [body2]) ∧ sem_env.c env2 = scheme_cons_env ∧
        application_preservation_sadd_res (scheme_semantics.sadd vs n) kv env2 body2 := by
  hol4 ⟨⟩ (strip_tac
  \\ Induct_on vs
  \\ rpt strip_tac
  >- (hol_have (mlvs = []) by_ (cases mlvs <;> simp_all [HOL.LIST_REL])
    \\ subst_vars
    \\ qexists_tac (0)
    \\ qexists_tac ({ env_cl with v := «namespace».nsBind (implode (lit "ts")) (vcons_list []) («namespace».nsBind (implode (lit "n")) (Litv (IntLit n)) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env (application_preservation_sadd_funs application_preservation_sadd) env_cl env_cl.v))) })
    \\ qexists_tac ((App Opapp [(Ident («namespace».Short (implode (lit "k")))), Con (some («namespace».Short (implode (lit "SNum")))) [(Ident («namespace».Short (implode (lit "n"))))]]))
    \\ conj_tac >- (gen_tac \\ ml_eval [application_preservation_sadd, application_preservation_sadd_funs, semanticPrimitives.build_rec_env, semanticPrimitives.find_recfun, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type])
    \\ conj_tac >- (simp_ [])
    \\ ml_eval [application_preservation_sadd_res, scheme_semantics.sadd, application_preservation_sadd, application_preservation_sadd_funs, semanticPrimitives.build_rec_env, semanticPrimitives.find_recfun, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type])
  \\ hol_have (∃ m1 rest, mlvs = m1 :: rest ∧ ml_v_vals h m1 ∧ LIST_REL ml_v_vals vs rest) by_ (cases mlvs <;> simp_all [HOL.LIST_REL])
  \\ rename1 (mlvs = m1 :: rest)
  \\ subst_vars
  \\ Cases_on (∃ x, h = val.SNum x)
  >- (hol_have (∃ x, h = val.SNum x ∧ m1 = (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)])) by_ (obtain ⟨x, hx⟩ := ‹∃ x, h = val.SNum x›; refine ⟨x, hx, application_preservation_snum_val _ _ ?_⟩; subst hx; assumption)
    \\ first_x_assum (qspecl_then [rest, (x + n)] mp_tac)
    \\ impl_tac >- (simp_ [])
    \\ strip_tac
    \\ qexists_tac (ck + 3)
    \\ qexists_tac (env2)
    \\ qexists_tac (body2)
    \\ conj_tac >- (gen_tac \\ mp_tac_spec application_preservation_sadd_step [st, env_cl, kv, application_preservation_sadd, x, n, rest] mp_tac \\ impl_tac >- (simp_ []) \\ disch_then (qspecl_then [start + ck] mp_tac) \\ simp_ [])
    \\ simp_ [scheme_semantics.sadd])
  \\ hol_have (∃ cons pos args, m1 = Conv (some (TypeStamp cons 4 pos)) args ∧ (0 = pos) = False) by_
       (qpat_x_assum (ml_v_vals h m1) mp_tac
        \\ Cases_on h
        \\ simp_ [Once ml_v_vals_cases]
        \\ rpt strip_tac
        \\ gvs [])
  \\ qexists_tac (0)
  \\ qexists_tac ({ env_cl with v := «namespace».nsBind (implode (lit "ts")) (vcons_list (m1 :: rest)) («namespace».nsBind (implode (lit "n")) (Litv (IntLit n)) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env (application_preservation_sadd_funs application_preservation_sadd) env_cl env_cl.v))) })
  \\ qexists_tac ((Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arith-op applied to non-number")))]))
  \\ conj_tac
  >- (gen_tac
      \\ ml_eval [application_preservation_sadd, application_preservation_sadd_funs, semanticPrimitives.build_rec_env, semanticPrimitives.find_recfun, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type])
  \\ conj_tac
  >- (simp_ [])
  \\ Cases_on h
  \\ fs [application_preservation_sadd_res, scheme_semantics.sadd])

/- HOL4: helper -/
def application_preservation_smul : ast.exp :=
  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "k"))),
                                          Con (some («namespace».Short (implode (lit "SNum"))))
                                            [Ident («namespace».Short (implode (lit "n")))]]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                      Mat (Ident («namespace».Short (implode (lit "t"))))
                                        [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                              [Pvar (implode (lit "tn"))],
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "smul"))),
                                                        Ident («namespace».Short (implode (lit "k")))],
                                                    App (Arith ast.Mul IntT)
                                                      [Ident («namespace».Short (implode (lit "n"))),
                                                        Ident («namespace».Short (implode (lit "tn")))]],
                                                Ident («namespace».Short (implode (lit "ts'")))]),
                                          (Pany,
                                            Con (some («namespace».Short (implode (lit "Ex"))))
                                              [Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])

def application_preservation_smul_res (r : e_or_v) (kv : v) (env2 : sem_env v) (body2 : ast.exp) : Prop :=
  (∃ m : Int, r = e_or_v.Val (val.SNum m) ∧ body2 = (App Opapp [(Ident («namespace».Short (implode (lit "k")))), Con (some («namespace».Short (implode (lit "SNum")))) [(Ident («namespace».Short (implode (lit "n"))))]]) ∧
      «namespace».nsLookup (sem_env.v env2) («namespace».Short (implode (lit "k"))) = some kv ∧ «namespace».nsLookup (sem_env.v env2) («namespace».Short (implode (lit "n"))) = some (Litv (IntLit m))) ∨
    (r = e_or_v.Exception (implode (lit "Arith-op applied to non-number")) ∧ body2 = (Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arith-op applied to non-number")))]))

def application_preservation_smul_funs (rb : ast.exp) : List (mlstring × mlstring × ast.exp) :=
  [((implode (lit "smul")), (implode (lit "k")), Fun (implode (lit "n")) (Fun (implode (lit "ts")) rb))]

theorem application_preservation_smul_step {ffi : Type} [Nonempty ffi] (st : state ffi) (env_cl : sem_env v) (kv : v) (rb : ast.exp) (x n : Int) (rest : List v) :
    sem_env.c env_cl = scheme_cons_env →
    ∀ (s : Nat), evaluate { st with clock := s + 3 } { env_cl with v := «namespace».nsBind (implode (lit "ts")) (vcons_list ((Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) :: rest)) («namespace».nsBind (implode (lit "n")) (Litv (IntLit n)) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env (application_preservation_smul_funs rb) env_cl env_cl.v))) } [application_preservation_smul] =
      evaluate { st with clock := s } { env_cl with v := «namespace».nsBind (implode (lit "ts")) (vcons_list rest) («namespace».nsBind (implode (lit "n")) (Litv (IntLit (x * n))) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env (application_preservation_smul_funs rb) env_cl env_cl.v))) } [rb] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ ml_eval [application_preservation_smul, application_preservation_smul_funs, semanticPrimitives.build_rec_env, semanticPrimitives.find_recfun, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, Int.mul_comm, semanticPrimitives.do_arith, semanticPrimitives.check_type])

/- HOL4: helper -/
theorem application_preservation_smul_loop {ffi : Type} [Nonempty ffi] (st : state ffi) (env_cl : sem_env v) (kv : v) :
    sem_env.c env_cl = scheme_cons_env →
    ∀ (vs : List val) (mlvs : List v) (n : Int), LIST_REL ml_v_vals vs mlvs →
      ∃ (ck : Nat) (env2 : sem_env v) (body2 : ast.exp),
        (∀ (start : Nat), evaluate { st with clock := start + ck } { env_cl with v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "n")) (Litv (IntLit n)) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env (application_preservation_smul_funs application_preservation_smul) env_cl env_cl.v))) } [application_preservation_smul] =
          evaluate { st with clock := start } env2 [body2]) ∧ sem_env.c env2 = scheme_cons_env ∧
        application_preservation_smul_res (scheme_semantics.smul vs n) kv env2 body2 := by
  hol4 ⟨⟩ (strip_tac
  \\ Induct_on vs
  \\ rpt strip_tac
  >- (hol_have (mlvs = []) by_ (cases mlvs <;> simp_all [HOL.LIST_REL])
    \\ subst_vars
    \\ qexists_tac (0)
    \\ qexists_tac ({ env_cl with v := «namespace».nsBind (implode (lit "ts")) (vcons_list []) («namespace».nsBind (implode (lit "n")) (Litv (IntLit n)) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env (application_preservation_smul_funs application_preservation_smul) env_cl env_cl.v))) })
    \\ qexists_tac ((App Opapp [(Ident («namespace».Short (implode (lit "k")))), Con (some («namespace».Short (implode (lit "SNum")))) [(Ident («namespace».Short (implode (lit "n"))))]]))
    \\ conj_tac >- (gen_tac \\ ml_eval [application_preservation_smul, application_preservation_smul_funs, semanticPrimitives.build_rec_env, semanticPrimitives.find_recfun, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type])
    \\ conj_tac >- (simp_ [])
    \\ ml_eval [application_preservation_smul_res, scheme_semantics.smul, application_preservation_smul, application_preservation_smul_funs, semanticPrimitives.build_rec_env, semanticPrimitives.find_recfun, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type])
  \\ hol_have (∃ m1 rest, mlvs = m1 :: rest ∧ ml_v_vals h m1 ∧ LIST_REL ml_v_vals vs rest) by_ (cases mlvs <;> simp_all [HOL.LIST_REL])
  \\ rename1 (mlvs = m1 :: rest)
  \\ subst_vars
  \\ Cases_on (∃ x, h = val.SNum x)
  >- (hol_have (∃ x, h = val.SNum x ∧ m1 = (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)])) by_ (obtain ⟨x, hx⟩ := ‹∃ x, h = val.SNum x›; refine ⟨x, hx, application_preservation_snum_val _ _ ?_⟩; subst hx; assumption)
    \\ first_x_assum (qspecl_then [rest, (x * n)] mp_tac)
    \\ impl_tac >- (simp_ [])
    \\ strip_tac
    \\ qexists_tac (ck + 3)
    \\ qexists_tac (env2)
    \\ qexists_tac (body2)
    \\ conj_tac >- (gen_tac \\ mp_tac_spec application_preservation_smul_step [st, env_cl, kv, application_preservation_smul, x, n, rest] mp_tac \\ impl_tac >- (simp_ []) \\ disch_then (qspecl_then [start + ck] mp_tac) \\ simp_ [])
    \\ simp_ [scheme_semantics.smul])
  \\ hol_have (∃ cons pos args, m1 = Conv (some (TypeStamp cons 4 pos)) args ∧ (0 = pos) = False) by_
       (qpat_x_assum (ml_v_vals h m1) mp_tac
        \\ Cases_on h
        \\ simp_ [Once ml_v_vals_cases]
        \\ rpt strip_tac
        \\ gvs [])
  \\ qexists_tac (0)
  \\ qexists_tac ({ env_cl with v := «namespace».nsBind (implode (lit "ts")) (vcons_list (m1 :: rest)) («namespace».nsBind (implode (lit "n")) (Litv (IntLit n)) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env (application_preservation_smul_funs application_preservation_smul) env_cl env_cl.v))) })
  \\ qexists_tac ((Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Arith-op applied to non-number")))]))
  \\ conj_tac
  >- (gen_tac
      \\ ml_eval [application_preservation_smul, application_preservation_smul_funs, semanticPrimitives.build_rec_env, semanticPrimitives.find_recfun, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type])
  \\ conj_tac
  >- (simp_ [])
  \\ Cases_on h
  \\ fs [application_preservation_smul_res, scheme_semantics.smul])

/- HOL4: helper -/
def application_preservation_sminus_k : ast.exp :=
  (Mat (Ident («namespace».Short (implode (lit "t"))))
                                                          [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                                [Pvar (implode (lit "m"))],
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "k"))),
                                                                  Con (some («namespace».Short (implode (lit "SNum"))))
                                                                    [App (Arith ast.Sub IntT)
                                                                        [Ident («namespace».Short (implode (lit "n"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "m")))]]]),
                                                            (Pany,
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "k"))),
                                                                  Ident («namespace».Short (implode (lit "t")))])])

theorem application_preservation_sminus_enter {ffi : Type} [Nonempty ffi] (st : state ffi) (env_sm env_rc : sem_env v) (kv r : v) (rs : List v) (x : Int) (rb : ast.exp) :
    sem_env.c env_sm = scheme_cons_env ∧ sem_env.c env_rc = scheme_cons_env ∧
      «namespace».nsLookup (sem_env.v env_sm) («namespace».Short (implode (lit "sadd"))) = some (Recclosure env_rc (application_preservation_sadd_funs rb) (implode (lit "sadd"))) →
    ∀ (s : Nat), evaluate { st with clock := s + 3 } { env_sm with v := «namespace».nsBind (implode (lit "ts")) (vcons_list ((Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) :: r :: rs)) («namespace».nsBind (implode (lit "k")) kv env_sm.v) } [application_preservation_sminus] =
      evaluate { st with clock := s } { env_rc with v := «namespace».nsBind (implode (lit "ts")) (vcons_list (r :: rs)) («namespace».nsBind (implode (lit "n")) (Litv (IntLit 0)) («namespace».nsBind (implode (lit "k")) (semanticPrimitives.Closure { env_sm with v := «namespace».nsBind (implode (lit "n")) (Litv (IntLit x)) («namespace».nsBind (implode (lit "ts'")) (vcons_list (r :: rs)) («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) («namespace».nsBind (implode (lit "ts")) (vcons_list ((Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) :: r :: rs)) («namespace».nsBind (implode (lit "k")) kv env_sm.v)))) } (implode (lit "t")) application_preservation_sminus_k) (semanticPrimitives.build_rec_env (application_preservation_sadd_funs rb) env_rc env_rc.v))) } [rb] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ ml_eval [application_preservation_sminus, application_preservation_sminus_k, application_preservation_sadd_funs, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type, semanticPrimitives.build_rec_env, semanticPrimitives.find_recfun])

/- HOL4: helper -/
theorem application_preservation_sminus_ret {ffi : Type} [Nonempty ffi] (st : state ffi) (env2 envk : sem_env v) (m n : Int) :
    sem_env.c env2 = scheme_cons_env ∧ sem_env.c envk = scheme_cons_env ∧
      «namespace».nsLookup (sem_env.v env2) («namespace».Short (implode (lit "k"))) = some (semanticPrimitives.Closure envk (implode (lit "t")) application_preservation_sminus_k) ∧
      «namespace».nsLookup (sem_env.v env2) («namespace».Short (implode (lit "n"))) = some (Litv (IntLit m)) ∧
      «namespace».nsLookup (sem_env.v envk) («namespace».Short (implode (lit "n"))) = some (Litv (IntLit n)) →
    ∀ (s : Nat), evaluate { st with clock := s + 1 } env2 [App Opapp [(Ident («namespace».Short (implode (lit "k")))), Con (some («namespace».Short (implode (lit "SNum")))) [(Ident («namespace».Short (implode (lit "n"))))]]] =
      evaluate { st with clock := s } { envk with v := «namespace».nsBind (implode (lit "m")) (Litv (IntLit m)) («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit m)]) envk.v) } [(App Opapp [(Ident («namespace».Short (implode (lit "k")))), Con (some («namespace».Short (implode (lit "SNum")))) [(App (Arith ast.Sub IntT) [(Ident («namespace».Short (implode (lit "n")))), (Ident («namespace».Short (implode (lit "m"))))])]])] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ ml_eval [application_preservation_sminus_k, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type, semanticPrimitives.build_rec_env, semanticPrimitives.find_recfun])

/- HOL4: helper -/
theorem application_preservation_SAdd {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    application store ks (val.Prim prim.SAdd) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.SAdd) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.SAdd) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ hol_have (store' = store ∧ ks' = ks ∧ e' = scheme_semantics.sadd vs 0) by_ (simp_all [application])
 \\ mp_tac_spec application_preservation_app [st, mlenv, t, k, ts, mlvs, (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "SAdd")))) []]), kv] mp_tac
 \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
 \\ strip_tac
 \\ hol_have (scheme_env_app env_app) by_ (exact ‹∀ e0 : sem_env v, e0 = env_app → scheme_env_app e0› env_app rfl)
 \\ fs [scheme_env_app_def]
 \\ hol_have (∃ env_rc : sem_env v, «namespace».nsLookup (sem_env.v env_app) («namespace».Short (implode (lit "sadd"))) = some (Recclosure env_rc (application_preservation_sadd_funs application_preservation_sadd) (implode (lit "sadd"))) ∧ sem_env.c env_rc = scheme_cons_env) by_ (unfold application_preservation_sadd_funs application_preservation_sadd; refine ⟨_, by assumption, by assumption⟩)

 \\ hol_have («namespace».nsLookup (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v) («namespace».Short (implode (lit "sadd"))) = some (Recclosure env_rc (application_preservation_sadd_funs application_preservation_sadd) (implode (lit "sadd")))) by_ (rw [application_preservation_rec_lookup env_app (lit "sadd") (by decide) (by decide)]; assumption)
 \\ first_x_assum (qspecl_then [{ env_rc with v := «namespace».nsBind (implode (lit "n")) (Litv (IntLit 0)) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env (application_preservation_sadd_funs application_preservation_sadd) env_rc env_rc.v)) }, (implode (lit "ts")), application_preservation_sadd, 2] mp_tac)
 \\ impl_tac >- (gen_tac
   \\ ml_eval [application_preservation_body, application_preservation_lookup_k, application_preservation_sadd, application_preservation_sadd_funs, semanticPrimitives.build_rec_env, semanticPrimitives.find_recfun, do_opapp_def, dec_clock_def])
 \\ strip_tac
 \\ mp_tac_spec application_preservation_sadd_loop [st, env_rc, kv] mp_tac
 \\ impl_tac >- (simp_ [])
 \\ disch_then (qspecl_then [vs, mlvs, 0] mp_tac)
 \\ impl_tac >- (simp_ [])
 \\ strip_tac
 \\ hol_have (∀ (start : Nat), evaluate { st with clock := start + (ck + (2 + 3)) } mlenv [App Opapp [App Opapp [App Opapp [(Ident («namespace».Short (implode (lit "app")))), Ident («namespace».Short k)], Ident («namespace».Short t)], cons_list (MAP (Ident ∘ «namespace».Short) ts)]] = evaluate { st with clock := start } env2 [body2]) by_ (exact application_preservation_chain st mlenv _ env2 _ _ body2 _ ck (by assumption) (by assumption))
 \\ subst_vars
 \\ qpat_x_assum (application_preservation_sadd_res aaa bbb ccc ddd) mp_tac
 \\ rewrite_tac [application_preservation_sadd_res]
 \\ strip_tac
 \\ subst_vars
 \\ simp_ []
 >- (drule application_preservation_val
   \\ disch_then (qspecl_then [env2, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit m)]), (val.SNum m), (Con (some («namespace».Short (implode (lit "SNum")))) [(Ident («namespace».Short (implode (lit "n"))))]), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [ml_v_vals_cases, bool_val_rel_cases])
   \\ disch_then irule)
 \\ drule application_preservation_ex
 \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arith-op applied to non-number")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [])
 \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_SMul {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    application store ks (val.Prim prim.SMul) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.SMul) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.SMul) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ hol_have (store' = store ∧ ks' = ks ∧ e' = scheme_semantics.smul vs 1) by_ (simp_all [application])
 \\ mp_tac_spec application_preservation_app [st, mlenv, t, k, ts, mlvs, (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "SMul")))) []]), kv] mp_tac
 \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
 \\ strip_tac
 \\ hol_have (scheme_env_app env_app) by_ (exact ‹∀ e0 : sem_env v, e0 = env_app → scheme_env_app e0› env_app rfl)
 \\ fs [scheme_env_app_def]
 \\ hol_have (∃ env_rc : sem_env v, «namespace».nsLookup (sem_env.v env_app) («namespace».Short (implode (lit "smul"))) = some (Recclosure env_rc (application_preservation_smul_funs application_preservation_smul) (implode (lit "smul"))) ∧ sem_env.c env_rc = scheme_cons_env) by_ (unfold application_preservation_smul_funs application_preservation_smul; refine ⟨_, by assumption, by assumption⟩)

 \\ hol_have («namespace».nsLookup (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v) («namespace».Short (implode (lit "smul"))) = some (Recclosure env_rc (application_preservation_smul_funs application_preservation_smul) (implode (lit "smul")))) by_ (rw [application_preservation_rec_lookup env_app (lit "smul") (by decide) (by decide)]; assumption)
 \\ first_x_assum (qspecl_then [{ env_rc with v := «namespace».nsBind (implode (lit "n")) (Litv (IntLit 1)) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env (application_preservation_smul_funs application_preservation_smul) env_rc env_rc.v)) }, (implode (lit "ts")), application_preservation_smul, 2] mp_tac)
 \\ impl_tac >- (gen_tac
   \\ ml_eval [application_preservation_body, application_preservation_lookup_k, application_preservation_smul, application_preservation_smul_funs, semanticPrimitives.build_rec_env, semanticPrimitives.find_recfun, do_opapp_def, dec_clock_def])
 \\ strip_tac
 \\ mp_tac_spec application_preservation_smul_loop [st, env_rc, kv] mp_tac
 \\ impl_tac >- (simp_ [])
 \\ disch_then (qspecl_then [vs, mlvs, 1] mp_tac)
 \\ impl_tac >- (simp_ [])
 \\ strip_tac
 \\ hol_have (∀ (start : Nat), evaluate { st with clock := start + (ck + (2 + 3)) } mlenv [App Opapp [App Opapp [App Opapp [(Ident («namespace».Short (implode (lit "app")))), Ident («namespace».Short k)], Ident («namespace».Short t)], cons_list (MAP (Ident ∘ «namespace».Short) ts)]] = evaluate { st with clock := start } env2 [body2]) by_ (exact application_preservation_chain st mlenv _ env2 _ _ body2 _ ck (by assumption) (by assumption))
 \\ subst_vars
 \\ qpat_x_assum (application_preservation_smul_res aaa bbb ccc ddd) mp_tac
 \\ rewrite_tac [application_preservation_smul_res]
 \\ strip_tac
 \\ subst_vars
 \\ simp_ []
 >- (drule application_preservation_val
   \\ disch_then (qspecl_then [env2, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit m)]), (val.SNum m), (Con (some («namespace».Short (implode (lit "SNum")))) [(Ident («namespace».Short (implode (lit "n"))))]), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [ml_v_vals_cases, bool_val_rel_cases])
   \\ disch_then irule)
 \\ drule application_preservation_ex
 \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arith-op applied to non-number")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [])
 \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_SMinus {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    application store ks (val.Prim prim.SMinus) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.SMinus) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.SMinus) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ hol_have (store' = store ∧ ks' = ks ∧ e' = scheme_semantics.sminus vs) by_ (simp_all [application])
 \\ mp_tac_spec application_preservation_prim [st, mlenv, t, k, ts, mlvs, (Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [Conv (some (scheme_typestamp (implode (lit "SMinus")))) []]), kv] mp_tac
 \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
 \\ strip_tac
 \\ fs [scheme_env_app_def]
 \\ first_x_assum (qspecl_then [(lit "sminus")] mp_tac)
 \\ disch_then drule
 \\ hol_have (lit "sminus" ≠ lit "fn" ∧ lit "sminus" ≠ lit "k" ∧ lit "sminus" ≠ lit "callcc" ∧ lit "sminus" ≠ lit "app") by_ decide
 \\ impl_tac >- (simp_ [])
 \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_body, application_preservation_lookup_k])
 \\ strip_tac
 \\ hol_have (∃ env_sm : sem_env v, (∀ (start : Nat), evaluate { st with clock := start + 4 } mlenv [App Opapp [App Opapp [App Opapp [(Ident («namespace».Short (implode (lit "app")))), Ident («namespace».Short k)], Ident («namespace».Short t)], cons_list (MAP (Ident ∘ «namespace».Short) ts)]] = evaluate { st with clock := start } { env_sm with v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv env_sm.v) } [application_preservation_sminus]) ∧ sem_env.c env_sm = scheme_cons_env ∧ ∃ env_rc : sem_env v, «namespace».nsLookup (sem_env.v env_sm) («namespace».Short (implode (lit "sadd"))) = some (Recclosure env_rc (application_preservation_sadd_funs application_preservation_sadd) (implode (lit "sadd"))) ∧ sem_env.c env_rc = scheme_cons_env) by_ (unfold application_preservation_sminus application_preservation_sadd_funs application_preservation_sadd; refine ⟨_, by assumption, by assumption, _, by assumption, by assumption⟩)
 \\ Cases_on vs
 >- (hol_have (mlvs = []) by_ (cases mlvs <;> simp_all [HOL.LIST_REL])
   \\ hol_have (e' = e_or_v.Exception (implode (lit "Arity mismatch"))) by_ (simp_all [scheme_semantics.sminus])
   \\ subst_vars
   \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_sminus, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type])
   \\ disch_then irule)
 \\ hol_have (∃ m1 rest, mlvs = m1 :: rest ∧ ml_v_vals h m1 ∧ LIST_REL ml_v_vals t' rest) by_ (cases mlvs <;> simp_all [HOL.LIST_REL])
 \\ rename1 (mlvs = m1 :: rest)
 \\ Cases_on (∃ x0, h = val.SNum x0)
 >- (hol_have (∃ x, h = val.SNum x ∧ m1 = (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)])) by_ (obtain ⟨x, hx⟩ := ‹∃ x0, h = val.SNum x0›; refine ⟨x, hx, application_preservation_snum_val _ _ ?_⟩; subst hx; assumption)
   \\ Cases_on t'
   >- (hol_have (rest = []) by_ (cases rest <;> simp_all [HOL.LIST_REL])
     \\ subst_vars
     \\ hol_have (scheme_semantics.sminus [val.SNum x] = e_or_v.Val (val.SNum (-x))) by_ (simp_all [scheme_semantics.sminus])
     \\ simp_ []
     \\ drule application_preservation_step
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "n")) (Litv (IntLit x)) mlenv.v) }, (App Opapp [(Ident («namespace».Short (implode (lit "k")))), (Con (some («namespace».Short (implode (lit "SNum")))) [App (Arith ast.Sub IntT) [Lit (IntLit 0), (Ident («namespace».Short (implode (lit "n"))))]])])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_sminus, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type])
     \\ strip_tac
     \\ drule application_preservation_val
   \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "n")) (Litv (IntLit x)) mlenv.v) }, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit (-x))]), (val.SNum (-x)), (Con (some («namespace».Short (implode (lit "SNum")))) [App (Arith ast.Sub IntT) [Lit (IntLit 0), (Ident («namespace».Short (implode (lit "n"))))]]), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_sminus, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type, ml_v_vals_cases, bool_val_rel_cases])
   \\ disch_then irule)
   \\ hol_have (∃ r rs, rest = r :: rs) by_ (cases rest <;> simp_all [HOL.LIST_REL])
     \\ rename1 (rest = r :: rs)
     \\ subst_vars
     \\ mp_tac_spec application_preservation_sminus_enter [st, env_sm, env_rc, kv, r, rs, x, application_preservation_sadd] mp_tac
     \\ impl_tac >- (simp_ [])
     \\ strip_tac
     \\ mp_tac_spec application_preservation_sadd_loop [st, env_rc, (semanticPrimitives.Closure { env_sm with v := «namespace».nsBind (implode (lit "n")) (Litv (IntLit x)) («namespace».nsBind (implode (lit "ts'")) (vcons_list (r :: rs)) («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) («namespace».nsBind (implode (lit "ts")) (vcons_list ((Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) :: r :: rs)) («namespace».nsBind (implode (lit "k")) kv env_sm.v)))) } (implode (lit "t")) application_preservation_sminus_k)] mp_tac
     \\ impl_tac >- (simp_ [])
     \\ disch_then (qspecl_then [(h' :: t''), (r :: rs), 0] mp_tac)
     \\ impl_tac >- (simp_ [])
     \\ strip_tac
     \\ hol_have (∀ (start : Nat), evaluate { st with clock := start + (ck + (3 + 4)) } mlenv [App Opapp [App Opapp [App Opapp [(Ident («namespace».Short (implode (lit "app")))), Ident («namespace».Short k)], Ident («namespace».Short t)], cons_list (MAP (Ident ∘ «namespace».Short) ts)]] = evaluate { st with clock := start } env2 [body2]) by_ (exact application_preservation_chain st mlenv _ env2 _ _ body2 _ ck (application_preservation_chain st mlenv _ _ _ _ _ 4 3 (by assumption) (by assumption)) (by assumption))
     \\ qpat_x_assum (application_preservation_sadd_res aaa bbb ccc ddd) mp_tac
     \\ rewrite_tac [application_preservation_sadd_res]
     \\ strip_tac
     >- (hol_have (scheme_semantics.sminus (val.SNum x :: h' :: t'') = e_or_v.Val (val.SNum (x - m))) by_ (simp_all [scheme_semantics.sminus])
       \\ simp_ []
       \\ mp_tac_spec application_preservation_sminus_ret [st, env2, { env_sm with v := «namespace».nsBind (implode (lit "n")) (Litv (IntLit x)) («namespace».nsBind (implode (lit "ts'")) (vcons_list (r :: rs)) («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) («namespace».nsBind (implode (lit "ts")) (vcons_list ((Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) :: r :: rs)) («namespace».nsBind (implode (lit "k")) kv env_sm.v)))) }, m, x] mp_tac
       \\ impl_tac >- (ml_eval [application_preservation_sminus, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type])
       \\ strip_tac
       \\ hol_have (∀ (start : Nat), evaluate { st with clock := start + (1 + (ck + (3 + 4))) } mlenv [App Opapp [App Opapp [App Opapp [(Ident («namespace».Short (implode (lit "app")))), Ident («namespace».Short k)], Ident («namespace».Short t)], cons_list (MAP (Ident ∘ «namespace».Short) ts)]] = evaluate { st with clock := start } { { env_sm with v := «namespace».nsBind (implode (lit "n")) (Litv (IntLit x)) («namespace».nsBind (implode (lit "ts'")) (vcons_list (r :: rs)) («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) («namespace».nsBind (implode (lit "ts")) (vcons_list ((Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) :: r :: rs)) («namespace».nsBind (implode (lit "k")) kv env_sm.v)))) } with v := «namespace».nsBind (implode (lit "m")) (Litv (IntLit m)) («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit m)]) { env_sm with v := «namespace».nsBind (implode (lit "n")) (Litv (IntLit x)) («namespace».nsBind (implode (lit "ts'")) (vcons_list (r :: rs)) («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) («namespace».nsBind (implode (lit "ts")) (vcons_list ((Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) :: r :: rs)) («namespace».nsBind (implode (lit "k")) kv env_sm.v)))) }.v) } [(App Opapp [(Ident («namespace».Short (implode (lit "k")))), (Con (some («namespace».Short (implode (lit "SNum")))) [(App (Arith ast.Sub IntT) [(Ident («namespace».Short (implode (lit "n")))), (Ident («namespace».Short (implode (lit "m"))))])])])]) by_ (exact application_preservation_chain st mlenv _ _ _ _ _ (ck + (3 + 4)) 1 (by assumption) (by subst_vars; assumption))
       \\ drule application_preservation_val
   \\ disch_then (qspecl_then [{ { env_sm with v := «namespace».nsBind (implode (lit "n")) (Litv (IntLit x)) («namespace».nsBind (implode (lit "ts'")) (vcons_list (r :: rs)) («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) («namespace».nsBind (implode (lit "ts")) (vcons_list ((Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) :: r :: rs)) («namespace».nsBind (implode (lit "k")) kv env_sm.v)))) } with v := «namespace».nsBind (implode (lit "m")) (Litv (IntLit m)) («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit m)]) { env_sm with v := «namespace».nsBind (implode (lit "n")) (Litv (IntLit x)) («namespace».nsBind (implode (lit "ts'")) (vcons_list (r :: rs)) («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) («namespace».nsBind (implode (lit "ts")) (vcons_list ((Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)]) :: r :: rs)) («namespace».nsBind (implode (lit "k")) kv env_sm.v)))) }.v) }, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit (x - m))]), (val.SNum (x - m)), (Con (some («namespace».Short (implode (lit "SNum")))) [(App (Arith ast.Sub IntT) [(Ident («namespace».Short (implode (lit "n")))), (Ident («namespace».Short (implode (lit "m"))))])]), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_sminus, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type, ml_v_vals_cases, bool_val_rel_cases])
   \\ disch_then irule)
     \\ hol_have (scheme_semantics.sminus (val.SNum x :: h' :: t'') = e_or_v.Exception (implode (lit "Arith-op applied to non-number"))) by_ (simp_all [scheme_semantics.sminus])
     \\ simp_ []
     \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arith-op applied to non-number")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_sminus, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type])
   \\ disch_then irule)
 \\ hol_have (∃ cons pos args, m1 = Conv (some (TypeStamp cons 4 pos)) args ∧ (0 = pos) = False) by_ (qpat_x_assum (ml_v_vals h m1) mp_tac \\ Cases_on h \\ simp_ [Once ml_v_vals_cases] \\ rpt strip_tac \\ gvs [])
 \\ hol_have (scheme_semantics.sminus (h :: t') = e_or_v.Exception (implode (lit "Arith-op applied to non-number"))) by_ (cases h <;> simp_all [scheme_semantics.sminus])
 \\ subst_vars
 \\ simp_ []
 \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arith-op applied to non-number")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_sminus, do_opapp_def, dec_clock_def, scheme_do_app, namespaceProps.nsOptBind_def, semanticPrimitives.do_arith, semanticPrimitives.check_type])
   \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_SEqv_nn {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) (x y : Int) :
    vs = [val.SNum x, val.SNum y] →
    application store ks (val.Prim prim.SEqv) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.SEqv) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.SEqv) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ hol_have (∃ m1 m2, mlvs = [m1, m2] ∧ ml_v_vals (val.SNum x) m1 ∧ ml_v_vals (val.SNum y) m2) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩ <;> simp_all [HOL.LIST_REL])
 \\ hol_have (m1 = (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)])) by_ (exact application_preservation_snum_val _ _ (by assumption))
 \\ hol_have (m2 = (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit y)])) by_ (exact application_preservation_snum_val _ _ (by assumption))
 \\ Cases_on (x = y)
 >- (hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Val (val.SBool True)) by_ (simp_all [application, scheme_semantics.seqv])
     \\ mp_tac_spec application_preservation_body_seqv [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_step
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])]) mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), (Ident («namespace».Short (implode (lit "t"))))])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_seqv, scheme_do_app, semanticPrimitives.do_eq, semanticPrimitives.do_eq_list, semanticPrimitives.ctor_same_type, semanticPrimitives.lit_same_type, semanticPrimitives.Boolv, semanticPrimitives.bool_type_num, mlstring.mlit, do_opapp_def])
     \\ strip_tac
     \\ drule application_preservation_val
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])]) mlenv.v) }, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])]), (val.SBool True), (Ident («namespace».Short (implode (lit "t")))), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_seqv, ml_v_vals_cases, bool_val_rel_cases])
     \\ disch_then irule)
 \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Val (val.SBool False)) by_ (simp_all [application, scheme_semantics.seqv])
     \\ mp_tac_spec application_preservation_body_seqv [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_step
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), (Ident («namespace».Short (implode (lit "t"))))])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_seqv, scheme_do_app, semanticPrimitives.do_eq, semanticPrimitives.do_eq_list, semanticPrimitives.ctor_same_type, semanticPrimitives.lit_same_type, semanticPrimitives.Boolv, semanticPrimitives.bool_type_num, mlstring.mlit, do_opapp_def])
     \\ strip_tac
     \\ drule application_preservation_val
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]), (val.SBool False), (Ident («namespace».Short (implode (lit "t")))), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_seqv, ml_v_vals_cases, bool_val_rel_cases])
     \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_SEqv_nx {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) (x : Int) (h' : val) :
    vs = [val.SNum x, h'] → (∀ y, h' ≠ val.SNum y) →
    application store ks (val.Prim prim.SEqv) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.SEqv) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.SEqv) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ hol_have (∃ m1 m2, mlvs = [m1, m2] ∧ ml_v_vals (val.SNum x) m1 ∧ ml_v_vals h' m2) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩ <;> simp_all [HOL.LIST_REL])
 \\ hol_have (m1 = (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit x)])) by_ (exact application_preservation_snum_val _ _ (by assumption))
 \\ hol_have (∃ cons pos args, m2 = Conv (some (TypeStamp cons 4 pos)) args ∧ (0 = pos) = False) by_ (qpat_x_assum (ml_v_vals h' m2) mp_tac \\ Cases_on h' \\ simp_ [Once ml_v_vals_cases] \\ rpt strip_tac \\ gvs [])
 \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Val (val.SBool False)) by_ (simp_all [application, scheme_semantics.seqv])
     \\ mp_tac_spec application_preservation_body_seqv [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_step
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), (Ident («namespace».Short (implode (lit "t"))))])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_seqv, scheme_do_app, semanticPrimitives.do_eq, semanticPrimitives.do_eq_list, semanticPrimitives.ctor_same_type, semanticPrimitives.lit_same_type, semanticPrimitives.Boolv, semanticPrimitives.bool_type_num, mlstring.mlit, do_opapp_def])
     \\ strip_tac
     \\ drule application_preservation_val
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]), (val.SBool False), (Ident («namespace».Short (implode (lit "t")))), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_seqv, ml_v_vals_cases, bool_val_rel_cases])
     \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_SEqv_bb {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) (b c : Prop) :
    vs = [val.SBool b, val.SBool c] →
    application store ks (val.Prim prim.SEqv) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.SEqv) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.SEqv) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ hol_have (∃ m1 m2, mlvs = [m1, m2] ∧ ml_v_vals (val.SBool b) m1 ∧ ml_v_vals (val.SBool c) m2) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩ <;> simp_all [HOL.LIST_REL])
 \\ hol_have ((b → m1 = (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])])) ∧ (¬b → m1 = (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]))) by_ (rcases application_preservation_sbool_val _ _ (by assumption : ml_v_vals (val.SBool b) m1) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
 \\ hol_have ((c → m2 = (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])])) ∧ (¬c → m2 = (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]))) by_ (rcases application_preservation_sbool_val _ _ (by assumption : ml_v_vals (val.SBool c) m2) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
 \\ Cases_on b
 >- (Cases_on c
   >- (hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Val (val.SBool True)) by_ (simp_all [application, scheme_semantics.seqv])
     \\ mp_tac_spec application_preservation_body_seqv [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_step
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])]) mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), (Ident («namespace».Short (implode (lit "t"))))])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_seqv, scheme_do_app, semanticPrimitives.do_eq, semanticPrimitives.do_eq_list, semanticPrimitives.ctor_same_type, semanticPrimitives.lit_same_type, semanticPrimitives.Boolv, semanticPrimitives.bool_type_num, mlstring.mlit, do_opapp_def])
     \\ strip_tac
     \\ drule application_preservation_val
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])]) mlenv.v) }, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])]), (val.SBool True), (Ident («namespace».Short (implode (lit "t")))), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_seqv, ml_v_vals_cases, bool_val_rel_cases])
     \\ disch_then irule)
   \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Val (val.SBool False)) by_ (simp_all [application, scheme_semantics.seqv])
     \\ mp_tac_spec application_preservation_body_seqv [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_step
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), (Ident («namespace».Short (implode (lit "t"))))])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_seqv, scheme_do_app, semanticPrimitives.do_eq, semanticPrimitives.do_eq_list, semanticPrimitives.ctor_same_type, semanticPrimitives.lit_same_type, semanticPrimitives.Boolv, semanticPrimitives.bool_type_num, mlstring.mlit, do_opapp_def])
     \\ strip_tac
     \\ drule application_preservation_val
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]), (val.SBool False), (Ident («namespace».Short (implode (lit "t")))), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_seqv, ml_v_vals_cases, bool_val_rel_cases])
     \\ disch_then irule)
 \\ Cases_on c
 >- (hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Val (val.SBool False)) by_ (simp_all [application, scheme_semantics.seqv])
     \\ mp_tac_spec application_preservation_body_seqv [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_step
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), (Ident («namespace».Short (implode (lit "t"))))])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_seqv, scheme_do_app, semanticPrimitives.do_eq, semanticPrimitives.do_eq_list, semanticPrimitives.ctor_same_type, semanticPrimitives.lit_same_type, semanticPrimitives.Boolv, semanticPrimitives.bool_type_num, mlstring.mlit, do_opapp_def])
     \\ strip_tac
     \\ drule application_preservation_val
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]), (val.SBool False), (Ident («namespace».Short (implode (lit "t")))), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_seqv, ml_v_vals_cases, bool_val_rel_cases])
     \\ disch_then irule)
 \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Val (val.SBool True)) by_ (simp_all [application, scheme_semantics.seqv])
     \\ mp_tac_spec application_preservation_body_seqv [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_step
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])]) mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), (Ident («namespace».Short (implode (lit "t"))))])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_seqv, scheme_do_app, semanticPrimitives.do_eq, semanticPrimitives.do_eq_list, semanticPrimitives.ctor_same_type, semanticPrimitives.lit_same_type, semanticPrimitives.Boolv, semanticPrimitives.bool_type_num, mlstring.mlit, do_opapp_def])
     \\ strip_tac
     \\ drule application_preservation_val
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])]) mlenv.v) }, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])]), (val.SBool True), (Ident («namespace».Short (implode (lit "t")))), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_seqv, ml_v_vals_cases, bool_val_rel_cases])
     \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_SEqv_bx {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) (b : Prop) (h' : val) :
    vs = [val.SBool b, h'] → (∀ c, h' ≠ val.SBool c) →
    application store ks (val.Prim prim.SEqv) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.SEqv) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.SEqv) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ hol_have (∃ m1 m2, mlvs = [m1, m2] ∧ ml_v_vals (val.SBool b) m1 ∧ ml_v_vals h' m2) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩ <;> simp_all [HOL.LIST_REL])
 \\ hol_have ((b → m1 = (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])])) ∧ (¬b → m1 = (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]))) by_ (rcases application_preservation_sbool_val _ _ (by assumption : ml_v_vals (val.SBool b) m1) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
 \\ hol_have (∃ cons pos args, m2 = Conv (some (TypeStamp cons 4 pos)) args ∧ (1 = pos) = False) by_ (qpat_x_assum (ml_v_vals h' m2) mp_tac \\ Cases_on h' \\ simp_ [Once ml_v_vals_cases] \\ rpt strip_tac \\ gvs [])
 \\ Cases_on b
 >- (hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Val (val.SBool False)) by_ (simp_all [application, scheme_semantics.seqv])
     \\ mp_tac_spec application_preservation_body_seqv [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_step
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), (Ident («namespace».Short (implode (lit "t"))))])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_seqv, scheme_do_app, semanticPrimitives.do_eq, semanticPrimitives.do_eq_list, semanticPrimitives.ctor_same_type, semanticPrimitives.lit_same_type, semanticPrimitives.Boolv, semanticPrimitives.bool_type_num, mlstring.mlit, do_opapp_def])
     \\ strip_tac
     \\ drule application_preservation_val
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]), (val.SBool False), (Ident («namespace».Short (implode (lit "t")))), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_seqv, ml_v_vals_cases, bool_val_rel_cases])
     \\ disch_then irule)
 \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Val (val.SBool False)) by_ (simp_all [application, scheme_semantics.seqv])
     \\ mp_tac_spec application_preservation_body_seqv [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_step
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), (Ident («namespace».Short (implode (lit "t"))))])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_seqv, scheme_do_app, semanticPrimitives.do_eq, semanticPrimitives.do_eq_list, semanticPrimitives.ctor_same_type, semanticPrimitives.lit_same_type, semanticPrimitives.Boolv, semanticPrimitives.bool_type_num, mlstring.mlit, do_opapp_def])
     \\ strip_tac
     \\ drule application_preservation_val
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]), (val.SBool False), (Ident («namespace».Short (implode (lit "t")))), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_seqv, ml_v_vals_cases, bool_val_rel_cases])
     \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_SEqv_oo {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) (h h' : val) :
    vs = [h, h'] → (∀ x, h ≠ val.SNum x) → (∀ b, h ≠ val.SBool b) →
    application store ks (val.Prim prim.SEqv) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.SEqv) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.SEqv) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ hol_have (∃ m1 m2, mlvs = [m1, m2] ∧ ml_v_vals h m1 ∧ ml_v_vals h' m2) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩ <;> simp_all [HOL.LIST_REL])
 \\ hol_have (∃ cons pos args, m1 = Conv (some (TypeStamp cons 4 pos)) args ∧ (0 = pos) = False ∧ (1 = pos) = False) by_ (qpat_x_assum (ml_v_vals h m1) mp_tac \\ Cases_on h \\ simp_ [Once ml_v_vals_cases] \\ rpt strip_tac \\ gvs [])
 \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Val (val.SBool False)) by_ (simp_all [application, scheme_semantics.seqv])
     \\ mp_tac_spec application_preservation_body_seqv [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_step
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), (Ident («namespace».Short (implode (lit "t"))))])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_seqv, scheme_do_app, semanticPrimitives.do_eq, semanticPrimitives.do_eq_list, semanticPrimitives.ctor_same_type, semanticPrimitives.lit_same_type, semanticPrimitives.Boolv, semanticPrimitives.bool_type_num, mlstring.mlit, do_opapp_def])
     \\ strip_tac
     \\ drule application_preservation_val
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]) mlenv.v) }, (implode (lit "k")), kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]), (val.SBool False), (Ident («namespace».Short (implode (lit "t")))), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_seqv, ml_v_vals_cases, bool_val_rel_cases])
     \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_SEqv {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    application store ks (val.Prim prim.SEqv) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.SEqv) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.SEqv) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ Cases_on vs
 >- (fs [Once ml_v_vals_cases, prim_val_rel_cases]
   \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
   \\ hol_have (mlvs = []) by_ (cases mlvs <;> simp_all [HOL.LIST_REL])
   \\ hol_have (ts = []) by_ (cases ts <;> simp_all [HOL.LIST_REL])
   \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Exception (implode (lit "Arity mismatch"))) by_ (simp_all [application, scheme_semantics.seqv])
   \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_seqv [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_seqv])
   \\ disch_then irule)
 \\ Cases_on t'
 >- (fs [Once ml_v_vals_cases, prim_val_rel_cases]
   \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
   \\ hol_have (∃ a, mlvs = [a]) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp_all [HOL.LIST_REL])
   \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Exception (implode (lit "Arity mismatch"))) by_ (simp_all [application, scheme_semantics.seqv])
   \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_seqv [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_seqv])
   \\ disch_then irule)
 \\ Cases_on t''
 >- (Cases_on (∃ x, h = val.SNum x)
   >- (Cases_on (∃ y, h' = val.SNum y)
     >- (match_mp_tac application_preservation_SEqv_nn \\ metis_tac [])
     \\ match_mp_tac application_preservation_SEqv_nx \\ metis_tac [])
   \\ Cases_on (∃ b, h = val.SBool b)
   >- (Cases_on (∃ c, h' = val.SBool c)
     >- (match_mp_tac application_preservation_SEqv_bb \\ metis_tac [])
     \\ match_mp_tac application_preservation_SEqv_bx \\ metis_tac [])
   \\ match_mp_tac application_preservation_SEqv_oo \\ metis_tac [])
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ hol_have (∃ a b c d, mlvs = a :: b :: c :: d) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩ <;> simp_all [HOL.LIST_REL])
 \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Exception (implode (lit "Arity mismatch"))) by_ (simp_all [application, scheme_semantics.seqv])
 \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
 \\ rewrite_tac [application_def, Prod.mk.injEq]
 \\ rpt strip_tac
 \\ mp_tac_spec application_preservation_body_seqv [st, mlenv, t, k, ts, mlvs, kv] mp_tac
 \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
 \\ strip_tac
 \\ subst_vars
 \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_seqv])
   \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_CallCC {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    application store ks (val.Prim prim.CallCC) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.CallCC) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.CallCC) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ Cases_on vs
 >- (hol_have (mlvs = []) by_ (qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [HOL.LIST_REL])
   \\ hol_have (ts = []) by_ (cases ts <;> simp_all [HOL.LIST_REL])
   \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Exception (implode (lit "Arity mismatch"))) by_ (simp_all [application])
   \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_callcc [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_callcc])
   \\ disch_then irule)
 \\ Cases_on t'
 >- (hol_have (∃ m, mlvs = [m] ∧ ml_v_vals h m) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp_all [HOL.LIST_REL])
   \\ hol_have (store' = store ∧ ks' = (FEMPTY, cont.ApplyK (some (h, [])) []) :: ks ∧ e' = e_or_v.Val (val.Throw ks)) by_ (simp_all [application])
   \\ mp_tac_spec application_preservation_body_callcc [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
   \\ strip_tac
   \\ hol_have (scheme_env_app env_app) by_ (exact ‹∀ e0 : sem_env v, e0 = env_app → scheme_env_app e0› env_app rfl)
   \\ subst_vars
   \\ hol_have (scheme_env { env_app with v := «namespace».nsBind (implode (lit "t")) m («namespace».nsBind (implode (lit "ts")) (Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []) («namespace».nsBind (implode (lit "ts")) (vcons_list [m]) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v)))) }) by_ (refine application_preservation_scheme_env env_app _ ⟨by assumption, by assumption, ?_, ?_, ?_⟩ <;> simp [namespaceProps.Aux.nsLookup_nsBind_eq, semanticPrimitives.build_rec_env, application_preservation_funs, mlstring.mlstring.implode.injEq, show lit "callcc" ≠ lit "t" by decide, show lit "callcc" ≠ lit "ts" by decide, show lit "callcc" ≠ lit "k" by decide, show lit "app" ≠ lit "t" by decide, show lit "app" ≠ lit "ts" by decide, show lit "app" ≠ lit "k" by decide, show lit "allocate_list" ≠ lit "t" by decide, show lit "allocate_list" ≠ lit "ts" by decide, show lit "allocate_list" ≠ lit "k" by decide, show lit "allocate_list" ≠ lit "app" by decide, show lit "allocate_list" ≠ lit "callcc" by decide, show lit "app" ≠ lit "callcc" by decide])
   \\ hol_have (cont_rel ((FEMPTY, cont.ApplyK (some (h, [])) []) :: ks) (semanticPrimitives.Closure { env_app with v := «namespace».nsBind (implode (lit "t")) m («namespace».nsBind (implode (lit "ts")) (Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []) («namespace».nsBind (implode (lit "ts")) (vcons_list [m]) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v)))) } (implode (lit "t0")) (App Opapp [App Opapp [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short (implode (lit "k")))], Ident («namespace».Short (implode (lit "t")))], Con (some («namespace».Short (implode (lit "::")))) [Ident («namespace».Short (implode (lit "t0"))), Con (some («namespace».Short (implode (lit "[]")))) []]]))) by_ (refine application_preservation_cont ks kv m h _ (by assumption) (by assumption) ?_ ?_ (by assumption) <;> simp [namespaceProps.Aux.nsLookup_nsBind_eq, mlstring.mlstring.implode.injEq, show lit "k" ≠ lit "t" by decide, show lit "k" ≠ lit "ts" by decide])
   \\ drule application_preservation_step
   \\ disch_then (qspecl_then [{ env_app with v := «namespace».nsBind (implode (lit "k'")) (semanticPrimitives.Closure { env_app with v := «namespace».nsBind (implode (lit "t")) m («namespace».nsBind (implode (lit "ts")) (Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []) («namespace».nsBind (implode (lit "ts")) (vcons_list [m]) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v)))) } (implode (lit "t0")) (App Opapp [App Opapp [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short (implode (lit "k")))], Ident («namespace».Short (implode (lit "t")))], Con (some («namespace».Short (implode (lit "::")))) [Ident («namespace».Short (implode (lit "t0"))), Con (some («namespace».Short (implode (lit "[]")))) []]])) («namespace».nsBind (implode (lit "t")) m («namespace».nsBind (implode (lit "ts")) (Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []) («namespace».nsBind (implode (lit "ts")) (vcons_list [m]) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v))))) }, (App Opapp [Ident («namespace».Short (implode (lit "k'"))), (Con (some («namespace».Short (implode (lit "Throw")))) [Ident («namespace».Short (implode (lit "k")))])])] mp_tac)
   \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_callcc, do_opapp_def, namespaceProps.nsOptBind_def, vcons_list_def])
   \\ strip_tac
   \\ drule application_preservation_val
   \\ disch_then (qspecl_then [{ env_app with v := «namespace».nsBind (implode (lit "k'")) (semanticPrimitives.Closure { env_app with v := «namespace».nsBind (implode (lit "t")) m («namespace».nsBind (implode (lit "ts")) (Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []) («namespace».nsBind (implode (lit "ts")) (vcons_list [m]) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v)))) } (implode (lit "t0")) (App Opapp [App Opapp [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short (implode (lit "k")))], Ident («namespace».Short (implode (lit "t")))], Con (some («namespace».Short (implode (lit "::")))) [Ident («namespace».Short (implode (lit "t0"))), Con (some («namespace».Short (implode (lit "[]")))) []]])) («namespace».nsBind (implode (lit "t")) m («namespace».nsBind (implode (lit "ts")) (Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []) («namespace».nsBind (implode (lit "ts")) (vcons_list [m]) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v))))) }, (implode (lit "k'")), (semanticPrimitives.Closure { env_app with v := «namespace».nsBind (implode (lit "t")) m («namespace».nsBind (implode (lit "ts")) (Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []) («namespace».nsBind (implode (lit "ts")) (vcons_list [m]) («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v)))) } (implode (lit "t0")) (App Opapp [App Opapp [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short (implode (lit "k")))], Ident («namespace».Short (implode (lit "t")))], Con (some («namespace».Short (implode (lit "::")))) [Ident («namespace».Short (implode (lit "t0"))), Con (some («namespace».Short (implode (lit "[]")))) []]])), (Conv (some (scheme_typestamp (implode (lit "Throw")))) [kv]), (val.Throw ks), (Con (some («namespace».Short (implode (lit "Throw")))) [Ident («namespace».Short (implode (lit "k")))]), ((FEMPTY, cont.ApplyK (some (h, [])) []) :: ks), store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_callcc, ml_v_vals_cases, bool_val_rel_cases])
   \\ disch_then irule)
 \\ hol_have (∃ a b c, mlvs = a :: b :: c) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp_all [HOL.LIST_REL])
 \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Exception (implode (lit "Arity mismatch"))) by_ (simp_all [application])
 \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
 \\ rewrite_tac [application_def, Prod.mk.injEq]
 \\ rpt strip_tac
 \\ mp_tac_spec application_preservation_body_callcc [st, mlenv, t, k, ts, mlvs, kv] mp_tac
 \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
 \\ strip_tac
 \\ subst_vars
 \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_callcc])
   \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_Cons {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    application store ks (val.Prim prim.Cons) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.Cons) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.Cons) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ Cases_on vs
 >- (hol_have (mlvs = []) by_ (qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [HOL.LIST_REL])
   \\ hol_have (ts = []) by_ (cases ts <;> simp_all [HOL.LIST_REL])
   \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Exception (implode (lit "Arity mismatch"))) by_ (simp_all [application])
   \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_cons [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_cons])
   \\ disch_then irule)
 \\ Cases_on t'
 >- (hol_have (∃ a, mlvs = [a]) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp_all [HOL.LIST_REL])
   \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Exception (implode (lit "Arity mismatch"))) by_ (simp_all [application])
   \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_cons [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_cons])
   \\ disch_then irule)
 \\ Cases_on t''
 >- (hol_have (∃ m1 m2, mlvs = [m1, m2] ∧ ml_v_vals h m1 ∧ ml_v_vals h' m2) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩ <;> simp_all [HOL.LIST_REL])
     \\ hol_have (ks' = ks ∧ store' = store ++ [store_entry.Pair (h, h')] ∧ e' = e_or_v.Val (val.PairP (LENGTH store))) by_ (simp_all [application, scheme_semantics.fresh_loc, Hol4Facts.SNOC_APPEND])
     \\ mp_tac_spec application_preservation_snoc [store, state.refs st, h, h', m1, m2] mp_tac
     \\ impl_tac >- (simp_ [])
     \\ impl_tac >- (simp_ [])
     \\ impl_tac >- (simp_ [])
     \\ strip_tac
     \\ mp_tac_spec application_preservation_body_cons [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_step2
     \\ disch_then (qspecl_then [{ st with refs := state.refs st ++ [semanticPrimitives.Varray [m1, m2]] }, { mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (TypeStamp (implode (lit "PairP")) 4 4)) [Loc True (List.length (state.refs st))]) mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), (Ident («namespace».Short (implode (lit "t"))))])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_cons, scheme_do_app, semanticPrimitives.store_alloc, do_opapp_def, namespaceProps.nsOptBind_def])
     \\ strip_tac
     \\ drule application_preservation_val
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) (Conv (some (TypeStamp (implode (lit "PairP")) 4 4)) [Loc True (List.length (state.refs st))]) mlenv.v) }, (implode (lit "k")), kv, (Conv (some (TypeStamp (implode (lit "PairP")) 4 4)) [Loc True (List.length (state.refs st))]), (val.PairP (LENGTH store)), (Ident («namespace».Short (implode (lit "t")))), ks', (store ++ [store_entry.Pair (h, h')])] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_cons, ml_v_vals_cases, bool_val_rel_cases])
     \\ disch_then irule)
 \\ hol_have (∃ a b c d, mlvs = a :: b :: c :: d) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩ <;> simp_all [HOL.LIST_REL])
 \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Exception (implode (lit "Arity mismatch"))) by_ (simp_all [application])
 \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
 \\ rewrite_tac [application_def, Prod.mk.injEq]
 \\ rpt strip_tac
 \\ mp_tac_spec application_preservation_body_cons [st, mlenv, t, k, ts, mlvs, kv] mp_tac
 \\ impl_tac >- (subst_vars \\ simp_ [scheme_typestamp_eq])
 \\ strip_tac
 \\ subst_vars
 \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_cons])
   \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_Car {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    application store ks (val.Prim prim.Car) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.Car) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.Car) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ Cases_on vs
 >- (hol_have (mlvs = []) by_ (qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [])
    \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_car [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (simp_ [])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_car])
   \\ disch_then irule)
 \\ Cases_on t'
 >- (Cases_on (∃ l, h = val.PairP l)
   >- (hol_have (∃ j, mlvs = [Conv (some (TypeStamp (implode (lit "PairP")) 4 4)) [Loc True j]] ∧ valid_val store (val.PairP j) ∧ h = val.PairP j) by_ (rcases h' with ⟨l, rfl⟩ \\ qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [Once ml_v_vals_cases] \\ rpt strip_tac \\ gvs [HOL.EVERY])
     \\ mp_tac_spec application_preservation_pair [store, state.refs st, j] mp_tac
     \\ impl_tac >- (simp_ [])
     \\ impl_tac >- (simp_ [])
     \\ strip_tac
     \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Val v1) by_ (simp_all [application])
     \\ mp_tac_spec application_preservation_body_car [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (simp_ [])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_step
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) mlv1 mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), Ident («namespace».Short (implode (lit "t")))])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_car, scheme_do_app, namespaceProps.nsOptBind_def, do_opapp_def, HOL.EL, application_preservation_num, ast.I, semanticPrimitives.LENGTH])
     \\ strip_tac
     \\ drule application_preservation_val
   \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) mlv1 mlenv.v) }, (implode (lit "k")), kv, mlv1, v1, (Ident («namespace».Short (implode (lit "t")))), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_car, ml_v_vals_cases, bool_val_rel_cases])
   \\ disch_then irule)
   \\ hol_have (∃ cons pos args, mlvs = [Conv (some (TypeStamp cons 4 pos)) args] ∧ (4 = pos) = False) by_ (qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [] \\ Cases_on h \\ simp_ [Once ml_v_vals_cases] \\ rpt strip_tac \\ gvs [])
   \\ hol_have (e' = e_or_v.Exception (implode (lit "Can't take car of non-pair"))) by_ (cases h <;> simp_all [application])
   \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_car [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (simp_ [])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Can't take car of non-pair")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_car])
   \\ disch_then irule)
 \\ hol_have (∃ a b c, mlvs = a :: b :: c) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp_all [HOL.LIST_REL])
 \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
 \\ rewrite_tac [application_def, Prod.mk.injEq]
 \\ rpt strip_tac
 \\ mp_tac_spec application_preservation_body_car [st, mlenv, t, k, ts, mlvs, kv] mp_tac
 \\ impl_tac >- (simp_ [])
 \\ strip_tac
 \\ subst_vars
 \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_car])
   \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_Cdr {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    application store ks (val.Prim prim.Cdr) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.Cdr) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.Cdr) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ Cases_on vs
 >- (hol_have (mlvs = []) by_ (qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [])
    \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_cdr [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (simp_ [])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_cdr])
   \\ disch_then irule)
 \\ Cases_on t'
 >- (Cases_on (∃ l, h = val.PairP l)
   >- (hol_have (∃ j, mlvs = [Conv (some (TypeStamp (implode (lit "PairP")) 4 4)) [Loc True j]] ∧ valid_val store (val.PairP j) ∧ h = val.PairP j) by_ (rcases h' with ⟨l, rfl⟩ \\ qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [Once ml_v_vals_cases] \\ rpt strip_tac \\ gvs [HOL.EVERY])
     \\ mp_tac_spec application_preservation_pair [store, state.refs st, j] mp_tac
     \\ impl_tac >- (simp_ [])
     \\ impl_tac >- (simp_ [])
     \\ strip_tac
     \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Val v2) by_ (simp_all [application])
     \\ mp_tac_spec application_preservation_body_cdr [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (simp_ [])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_step
     \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) mlv2 mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), Ident («namespace».Short (implode (lit "t")))])] mp_tac)
     \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_cdr, scheme_do_app, namespaceProps.nsOptBind_def, do_opapp_def, HOL.EL, application_preservation_num, ast.I, semanticPrimitives.LENGTH])
     \\ strip_tac
     \\ drule application_preservation_val
   \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) kv («namespace».nsBind (implode (lit "t")) mlv2 mlenv.v) }, (implode (lit "k")), kv, mlv2, v2, (Ident («namespace».Short (implode (lit "t")))), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_cdr, ml_v_vals_cases, bool_val_rel_cases])
   \\ disch_then irule)
   \\ hol_have (∃ cons pos args, mlvs = [Conv (some (TypeStamp cons 4 pos)) args] ∧ (4 = pos) = False) by_ (qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [] \\ Cases_on h \\ simp_ [Once ml_v_vals_cases] \\ rpt strip_tac \\ gvs [])
   \\ hol_have (e' = e_or_v.Exception (implode (lit "Can't take cdr of non-pair"))) by_ (cases h <;> simp_all [application])
   \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_cdr [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (simp_ [])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Can't take cdr of non-pair")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_cdr])
   \\ disch_then irule)
 \\ hol_have (∃ a b c, mlvs = a :: b :: c) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp_all [HOL.LIST_REL])
 \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
 \\ rewrite_tac [application_def, Prod.mk.injEq]
 \\ rpt strip_tac
 \\ mp_tac_spec application_preservation_body_cdr [st, mlenv, t, k, ts, mlvs, kv] mp_tac
 \\ impl_tac >- (simp_ [])
 \\ strip_tac
 \\ subst_vars
 \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_cdr])
   \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_IsNull {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    application store ks (val.Prim prim.IsNull) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.IsNull) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.IsNull) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ Cases_on vs
 >- (hol_have (mlvs = []) by_ (qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [])
    \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_isnull [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (simp_ [])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_isnull])
   \\ disch_then irule)
 \\ Cases_on t'
 >- (Cases_on (h = val.Null)
   >- (hol_have (mlvs = [Conv (some (TypeStamp (implode (lit "Null")) 4 3)) []]) by_ (qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [Once ml_v_vals_cases])
     \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
     \\ rewrite_tac [application_def, Prod.mk.injEq]
     \\ rpt strip_tac
     \\ mp_tac_spec application_preservation_body_isnull [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (simp_ [])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_val
   \\ disch_then (qspecl_then [mlenv, k, kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])]), (val.SBool True), (Con (some («namespace».Short (implode (lit "SBool")))) [(Con (some («namespace».Short (implode (lit "True")))) [])]), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_isnull, ml_v_vals_cases, bool_val_rel_cases])
   \\ disch_then irule)
   \\ hol_have (∃ cons pos args, mlvs = [Conv (some (TypeStamp cons 4 pos)) args] ∧ (3 = pos) = False) by_ (qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [] \\ Cases_on h \\ simp_ [Once ml_v_vals_cases] \\ rpt strip_tac \\ gvs [])
   \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_isnull [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (simp_ [])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_val
   \\ disch_then (qspecl_then [mlenv, k, kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]), (val.SBool False), (Con (some («namespace».Short (implode (lit "SBool")))) [(Con (some («namespace».Short (implode (lit "False")))) [])]), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_isnull, ml_v_vals_cases, bool_val_rel_cases])
   \\ disch_then irule)
 \\ hol_have (∃ a b c, mlvs = a :: b :: c) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp_all [HOL.LIST_REL])
 \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
 \\ rewrite_tac [application_def, Prod.mk.injEq]
 \\ rpt strip_tac
 \\ mp_tac_spec application_preservation_body_isnull [st, mlenv, t, k, ts, mlvs, kv] mp_tac
 \\ impl_tac >- (simp_ [])
 \\ strip_tac
 \\ subst_vars
 \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_isnull])
   \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_IsPair {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    application store ks (val.Prim prim.IsPair) vs = (store', ks', e') ∧
        valid_val store (val.Prim prim.IsPair) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Prim prim.IsPair) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases, prim_val_rel_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ Cases_on vs
 >- (hol_have (mlvs = []) by_ (qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [])
    \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_ispair [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (simp_ [])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_ispair])
   \\ disch_then irule)
 \\ Cases_on t'
 >- (Cases_on (∃ l, h = val.PairP l)
   >- (hol_have (∃ l, mlvs = [Conv (some (TypeStamp (implode (lit "PairP")) 4 4)) [Loc True l]]) by_ (rcases h' with ⟨l, rfl⟩ \\ qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [Once ml_v_vals_cases])
     \\ hol_have (e' = e_or_v.Val (val.SBool True)) by_ (simp_all [application])
     \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
     \\ rewrite_tac [application_def, Prod.mk.injEq]
     \\ rpt strip_tac
     \\ mp_tac_spec application_preservation_body_ispair [st, mlenv, t, k, ts, mlvs, kv] mp_tac
     \\ impl_tac >- (simp_ [])
     \\ strip_tac
     \\ subst_vars
     \\ drule application_preservation_val
   \\ disch_then (qspecl_then [mlenv, k, kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "True")))) [])]), (val.SBool True), (Con (some («namespace».Short (implode (lit "SBool")))) [(Con (some («namespace».Short (implode (lit "True")))) [])]), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_ispair, ml_v_vals_cases, bool_val_rel_cases])
   \\ disch_then irule)
   \\ hol_have (∃ cons pos args, mlvs = [Conv (some (TypeStamp cons 4 pos)) args] ∧ (4 = pos) = False) by_ (qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [] \\ Cases_on h \\ simp_ [Once ml_v_vals_cases] \\ rpt strip_tac \\ gvs [])
   \\ hol_have (e' = e_or_v.Val (val.SBool False)) by_ (cases h <;> simp_all [application])
   \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_ispair [st, mlenv, t, k, ts, mlvs, kv] mp_tac
   \\ impl_tac >- (simp_ [])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_val
   \\ disch_then (qspecl_then [mlenv, k, kv, (Conv (some (scheme_typestamp (implode (lit "SBool")))) [(Conv (some (scheme_typestamp (implode (lit "False")))) [])]), (val.SBool False), (Con (some («namespace».Short (implode (lit "SBool")))) [(Con (some («namespace».Short (implode (lit "False")))) [])]), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_ispair, ml_v_vals_cases, bool_val_rel_cases])
   \\ disch_then irule)
 \\ hol_have (∃ a b c, mlvs = a :: b :: c) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp_all [HOL.LIST_REL])
 \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
 \\ rewrite_tac [application_def, Prod.mk.injEq]
 \\ rpt strip_tac
 \\ mp_tac_spec application_preservation_body_ispair [st, mlenv, t, k, ts, mlvs, kv] mp_tac
 \\ impl_tac >- (simp_ [])
 \\ strip_tac
 \\ subst_vars
 \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_ispair])
   \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_nil0 {ffi : Type} [Nonempty ffi] (s : state ffi) (env : sem_env v) (ce : ast.exp) :
    sem_env.c env = scheme_cons_env ∧ «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "ts"))) = some (vcons_list []) →
    evaluate s env [(Mat (Ident («namespace».Short (implode (lit "ts")))) [(Pcon (some («namespace».Short (implode (lit "[]")))) [], ce), (Pany, (Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Wrong number of arguments")))]))])] = evaluate s env [ce] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ ml_eval [namespaceProps.nsOptBind_def, scheme_do_app, semanticPrimitives.store_alloc]
  \\ hol_have ({ v := env.v, c := scheme_cons_env } = env) by_ (cases env; simp_all)
  \\ simp_ [])

/- HOL4: helper -/
theorem application_preservation_nil1 {ffi : Type} [Nonempty ffi] (s : state ffi) (env : sem_env v) (ce : ast.exp) (m : v) (ms : List v) :
    sem_env.c env = scheme_cons_env ∧ «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "ts"))) = some (vcons_list (m :: ms)) →
    evaluate s env [(Mat (Ident («namespace».Short (implode (lit "ts")))) [(Pcon (some («namespace».Short (implode (lit "[]")))) [], ce), (Pany, (Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Wrong number of arguments")))]))])] = evaluate s env [(Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Wrong number of arguments")))])] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ ml_eval [namespaceProps.nsOptBind_def, scheme_do_app, semanticPrimitives.store_alloc])

/- HOL4: helper -/
theorem application_preservation_cons0 {ffi : Type} [Nonempty ffi] (s : state ffi) (env : sem_env v) (inner : ast.exp) :
    sem_env.c env = scheme_cons_env ∧ «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "ts"))) = some (vcons_list []) →
    evaluate s env [(Mat (Ident («namespace».Short (implode (lit "ts")))) [(Pcon (some («namespace».Short (implode (lit "[]")))) [], (Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Wrong number of arguments")))])), (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))], inner)])] = evaluate s env [(Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Wrong number of arguments")))])] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ ml_eval [namespaceProps.nsOptBind_def, scheme_do_app, semanticPrimitives.store_alloc])

/- HOL4: helper -/
theorem application_preservation_cons1 {ffi : Type} [Nonempty ffi] (s : state ffi) (env : sem_env v) (inner : ast.exp) (m : v) (ms : List v) :
    sem_env.c env = scheme_cons_env ∧ «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "ts"))) = some (vcons_list (m :: ms)) →
    evaluate s env [(Mat (Ident («namespace».Short (implode (lit "ts")))) [(Pcon (some («namespace».Short (implode (lit "[]")))) [], (Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Wrong number of arguments")))])), (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))], inner)])] = evaluate s { env with v := «namespace».nsBind (implode (lit "ts")) (vcons_list ms) («namespace».nsBind (implode (lit "t")) m env.v) } [inner] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ ml_eval [namespaceProps.nsOptBind_def, scheme_do_app, semanticPrimitives.store_alloc])

/- HOL4: helper -/
theorem application_preservation_letref {ffi : Type} [Nonempty ffi] (s s1 : state ffi) (env : sem_env v) (e body : ast.exp) (n : mlstring) (x : v) :
    sem_env.c env = scheme_cons_env ∧ evaluate s env [e] = (s1, Rval [x]) →
    evaluate s env [Let (some n) (App ast.Opref [Con (some («namespace».Short (implode (lit "Some")))) [e]]) body] =
      evaluate { s1 with refs := state.refs s1 ++ [semanticPrimitives.Refv (Conv (some (scheme_typestamp (implode (lit "Some")))) [x])] } { env with v := «namespace».nsBind n (Loc True (List.length (state.refs s1))) env.v } [body] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ ml_eval [namespaceProps.nsOptBind_def, scheme_do_app, semanticPrimitives.store_alloc])

/- HOL4: helper -/
theorem application_preservation_var (x : mlstring) :
    strcat (implode (lit "var")) x ≠ implode (lit "ts") ∧ strcat (implode (lit "var")) x ≠ implode (lit "t") ∧
      strcat (implode (lit "var")) x ≠ implode (lit "k") ∧ ¬MEM (strcat (implode (lit "var")) x) scheme_runtime_funs := by
  obtain ⟨s⟩ := x
  have key : ∀ n : HOL.string, n.head? ≠ (lit "var").head? → strcat (implode (lit "var")) (mlstring.mlstring.implode s) ≠ implode n := by
    intro n hn h
    rw [Aux.PD_strcat_implode] at h
    exact hn (by rw [← mlstring.mlstring.implode.inj h]; rfl)
  have hm : ∀ l : List mlstring, (∀ y ∈ l, y ≠ strcat (implode (lit "var")) (mlstring.mlstring.implode s)) → ¬MEM (strcat (implode (lit "var")) (mlstring.mlstring.implode s)) l := by
    intro l
    induction l with
    | nil => simp [MEM]
    | cons a l ih =>
      intro h
      simp [MEM]
      exact ⟨(h a (by simp)).symm, ih (fun y hy => h y (by simp [hy]))⟩
  refine ⟨key _ (by decide), key _ (by decide), key _ (by decide), hm _ ?_⟩
  intro y hy
  simp [scheme_runtime_funs] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (key _ (by decide)).symm

/- HOL4: helper -/
theorem application_preservation_proc_bind {ffi : Type} [Nonempty ffi] (store : List store_entry) (se : fmap mlstring Nat) (st : state ffi) (env : sem_env v) (p : mlstring) (l : Nat) (kv : v) :
    scheme_env env ∧ env_rel se env ∧ «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv ∧ l = List.length store →
      scheme_env { env with v := «namespace».nsBind (strcat (implode (lit "var")) p) (Loc True l) env.v } ∧
        env_rel (FUPDATE se (p, l)) { env with v := «namespace».nsBind (strcat (implode (lit "var")) p) (Loc True l) env.v } ∧
          «namespace».nsLookup («namespace».nsBind (strcat (implode (lit "var")) p) (Loc True l) env.v) («namespace».Short (implode (lit "k"))) = some kv := by
  rintro ⟨h1, h2, h3, rfl⟩
  obtain ⟨_, _, hk, hr⟩ := application_preservation_var p
  refine ⟨?_, env_rel_FUPDATE se env env.v p _ h2, ?_⟩
  · rw [scheme_env_sub env env.v _ _ hr]; exact h1
  · simp [namespaceProps.Aux.nsLookup_nsBind_eq, hk.symm, h3]

/- HOL4: helper -/
theorem application_preservation_proc_loop {ffi : Type} [Nonempty ffi] (e : scheme_ast.exp) (xp : Option mlstring) (store' : List store_entry) (e' : e_or_v) (kv : v) (xs : List mlstring) :
    ∀ (store : List store_entry) (se : fmap mlstring Nat) (vs : List val) (mlvs : List v) (st : state ffi) (env : sem_env v),
      scheme_semantics.parameterize store se xs xp e vs = (store', e') → LIST_REL ml_v_vals vs mlvs → LIST_REL store_entry_rel store (state.refs st) →
      scheme_env env → env_rel se env →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "ts"))) = some (vcons_list mlvs) →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv →
      ∃ ck st' mlenv' var mle',
        (∀ (start : Nat), evaluate { st with clock := start + ck } env [proc_ml xs xp (cps_transform e (implode (lit "k")))] =
          evaluate { st' with clock := start } mlenv' [mle']) ∧
        cps_rel st' e' var mlenv' kv mle' ∧ LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  induction xs with
  | nil =>
    intro store se vs mlvs st env hp hv hs hsc her hts hk
    have hc : sem_env.c env = scheme_cons_env := by rw [scheme_env_def] at hsc; exact hsc.1
    cases xp with
    | none =>
      cases vs with
      | nil =>
        have hm : mlvs = [] := by cases mlvs with
          | nil => rfl
          | cons a b => simp [LIST_REL] at hv
        subst hm
        simp [scheme_semantics.parameterize] at hp
        obtain ⟨rfl, rfl⟩ := hp
        refine ⟨0, st, env, implode (lit "k"), cps_transform e (implode (lit "k")), fun start => ?_, cps_rel.rule2 _ _ _ _ _ _ ⟨hk, hsc, her⟩, hs, rfl⟩
        rw [proc_ml]
        exact application_preservation_nil0 _ env _ ⟨hc, hts⟩
      | cons x vs =>
        cases mlvs with
        | nil => simp [LIST_REL] at hv
        | cons m ms =>
          simp [scheme_semantics.parameterize] at hp
          obtain ⟨rfl, rfl⟩ := hp
          refine ⟨0, st, env, implode (lit "k"), _, fun start => ?_, cps_rel.rule3 _ _ _ _ _ hc, hs, rfl⟩
          rw [proc_ml]
          exact application_preservation_nil1 _ env _ m ms ⟨hc, hts⟩
    | some l =>
      have hsc' := hsc
      rw [scheme_env_def] at hsc'
      obtain ⟨_, _, env_list, hcl, hal⟩ := hsc'
      cases ha : scheme_semantics.allocate_list store vs with
      | mk s1 listv =>
        simp [scheme_semantics.parameterize, ha, scheme_semantics.fresh_loc] at hp
        obtain ⟨rfl, rfl⟩ := hp
        obtain ⟨ck, st1, mltail, hev, hs1, htl, hffi⟩ := allocate_list_ml store s1 st env env_list vs mlvs listv (implode (lit "ts")) (0 : Nat)
          ⟨hc, hcl, by simp [closure_in_env, scheme_basis_list, EVERY, hal], hts, ha, hv, hs, by simp [scheme_runtime_funs, MEM, lit]; try decide⟩
        have hlen : List.length s1 = List.length (state.refs st1) := (by clear hev; hol4 ⟨⟩ (imp_res_tac LIST_REL_LENGTH \\ fs []))
        obtain ⟨b1, b2, b3⟩ := application_preservation_proc_bind s1 se st env l (List.length (state.refs st1)) kv ⟨hsc, her, hk, hlen.symm⟩
        refine ⟨ck, { st1 with refs := state.refs st1 ++ [semanticPrimitives.Refv (Conv (some (scheme_typestamp (implode (lit "Some")))) [mltail])] },
          _, implode (lit "k"), cps_transform e (implode (lit "k")), fun start => ?_, cps_rel.rule2 _ _ _ _ _ _ ⟨b3, b1, hlen ▸ b2⟩, ?_, hffi⟩
        · rw [proc_ml]
          have h := hev start
          rw [Nat.add_comm] at h
          exact application_preservation_letref _ _ env _ _ _ mltail ⟨hc, h⟩
        · rw [Hol4Facts.SNOC_APPEND, Hol4Facts.LIST_REL_APPEND_EQ _ _ _ _ _ hlen]
          exact ⟨hs1, by simp [LIST_REL, store_entry_rel.rule2 _ _ htl]⟩
  | cons p ps ih =>
    intro store se vs mlvs st env hp hv hs hsc her hts hk
    have hc : sem_env.c env = scheme_cons_env := by rw [scheme_env_def] at hsc; exact hsc.1
    cases vs with
    | nil =>
      have hm : mlvs = [] := by cases mlvs with
        | nil => rfl
        | cons a b => simp [LIST_REL] at hv
      subst hm
      simp [scheme_semantics.parameterize] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨0, st, env, implode (lit "k"), _, fun start => ?_, cps_rel.rule3 _ _ _ _ _ hc, hs, rfl⟩
      rw [proc_ml]
      exact application_preservation_cons0 _ env _ ⟨hc, hts⟩
    | cons x vs =>
      cases mlvs with
      | nil => simp [LIST_REL] at hv
      | cons m ms =>
        have hx : ml_v_vals x m := by simp [LIST_REL] at hv; exact hv.1
        have hxs : LIST_REL ml_v_vals vs ms := by simp [LIST_REL] at hv; exact hv.2
        simp [scheme_semantics.parameterize, scheme_semantics.fresh_loc] at hp
        have hlen : List.length store = List.length (state.refs st) := (by hol4 ⟨⟩ (imp_res_tac LIST_REL_LENGTH \\ fs []))
        let env0 : sem_env v := { env with v := «namespace».nsBind (implode (lit "ts")) (vcons_list ms) («namespace».nsBind (implode (lit "t")) m env.v) }
        have hsc0 : scheme_env env0 := by
          show scheme_env { env with v := «namespace».nsBind (implode (lit "ts")) (vcons_list ms) («namespace».nsBind (implode (lit "t")) m env.v) }
          rw [scheme_env_sub env _ _ _ (by simp [scheme_runtime_funs, MEM, lit]; try decide), scheme_env_sub env _ _ _ (by simp [scheme_runtime_funs, MEM, lit]; try decide)]
          exact hsc
        have her0 : env_rel se env0 := by
          show env_rel se { env with v := «namespace».nsBind (implode (lit "ts")) (vcons_list ms) («namespace».nsBind (implode (lit "t")) m env.v) }
          rw [env_rel_non_var se env _ _ _ (fun y h => (application_preservation_var y).1 h.symm),
            env_rel_non_var se env _ _ _ (fun y h => (application_preservation_var y).2.1 h.symm)]
          exact her
        have hk0 : «namespace».nsLookup env0.v («namespace».Short (implode (lit "k"))) = some kv := by
          have n1 : ¬ lit "k" = lit "ts" := by decide
          have n2 : ¬ lit "k" = lit "t" := by decide
          simp [env0, namespaceProps.Aux.nsLookup_nsBind_eq, mlstring.mlstring.implode.injEq, n1, n2, hk]
        obtain ⟨b1, b2, b3⟩ := application_preservation_proc_bind store se st env0 p (List.length (state.refs st)) kv ⟨hsc0, her0, hk0, hlen.symm⟩
        have hts1 : «namespace».nsLookup («namespace».nsBind (strcat (implode (lit "var")) p) (Loc True (List.length (state.refs st))) env0.v) («namespace».Short (implode (lit "ts"))) = some (vcons_list ms) := by
          simp [namespaceProps.Aux.nsLookup_nsBind_eq, (application_preservation_var p).1.symm, env0]
        obtain ⟨ck, st', mlenv', var, mle', hev, hc', hs', hffi⟩ := ih (SNOC (store_entry.Mut (some x)) store) (FUPDATE se (p, List.length (state.refs st))) vs ms
          { st with refs := state.refs st ++ [semanticPrimitives.Refv (Conv (some (scheme_typestamp (implode (lit "Some")))) [m])] }
          { env0 with v := «namespace».nsBind (strcat (implode (lit "var")) p) (Loc True (List.length (state.refs st))) env0.v }
          (hlen ▸ hp) hxs
          (by rw [Hol4Facts.SNOC_APPEND, Hol4Facts.LIST_REL_APPEND_EQ _ _ _ _ _ hlen]
              exact ⟨hs, by simp [LIST_REL, store_entry_rel.rule2 _ _ hx]⟩)
          b1 b2 hts1 b3
        refine ⟨ck, st', mlenv', var, mle', fun start => ?_, hc', hs', hffi⟩
        rw [proc_ml]
        refine (application_preservation_cons1 _ env _ m ms ⟨hc, hts⟩).trans ?_
        refine (application_preservation_letref { st with clock := start + ck } { st with clock := start + ck } env0 _ _ _ m ⟨hc, ?_⟩).trans (hev start)
        simp only [env0]
        hol4 ⟨⟩ (simp_ [evaluate_def, namespaceProps.Aux.nsLookup_nsBind_eq, mlstring.mlstring.implode.injEq])

/- HOL4: helper -/
theorem application_preservation_body_Proc {ffi : Type} [Nonempty ffi] (st : state ffi) (mlenv penv : sem_env v) (t k : mlstring) (ts : List mlstring) (mlvs : List v) (kv : v) (code : ast.exp) :
    scheme_env mlenv ∧
        «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
          «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some (Conv (some (TypeStamp (implode (lit "Proc")) 4 7)) [Closure penv (implode (lit "k")) (Fun (implode (lit "ts")) code)]) ∧
            LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv) ts mlvs →
      ∀ (start : Nat),
          evaluate { st with clock := start + 4 } mlenv
              [App Opapp [App Opapp [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)], Ident («namespace».Short t)], cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
            evaluate { st with clock := start }
              { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv (sem_env.v penv)), c := sem_env.c penv }
              [code] := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec application_preservation_app [st, mlenv, t, k, ts, mlvs, (Conv (some (TypeStamp (implode (lit "Proc")) 4 7)) [Closure penv (implode (lit "k")) (Fun (implode (lit "ts")) code)]), kv] mp_tac
  \\ impl_tac
  >- (simp_ [])
  \\ strip_tac
  \\ first_x_assum (qspecl_then [{ penv with v := «namespace».nsBind (implode (lit "k")) kv penv.v }, (implode (lit "ts")), code, 1] mp_tac)
  \\ impl_tac
  >- (gen_tac
      \\ ml_eval [application_preservation_body, application_preservation_lookup_k, do_opapp_def, dec_clock_def])
  \\ strip_tac
  \\ fs [])

/- HOL4: helper -/
theorem application_preservation_Proc {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (se : fmap mlstring Nat) (xs : List mlstring) (xp : Option mlstring) (e : scheme_ast.exp) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    application store ks (val.Proc se xs xp e) vs = (store', ks', e') ∧
        valid_val store (val.Proc se xs xp e) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Proc se xs xp e) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ hol_have (∃ penv : sem_env v, scheme_env penv ∧ env_rel se penv ∧ mlfn = Conv (some (TypeStamp (implode (lit "Proc")) 4 7)) [Closure penv (implode (lit "k")) (Fun (implode (lit "ts")) (proc_ml xs xp (cps_transform e (implode (lit "k")))))]) by_ (fs [ml_v_vals_cases])
 \\ hol_have (scheme_semantics.parameterize store se xs xp e vs = (store', e') ∧ ks' = ks) by_ (have h := ‹scheme_semantics.application _ _ _ _ = _›; simp [scheme_semantics.application] at h; exact ⟨Prod.ext h.1 h.2.2, h.2.1.symm⟩)
 \\ fs []
 \\ rename1 (scheme_env penv)
 \\ hol_have (¬ lit "k" = lit "ts") by_ decide
 \\ hol_have (scheme_env { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv penv.v), c := penv.c }) by_ (rw [scheme_env_sub penv _ _ _ (by simp [scheme_runtime_funs, MEM, lit]; try decide : ¬MEM (implode (lit "ts")) scheme_runtime_funs), scheme_env_sub penv _ _ _ (by simp [scheme_runtime_funs, MEM, lit]; try decide : ¬MEM (implode (lit "k")) scheme_runtime_funs)]; assumption)
 \\ hol_have (env_rel se { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv penv.v), c := penv.c }) by_ (rw [env_rel_non_var se penv _ _ _ (fun y h => (application_preservation_var y).1 h.symm), env_rel_non_var se penv _ _ _ (fun y h => (application_preservation_var y).2.2.1 h.symm)]; assumption)
 \\ hol_have («namespace».nsLookup (sem_env.v { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv penv.v), c := penv.c }) («namespace».Short (implode (lit "ts"))) = some (vcons_list mlvs)) by_ (simp [namespaceProps.Aux.nsLookup_nsBind_eq])
 \\ hol_have («namespace».nsLookup (sem_env.v { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv penv.v), c := penv.c }) («namespace».Short (implode (lit "k"))) = some kv) by_ (simp [namespaceProps.Aux.nsLookup_nsBind_eq, mlstring.mlstring.implode.injEq, *])
 \\ hol_have (∃ ck st' mlenv' var mle', (∀ start : Nat, evaluate { st with clock := start + ck } { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv penv.v), c := penv.c } [proc_ml xs xp (cps_transform e (implode (lit "k")))] = evaluate { st' with clock := start } mlenv' [mle']) ∧ cps_rel st' e' var mlenv' kv mle' ∧ LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st') by_ (refine application_preservation_proc_loop e xp store' e' kv xs store se vs mlvs st _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> assumption)
 \\ fs []
 \\ rename1 (cps_rel st' e' var mlenv' kv mle')
 \\ qexists_tac (ck + 4)
 \\ qexists_tac (st')
 \\ qexists_tac (mlenv')
 \\ qexists_tac (var)
 \\ qexists_tac (kv)
 \\ qexists_tac (mle')
 \\ fs []
 \\ gen_tac
 \\ hol_have (start + (ck + 4) = (start + ck) + 4) by_ decide_tac
 \\ hol_have (evaluate { st with clock := start + (ck + 4) } mlenv [App Opapp [App Opapp [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)], Ident («namespace».Short t)], cons_list (MAP (Ident ∘ «namespace».Short) ts)]] = evaluate { st with clock := start + ck } { v := «namespace».nsBind (implode (lit "ts")) (vcons_list mlvs) («namespace».nsBind (implode (lit "k")) kv penv.v), c := penv.c } [proc_ml xs xp (cps_transform e (implode (lit "k")))]) by_ (rw [‹start + (ck + 4) = (start + ck) + 4›]; refine application_preservation_body_Proc st mlenv penv t k ts mlvs kv _ ⟨?_, ?_, ?_, ?_⟩ (start + ck) <;> assumption)
 \\ simp_ []))

/- HOL4: helper -/
theorem application_preservation_Throw {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (ks0 : List (fmap mlstring Nat × cont)) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    application store ks (val.Throw ks0) vs = (store', ks', e') ∧
        valid_val store (val.Throw ks0) ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals (val.Throw ks0) mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ fs [Once ml_v_vals_cases]
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ Cases_on vs
 >- (hol_have (mlvs = []) by_ (qpat_x_assum (LIST_REL ml_v_vals bbb ccc) mp_tac \\ Cases_on mlvs \\ simp_ [HOL.LIST_REL])
   \\ hol_have (ts = []) by_ (cases ts <;> simp_all [HOL.LIST_REL])
   \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Exception (implode (lit "Arity mismatch"))) by_ (simp_all [application])
   \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
   \\ rewrite_tac [application_def, Prod.mk.injEq]
   \\ rpt strip_tac
   \\ mp_tac_spec application_preservation_body_throw [st, mlenv, t, k, ts, mlvs, kv, x] mp_tac
   \\ impl_tac >- (subst_vars \\ simp_ [])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_throw])
   \\ disch_then irule)
 \\ Cases_on t'
 >- (hol_have (∃ mlv1, mlvs = [mlv1] ∧ ml_v_vals h mlv1) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp_all [HOL.LIST_REL])
   \\ hol_have (store' = store ∧ ks' = ks0 ∧ e' = e_or_v.Val h) by_ (simp_all [application])
   \\ mp_tac_spec application_preservation_body_throw [st, mlenv, t, k, ts, mlvs, kv, x] mp_tac
   \\ impl_tac >- (subst_vars \\ simp_ [])
   \\ strip_tac
   \\ subst_vars
   \\ drule application_preservation_step
   \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) x («namespace».nsBind (implode (lit "t")) mlv1 mlenv.v) }, (App Opapp [Ident («namespace».Short (implode (lit "k"))), Ident («namespace».Short (implode (lit "t")))])] mp_tac)
   \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_throw, do_opapp_def])
   \\ strip_tac
   \\ drule application_preservation_val
   \\ disch_then (qspecl_then [{ mlenv with v := «namespace».nsBind (implode (lit "k")) x («namespace».nsBind (implode (lit "t")) mlv1 mlenv.v) }, (implode (lit "k")), x, mlv1, h, (Ident («namespace».Short (implode (lit "t")))), ks', store'] mp_tac)
   \\ side_conds 7 (ml_eval [application_preservation_throw, ml_v_vals_cases, bool_val_rel_cases])
   \\ disch_then irule)
 \\ hol_have (∃ a b c, mlvs = a :: b :: c) by_ (rcases mlvs with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp_all [HOL.LIST_REL])
 \\ hol_have (store' = store ∧ ks' = ks ∧ e' = e_or_v.Exception (implode (lit "Arity mismatch"))) by_ (simp_all [application])
 \\ qpat_x_assum (application aaa bbb ccc ddd = eee) mp_tac
 \\ rewrite_tac [application_def, Prod.mk.injEq]
 \\ rpt strip_tac
 \\ mp_tac_spec application_preservation_body_throw [st, mlenv, t, k, ts, mlvs, kv, x] mp_tac
 \\ impl_tac >- (subst_vars \\ simp_ [])
 \\ strip_tac
 \\ subst_vars
 \\ drule application_preservation_ex
   \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Arity mismatch")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_throw])
   \\ disch_then irule))

/- HOL4: helper -/
theorem application_preservation_notproc {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (fn : val) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    (∀ p, fn ≠ val.Prim p) → (∀ a b c d, fn ≠ val.Proc a b c d) → (∀ a, fn ≠ val.Throw a) →
    application store ks fn vs = (store', ks', e') ∧
        valid_val store fn ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals fn mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((rpt strip_tac
 \\ hol_have (sem_env.c mlenv = scheme_cons_env) by_ (qpat_x_assum (scheme_env mlenv) mp_tac \\ simp_ [scheme_env_def] \\ rpt strip_tac)
 \\ Cases_on fn
 \\ fs []
 \\ (fs [Once ml_v_vals_cases]
 \\ hol_have (e' = e_or_v.Exception (implode (lit "Not a procedure"))) by_ (simp_all [application])
 \\ hol_have (store' = store ∧ ks' = ks) by_ (simp_all [application])
 \\ mp_tac_spec application_preservation_app [st, mlenv, t, k, ts, mlvs, mlfn, kv] mp_tac
 \\ impl_tac >- (simp_ [])
 \\ strip_tac
 \\ first_x_assum (qspecl_then [{ env_app with v := «namespace».nsBind (implode (lit "fn")) mlfn («namespace».nsBind (implode (lit "k")) kv (semanticPrimitives.build_rec_env application_preservation_funs env_app env_app.v)) }, (implode (lit "_")), (Con (some («namespace».Short (implode (lit "Ex")))) [Lit (StrLit (implode (lit "Not a procedure")))]), 0] mp_tac)
 \\ impl_tac >- (gen_tac \\ ml_eval [application_preservation_body])
 \\ strip_tac
 \\ subst_vars
 \\ drule application_preservation_ex
 \\ disch_then (qspecl_then [{ mlenv with c := scheme_cons_env }, (implode (lit "Not a procedure")), kv, ks', store'] mp_tac)
   \\ side_conds 5 (ml_eval [application_preservation_body])
 \\ disch_then irule)))

/- HOL4: ∀store store' env env' fn vs e' ks ks' st t mlfn ts mlvs mlenv k kv mle.
    application store ks fn vs = (store',ks',e') ∧ valid_val store fn ∧ EVERY (valid_val store) vs ∧
    valid_cont store ks ∧ cont_rel ks kv ∧ LIST_REL store_entry_rel store st.refs ∧
    nsLookup mlenv.v (Short k) = SOME kv ∧ ml_v_vals fn mlfn ∧ nsLookup mlenv.v (Short t) = SOME mlfn ∧
    LIST_REL ml_v_vals vs mlvs ∧ LIST_REL (λx mlv. nsLookup mlenv.v (Short x) = SOME mlv) ts mlvs ∧ scheme_env mlenv ∧
    env_rel env mlenv ⇒
    ∃ck st' mlenv' k' kv' mle'.
      (∀start.
         evaluate (st with clock := start + ck) mlenv
           [App Opapp
              [App Opapp [App Opapp [Var (Short «app»); Var (Short k)]; Var (Short t)];
               cons_list (MAP (Var ∘ Short) ts)]] = evaluate (st' with clock := start) mlenv' [mle']) ∧
      cont_rel ks' kv' ∧ cps_rel st' e' k' mlenv' kv' mle' ∧ LIST_REL store_entry_rel store' st'.refs ∧ st.ffi = st'.ffi -/
theorem application_preservation {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (env : fmap mlstring Nat) (env' : α) (fn : val) (vs : List val) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (t : mlstring) (mlfn : v) (ts : List mlstring) (mlvs : List v) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : β) :
    application store ks fn vs = (store', ks', e') ∧
        valid_val store fn ∧
          EVERY (valid_val store) vs ∧
            valid_cont store ks ∧
              cont_rel ks kv ∧
                LIST_REL store_entry_rel store (state.refs st) ∧
                  «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv ∧
                    ml_v_vals fn mlfn ∧
                      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short t) = some mlfn ∧
                        LIST_REL ml_v_vals vs mlvs ∧
                          LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v mlenv) («namespace».Short x) = some mlv)
                              ts mlvs ∧
                            scheme_env mlenv ∧ env_rel env mlenv →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv
                [App Opapp
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "app"))), Ident («namespace».Short k)],
                          Ident («namespace».Short t)],
                      cons_list (MAP (Ident ∘ «namespace».Short) ts)]] =
              evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ ((Cases_on fn
            >- (Cases_on p
                >- (match_mp_tac application_preservation_SAdd
                    \\ metis_tac [])
                >- (match_mp_tac application_preservation_SMul
                    \\ metis_tac [])
                >- (match_mp_tac application_preservation_SMinus
                    \\ metis_tac [])
                >- (match_mp_tac application_preservation_SEqv
                    \\ metis_tac [])
                >- (match_mp_tac application_preservation_CallCC
                    \\ metis_tac [])
                >- (match_mp_tac application_preservation_Cons
                    \\ metis_tac [])
                >- (match_mp_tac application_preservation_Car
                    \\ metis_tac [])
                >- (match_mp_tac application_preservation_Cdr
                    \\ metis_tac [])
                >- (match_mp_tac application_preservation_IsNull
                    \\ metis_tac [])
                >- (match_mp_tac application_preservation_IsPair
                    \\ metis_tac []))
            >- (match_mp_tac application_preservation_notproc
                \\ metis_tac [])
            >- (match_mp_tac application_preservation_notproc
                \\ metis_tac [])
            >- (match_mp_tac application_preservation_notproc
                \\ metis_tac [])
            >- (match_mp_tac application_preservation_Proc
                \\ metis_tac [])
            >- (match_mp_tac application_preservation_Throw
                \\ metis_tac [])
            >- (match_mp_tac application_preservation_notproc
                \\ metis_tac [])
            >- (match_mp_tac application_preservation_notproc
                \\ metis_tac [])))

/- HOL4: helper -/
theorem WF_of_wellFounded {α : Type} {R : α → α → Prop} (h : WellFounded R) : WF R := by
  intro B ⟨w, hw⟩
  refine Classical.byContradiction fun hn => ?_
  have : ∀ x, ¬ B x := fun x => h.induction (C := fun x => ¬ B x) x fun y ih hy => hn ⟨y, hy, fun b hb => ih b hb⟩
  exact this w hw

/- HOL4: helper -/
theorem WF_ind_helper {α : Type} (R : α → α → Prop) (P : α → Prop) :
    WF R → (∀ x, (∀ y, R y x → P y) → P x) → ∀ x, P x := by
  intro h step x
  exact Classical.byContradiction fun hx => by
    obtain ⟨m, hm, h'⟩ := h (fun y => ¬ P y) ⟨x, hx⟩
    exact hm (step m fun y hy => Classical.byContradiction fun hy' => h' y hy hy')

/- HOL4: helper -/
theorem wellFounded_of_WF_helper {α : Type} {R : α → α → Prop} (h : WF R) : WellFounded R :=
  ⟨fun x => WF_ind_helper R (Acc R) h (fun x ih => Acc.intro x ih) x⟩

/- HOL4: relation$WF_inv_image -/
theorem WF_inv_image {α β : Type} (R : β → β → Prop) (f : α → β) : WF R → WF (inv_image R f) := fun h =>
  WF_of_wellFounded (InvImage.wf f (wellFounded_of_WF_helper h))

/- HOL4: pair$WF_LEX -/
theorem WF_LEX {α β : Type} (R : α → α → Prop) (Q : β → β → Prop) : WF R ∧ WF Q → WF (LEX R Q) := by
  intro ⟨h1, h2⟩
  refine WF_of_wellFounded (Subrelation.wf (r := Prod.Lex R Q) ?_ ?_)
  · rintro ⟨a, b⟩ ⟨c, d⟩ (h | ⟨e, h⟩)
    · exact Prod.Lex.left _ _ h
    · change a = c at e
      subst e
      exact Prod.Lex.right _ h
  · exact (Prod.lex ⟨R, wellFounded_of_WF_helper h1⟩ ⟨Q, wellFounded_of_WF_helper h2⟩).wf

/- HOL4: prim_rec$WF_LESS -/
theorem WF_LESS : WF (LT.lt : Nat → Nat → Prop) := WF_of_wellFounded Nat.lt_wfRel.wf

/- HOL4: WF lex_scheme_exp_order -/
theorem WF_lex_scheme_exp_order : WF lex_scheme_exp_order := by
  hol4 ⟨⟩ (simp_ [lex_scheme_exp_order_def]
  \\ irule WF_inv_image
  \\ rpt (irule WF_LEX
          \\ simp_ [WF_LESS]))

/- HOL4: lex_sim_order =
  (λ(s,t) (u,v).
     s < u ∨
     s = u ∧
     (λ(s,t) (u,v). s < u ∨ s = u ∧ (λ(s,t) (u,v). s < u ∨ s = u ∧ t < v) t v)
       (case t of
          Exp v4 e' =>
            (1,exp_size e',
             case e' of
               Apply v18 v19 => 0
             | Lit v20 => 0
             | Cond v21 v22 v23 => 0
             | Ident v24 => 0
             | Lambda v25 v26 v27 => 0
             | Begin v28 v29 => 0
             | Set v30 v31 => 0
             | Letrec v32 v33 => 0
             | Letrecstar v34 v35 => 1)
        | Val v6 => (0,0,0)
        | Exception v7 => (0,0,0))
       (case v of
          Exp v4 e' =>
            (1,exp_size e',
             case e' of
               Apply v18 v19 => 0
             | Lit v20 => 0
             | Cond v21 v22 v23 => 0
             | Ident v24 => 0
             | Lambda v25 v26 v27 => 0
             | Begin v28 v29 => 0
             | Set v30 v31 => 0
             | Letrec v32 v33 => 0
             | Letrecstar v34 v35 => 1)
        | Val v6 => (0,0,0)
        | Exception v7 => (0,0,0))) -/
theorem lex_sim_order_simp :
    lex_sim_order = fun (((s, t) : Nat × e_or_v)) => fun (((u, v) : Nat × e_or_v)) =>
      s < u ∨
        s = u ∧
          (let (s, t) :=
              match t with
              | .Exp _ e' =>
                ((((1 : Nat), exp_size e',
                    match e' with
                    | .Letrecstar _ _ => (1 : Nat)
                    | _ => (0 : Nat)) :
                  Nat × Nat × Nat))
              | _ => (((0 : Nat), (0 : Nat), (0 : Nat)) : Nat × Nat × Nat);
            fun (((u, v) : Nat × Nat × Nat)) =>
            s < u ∨
              s = u ∧
                (let (s, t) := t;
                  fun (((u, v) : Nat × Nat)) => s < u ∨ s = u ∧ t < v)
                  v)
            (match v with
            | .Exp _ e' =>
              (((1 : Nat), exp_size e',
                match e' with
                | .Letrecstar _ _ => (1 : Nat)
                | _ => (0 : Nat)))
            | _ => ((0 : Nat), (0 : Nat), (0 : Nat))) := by
  hol4 ⟨⟩ (simp_ [lex_sim_order_def, lex_scheme_exp_order_def, inv_image_def, LEX_def])

/- HOL4: WF lex_sim_order -/
theorem WF_lex_sim_order : WF lex_sim_order := by
  hol4 ⟨⟩ (simp_ [lex_sim_order_def]
  \\ irule WF_LEX
  \\ simp_ [WF_lex_scheme_exp_order, WF_LESS])

/- HOL4: ∀P. (∀x. (∀y. lex_sim_order y x ⇒ P y) ⇒ P x) ⇒ ∀x. P x -/
theorem lex_sim_order_ind (P : Nat × e_or_v → Prop) :
    (∀ (x : Nat × e_or_v), (∀ (y : Nat × e_or_v), lex_sim_order y x → P y) → P x) → ∀ (x : Nat × e_or_v), P x := by
  hol4 ⟨⟩ (mp_tac_spec WF_ind_helper [lex_sim_order, P] mp_tac
  \\ simp_ [WF_lex_sim_order])

/- HOL4: helper -/
theorem step_preservation_cps_Exp {α : Type} [Nonempty α] (st : state α) (env : fmap mlstring Nat) (e : scheme_ast.exp) (k : mlstring) (mlenv : sem_env v) (kv : v) (mle : ast.exp) :
    cps_rel st (e_or_v.Exp env e) k mlenv kv mle →
      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short (implode (lit "k"))) = some kv ∧
        scheme_env mlenv ∧ env_rel env mlenv ∧ mle = cps_transform e (implode (lit "k")) := by
  hol4 ⟨⟩ (intro h
  \\ cases h
  \\ (rename_i h)
  \\ exact ⟨h.1, h.2.1, h.2.2, rfl⟩)

/- HOL4: helper -/
theorem step_preservation_cps_Val {α : Type} [Nonempty α] (st : state α) (w : val) (k : mlstring) (mlenv : sem_env v) (kv : v) (mle : ast.exp) :
    cps_rel st (e_or_v.Val w) k mlenv kv mle →
      ∃ mlv ve, mle = App Opapp [Ident («namespace».Short k), ve] ∧ ml_v_vals w mlv ∧
        (∀ (st : state α), trivial_eval st mlenv ve mlv) ∧
          «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some kv := by
  hol4 ⟨⟩ (intro h
  \\ cases h
  \\ (rename_i mlv ve h)
  \\ exact ⟨mlv, ve, rfl, h.1, h.2.1, h.2.2⟩)

/- HOL4: helper -/
theorem step_preservation_cps_Exception {α : Type} [Nonempty α] (st : state α) (s : mlstring) (k : mlstring) (mlenv : sem_env v) (kv : v) (mle : ast.exp) :
    cps_rel st (e_or_v.Exception s) k mlenv kv mle →
      sem_env.c mlenv = scheme_cons_env ∧
        mle = Con (some («namespace».Short (implode (lit "Ex")))) [ast.Lit (StrLit s)] := by
  hol4 ⟨⟩ (intro h
  \\ cases h
  \\ (rename_i h)
  \\ exact ⟨h, rfl⟩)

/- HOL4: helper -/
theorem step_preservation_lex_clock (start : Nat) (ck : Nat) (a : e_or_v) (b : e_or_v) :
    0 < ck → lex_sim_order (start, a) (start + ck, b) := by
  hol4 ⟨⟩ (intro h
  \\ simp [lex_sim_order, HOL.LEX]
  \\ omega)

/- HOL4: helper -/
theorem step_preservation_lex_Val (start : Nat) (w : val) (env : fmap mlstring Nat) (e : scheme_ast.exp) :
    lex_sim_order (start, e_or_v.Val w) (start + 0, e_or_v.Exp env e) := by
  hol4 ⟨⟩ (simp [lex_sim_order, lex_scheme_exp_order, HOL.LEX, HOL.inv_image])

/- HOL4: helper -/
theorem step_preservation_lex_Exn (start : Nat) (s : mlstring) (env : fmap mlstring Nat) (e : scheme_ast.exp) :
    lex_sim_order (start, e_or_v.Exception s) (start + 0, e_or_v.Exp env e) := by
  hol4 ⟨⟩ (simp [lex_sim_order, lex_scheme_exp_order, HOL.LEX, HOL.inv_image])

/- HOL4: helper -/
theorem step_preservation_lit {ffi : Type} [Nonempty ffi] (env : sem_env v) (l : scheme_ast.lit) :
    scheme_env env →
      ∃ mlv, ml_v_vals (scheme_ast.lit_to_val l) mlv ∧
        ∀ (st : state ffi), trivial_eval st env (scheme_to_cake.lit_to_ml_val l) mlv := by
  hol4 ⟨⟩ (intro h
  \\ obtain ⟨_, _, _, _, _, hNull, hPrim, hSBool, hSNum, hIsPair, hIsNull, hCdr, hCar, hCons, hCallCC, hSEqv, hSMinus, hSMul, hSAdd, _, _, _, _, hTrue, hFalse, _⟩ := @cons_trivial_eval_2 ffi _
  \\ cases l with
    | LitPrim p =>
      have H : ∃ mlprim, prim_val_rel p mlprim ∧ ∀ (st : state ffi), trivial_eval st env
          (match p with
            | .SAdd => Con (some («namespace».Short (implode (lit "SAdd")))) []
            | .SMul => Con (some («namespace».Short (implode (lit "SMul")))) []
            | .SMinus => Con (some («namespace».Short (implode (lit "SMinus")))) []
            | .SEqv => Con (some («namespace».Short (implode (lit "SEqv")))) []
            | .CallCC => Con (some («namespace».Short (implode (lit "CallCC")))) []
            | .Cons => Con (some («namespace».Short (implode (lit "Cons")))) []
            | .Car => Con (some («namespace».Short (implode (lit "Car")))) []
            | .Cdr => Con (some («namespace».Short (implode (lit "Cdr")))) []
            | .IsNull => Con (some («namespace».Short (implode (lit "IsNull")))) []
            | .IsPair => Con (some («namespace».Short (implode (lit "IsPair")))) []) mlprim := by
        have ts := @scheme_typestamp_eq
        cases p
        · exact ⟨_, prim_val_rel.rule1, fun st => by simp only [scheme_typestamp_eq]; exact hSAdd env st h⟩
        · exact ⟨_, prim_val_rel.rule2, fun st => by simp only [scheme_typestamp_eq]; exact hSMul env st h⟩
        · exact ⟨_, prim_val_rel.rule3, fun st => by simp only [scheme_typestamp_eq]; exact hSMinus env st h⟩
        · exact ⟨_, prim_val_rel.rule4, fun st => by simp only [scheme_typestamp_eq]; exact hSEqv env st h⟩
        · exact ⟨_, prim_val_rel.rule5, fun st => by simp only [scheme_typestamp_eq]; exact hCallCC env st h⟩
        · exact ⟨_, prim_val_rel.rule6, fun st => by simp only [scheme_typestamp_eq]; exact hCons env st h⟩
        · exact ⟨_, prim_val_rel.rule7, fun st => by simp only [scheme_typestamp_eq]; exact hCar env st h⟩
        · exact ⟨_, prim_val_rel.rule8, fun st => by simp only [scheme_typestamp_eq]; exact hCdr env st h⟩
        · exact ⟨_, prim_val_rel.rule9, fun st => by simp only [scheme_typestamp_eq]; exact hIsNull env st h⟩
        · exact ⟨_, prim_val_rel.rule10, fun st => by simp only [scheme_typestamp_eq]; exact hIsPair env st h⟩
      obtain ⟨mlprim, hr, he⟩ := H
      refine ⟨Conv (some (TypeStamp (implode (lit "Prim")) 4 2)) [mlprim], ?_, fun st => hPrim env _ _ st h he⟩
      rw [ml_v_vals_cases]
      exact Or.inr (Or.inr (Or.inl ⟨mlprim, p, rfl, rfl, hr⟩))
    | LitNum n =>
      refine ⟨Conv (some (TypeStamp (implode (lit "SNum")) 4 0)) [Litv (IntLit n)], ?_,
        fun st => hSNum env _ _ st h (fun st => lit_trivial_eval_2 env st (IntLit n))⟩
      rw [ml_v_vals_cases]
      exact Or.inr (Or.inl ⟨n, rfl, rfl⟩)
    | LitBool b =>
      have H : ∃ mlb, bool_val_rel b mlb ∧ ∀ (st : state ffi), trivial_eval st env
          (Con (some («namespace».Short (if b then implode (lit "True") else implode (lit "False")))) []) mlb := by
        by_cases hb : b
        · rw [if_pos hb, eq_true hb]
          exact ⟨_, bool_val_rel.rule1, fun st => by simp only [scheme_typestamp_eq]; exact hTrue env st h⟩
        · rw [if_neg hb, eq_false hb]
          exact ⟨_, bool_val_rel.rule2, fun st => by simp only [scheme_typestamp_eq]; exact hFalse env st h⟩
      obtain ⟨mlb, hr, he⟩ := H
      refine ⟨Conv (some (TypeStamp (implode (lit "SBool")) 4 1)) [mlb], ?_, fun st => hSBool env _ _ st h he⟩
      rw [ml_v_vals_cases]
      exact Or.inl ⟨b, mlb, rfl, rfl, hr⟩
    | LitNull =>
      refine ⟨Conv (some (TypeStamp (implode (lit "Null")) 4 3)) [], ?_, fun st => hNull env st h⟩
      rw [ml_v_vals_cases]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))

/- HOL4: helper -/
theorem step_preservation_eval_Let {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (x : mlstring) (y : mlstring) (b : ast.exp) (e : ast.exp) :
    evaluate st env [Let (some x) (Fun y b) e] =
      evaluate st { env with v := «namespace».nsBind x (Closure env y b) (sem_env.v env) } [e] := by
  hol4 ⟨⟩ (simp_ [evaluate_def, nsOptBind_def])

/- HOL4: helper -/
theorem step_preservation_bind (env : fmap mlstring Nat) (mlenv : sem_env v) (x : mlstring) (w : semanticPrimitives.v) :
    ¬MEM x scheme_runtime_funs → (∀ (y : mlstring), ¬x = strcat (implode (lit "var")) y) → scheme_env mlenv → env_rel env mlenv →
      scheme_env { mlenv with v := «namespace».nsBind x w (sem_env.v mlenv) } ∧
        env_rel env { mlenv with v := «namespace».nsBind x w (sem_env.v mlenv) } := by
  hol4 ⟨⟩ (intro h1 h2 h3 h4
  \\ rw [scheme_env_sub mlenv (sem_env.v mlenv) x w h1, env_rel_non_var env mlenv (sem_env.v mlenv) x w h2]
  \\ exact ⟨h3, h4⟩)

/- HOL4: helper -/
theorem step_preservation_lex_Exp (start : Nat) (env : fmap mlstring Nat) (e : scheme_ast.exp) (env' : fmap mlstring Nat) (e' : scheme_ast.exp) :
    exp_size e' < exp_size e → lex_sim_order (start, e_or_v.Exp env' e') (start + 0, e_or_v.Exp env e) := by
  hol4 ⟨⟩ (intro h
  \\ simp [lex_sim_order, lex_scheme_exp_order, HOL.LEX, HOL.inv_image]
  \\ omega)

/- HOL4: helper -/
theorem step_preservation_names (x : mlstring) :
    x = implode (lit "k") ∨ x = implode (lit "t") ∨ x = implode (lit "_") →
      ¬MEM x scheme_runtime_funs ∧ ∀ (y : mlstring), ¬x = strcat (implode (lit "var")) y := by
  hol4 ⟨⟩ (intro h
  \\ rcases h with rfl | rfl | rfl
  \\ (simp_ [scheme_runtime_funs_def, strcat_thm])
  \\ (simp (config := {decide := true}) [HOL.lit, show "k".toList = ['k'] from by decide, show "t".toList = ['t'] from by decide, show "_".toList = ['_'] from by decide, show "var".toList = ['v', 'a', 'r'] from by decide]))

/- HOL4: helper -/
theorem step_preservation_bind_name (env : fmap mlstring Nat) (mlenv : sem_env v) (x : mlstring) (w : semanticPrimitives.v) :
    x = implode (lit "k") ∨ x = implode (lit "t") ∨ x = implode (lit "_") → scheme_env mlenv → env_rel env mlenv →
      scheme_env { mlenv with v := «namespace».nsBind x w (sem_env.v mlenv) } ∧
        env_rel env { mlenv with v := «namespace».nsBind x w (sem_env.v mlenv) } := by
  hol4 ⟨⟩ (intro h h3 h4
  \\ exact (step_preservation_bind env mlenv x w (step_preservation_names x h).1 (step_preservation_names x h).2 h3 h4))

/- HOL4: helper -/
theorem step_preservation_lookup_bind (env : sem_env v) (x : mlstring) (y : mlstring) (w : semanticPrimitives.v) :
    «namespace».nsLookup («namespace».nsBind x w (sem_env.v env)) («namespace».Short y) =
      if y = x then some w else «namespace».nsLookup (sem_env.v env) («namespace».Short y) := by
  hol4 ⟨⟩ (cases hv : sem_env.v env
  \\ simp [«namespace».nsBind, «namespace».nsLookup, HOL.ALOOKUP]
  \\ (by_cases h : y = x)
  \\ simp [h, eq_comm])

/- HOL4: helper -/
theorem step_preservation_push {ffi : Type} [Nonempty ffi] (store : List store_entry) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (env : fmap mlstring Nat) (e : scheme_ast.exp) (c : scheme_ast.exp) (y : mlstring) (b : ast.exp) :
    scheme_env mlenv → env_rel env mlenv → cont_rel ks' (Closure mlenv y b) → LIST_REL store_entry_rel store (state.refs st) →
      exp_size c < exp_size e →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [Let (some (implode (lit "k"))) (Fun y b) (cps_transform c (implode (lit "k")))] =
                evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ks, e_or_v.Exp env e) → lex_sim_order (start, e_or_v.Exp env c) (start + ck, e_or_v.Exp env e))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' (e_or_v.Exp env c) k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (intro h1 h2 h3 h4 h5
  \\ (obtain ⟨hs, he⟩ := (step_preservation_bind_name env mlenv (implode (lit "k")) (Closure mlenv y b) (Or.inl rfl) h1 h2))
  \\ refine ⟨0, st, { mlenv with v := «namespace».nsBind (implode (lit "k")) (Closure mlenv y b) (sem_env.v mlenv) }, implode (lit "k"), Closure mlenv y b, cps_transform c (implode (lit "k")), fun start => ⟨?_, fun _ => step_preservation_lex_Exp start env e env c h5⟩, h3, cps_rel.rule2 st c _ _ env _ ⟨?_, hs, he⟩, h4, rfl⟩
  >- (simp [step_preservation_eval_Let])
  \\ simp [step_preservation_lookup_bind])

/- HOL4: helper -/
theorem step_preservation_con {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (n : mlstring) (es : List ast.exp) (s : stamp) (vs : List v) :
    evaluate st env [Con (some («namespace».Short n)) es] = (st, Rval [Conv (some s) vs]) →
      «namespace».nsLookup (sem_env.c env) («namespace».Short n) = some (LENGTH es, s) := by
  hol4 ⟨⟩ (intro h
  \\ (rcases hn : («namespace».nsLookup (sem_env.c env) («namespace».Short n)) with _ | ⟨l, s'⟩)
  >- (simp [evaluate, semanticPrimitives.do_con_check, hn] at h)
  \\ (simp [evaluate, semanticPrimitives.do_con_check, semanticPrimitives.build_conv, hn] at h))

/- HOL4: helper -/
theorem step_preservation_eval_app {ffi : Type} [Nonempty ffi] (st : state ffi) (start : Nat) (mlenv : sem_env v) (cenv : sem_env v) (k : mlstring) (t : mlstring) (body : ast.exp) (ve : ast.exp) (mlv : semanticPrimitives.v) :
    (∀ (st : state ffi), trivial_eval st mlenv ve mlv) →
      «namespace».nsLookup (sem_env.v mlenv) («namespace».Short k) = some (Closure cenv t body) →
        evaluate { st with clock := start + 1 } mlenv [App Opapp [Ident («namespace».Short k), ve]] =
          evaluate { st with clock := start } { cenv with v := «namespace».nsBind t mlv (sem_env.v cenv) } [body] := by
  hol4 ⟨⟩ (intro h1 h2
  \\ (simp [trivial_eval] at h1)
  \\ simp_ [evaluate_def, h1, h2, do_opapp_def, dec_clock_def])

/- HOL4: helper -/
theorem step_preservation_bool_cons {ffi : Type} [Nonempty ffi] (env : sem_env v) :
    sem_env.c env = scheme_cons_env →
      «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "SBool"))) = some (1, TypeStamp (implode (lit "SBool")) 4 1) ∧
        «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "False"))) = some (0, TypeStamp (implode (lit "False")) 0 0) := by
  hol4 ⟨⟩ (intro h
  \\ (obtain ⟨_, _, _, _, _, _, _, hSBool, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFalse, _⟩ := (@cons_trivial_eval_2 ffi _))
  \\ (obtain ⟨st0⟩ := (inferInstance : Nonempty (state ffi)))
  \\ (have h1 := hSBool scheme_to_cake_env (ast.Lit (IntLit 0)) (Litv (IntLit 0)) st0 basis_scheme_env (fun st => lit_trivial_eval_2 scheme_to_cake_env st (IntLit 0)))
  \\ (have h2 := hFalse scheme_to_cake_env st0 basis_scheme_env)
  \\ (have e1 := step_preservation_con _ _ _ _ _ _ h1)
  \\ (have e2 := step_preservation_con _ _ _ _ _ _ h2)
  \\ (have hc : sem_env.c scheme_to_cake_env = scheme_cons_env := (by have hb := basis_scheme_env; rw [scheme_env_def] at hb; exact hb.1))
  \\ (rw [hc] at e1 e2)
  \\ rw [h]
  \\ exact ⟨e1, e2⟩)

/- HOL4: helper -/
theorem step_preservation_eval_CondK {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (w : val) (mlv : semanticPrimitives.v) (e1 : ast.exp) (e2 : ast.exp) :
    ml_v_vals w mlv → sem_env.c env = scheme_cons_env →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "t"))) = some mlv →
        evaluate st env
            [Mat (Ident («namespace».Short (implode (lit "t"))))
              [(Pcon (some («namespace».Short (implode (lit "SBool")))) [Pcon (some («namespace».Short (implode (lit "False")))) []], e1), (Pany, e2)]] =
          evaluate st env [if w = val.SBool False then e1 else e2] := by
  hol4 ⟨⟩ (intro h hc ht
  \\ (obtain ⟨hS, hF⟩ := (step_preservation_bool_cons (ffi := ffi) env hc))
  \\ (cases env with | mk ev ec => ?_)
  \\ (simp only at hc hS hF ⊢)
  \\ rw [hc] at hS hF ⊢
  \\ rw [ml_v_vals_cases] at h
  \\ (rcases h with ⟨b, mlb, rfl, rfl, hb⟩ | ⟨i, rfl, rfl⟩ | ⟨p1, p2, rfl, rfl, _⟩ | ⟨s, rfl, rfl⟩ | ⟨e, en, se, xp, xs, rfl, rfl, _⟩ | ⟨ks, kv, rfl, rfl, _⟩ | ⟨l, rfl, rfl⟩ | ⟨rfl, rfl⟩)
  >- ((cases hb)
      \\ (fs [evaluate_def, can_pmatch_all_def, pmatch_def, same_type_def, same_ctor_def, pat_bindings_def, scheme_typestamp_eq])
      \\ (fs [semanticPrimitives.pmatch_list, semanticPrimitives.pmatch, semanticPrimitives.same_type, semanticPrimitives.same_ctor, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT, «namespace».nsAppend, «namespace».alist_to_ns]))
  \\ (fs [evaluate_def, can_pmatch_all_def, pmatch_def, same_type_def, same_ctor_def, pat_bindings_def])
  \\ (fs [ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]))

/- HOL4: helper -/
theorem step_preservation_env_c (env : sem_env v) : scheme_env env → sem_env.c env = scheme_cons_env := by
  hol4 ⟨⟩ (intro h
  \\ rw [scheme_env_def] at h
  \\ (exact h.1))

/- HOL4: helper -/
theorem step_preservation_lookup_same (env : sem_env v) (x : mlstring) (w : semanticPrimitives.v) :
    «namespace».nsLookup (sem_env.v { env with v := «namespace».nsBind x w (sem_env.v env) }) («namespace».Short x) = some w := by
  hol4 ⟨⟩ (simp [step_preservation_lookup_bind])

/- HOL4: helper -/
theorem step_preservation_neq :
    implode (lit "k") ≠ implode (lit "t") ∧ implode (lit "k") ≠ implode (lit "_") := by
  hol4 ⟨⟩ (simp (config := {decide := true}) [mlstring.implode, HOL.lit, show "k".toList = ['k'] from by decide, show "t".toList = ['t'] from by decide, show "_".toList = ['_'] from by decide])

/- HOL4: helper -/
theorem step_preservation_opt_cons {ffi : Type} [Nonempty ffi] (env : sem_env v) :
    sem_env.c env = scheme_cons_env →
      «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "Some"))) = some (1, TypeStamp (implode (lit "Some")) 2 1) ∧
        «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "None"))) = some (0, TypeStamp (implode (lit "None")) 2 0) := by
  hol4 ⟨⟩ (intro h
  \\ (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSome, hNone, _⟩ := (@cons_trivial_eval_2 ffi _))
  \\ (obtain ⟨st0⟩ := (inferInstance : Nonempty (state ffi)))
  \\ (have h1 := hSome scheme_to_cake_env (ast.Lit (IntLit 0)) (Litv (IntLit 0)) st0 basis_scheme_env (fun st => lit_trivial_eval_2 scheme_to_cake_env st (IntLit 0)))
  \\ (have h2 := hNone scheme_to_cake_env st0 basis_scheme_env)
  \\ (have e1 := step_preservation_con _ _ _ _ _ _ h1)
  \\ (have e2 := step_preservation_con _ _ _ _ _ _ h2)
  \\ rw [step_preservation_env_c _ basis_scheme_env] at e1 e2
  \\ rw [h]
  \\ exact ⟨e1, e2⟩)

/- HOL4: helper -/
theorem step_preservation_rel_el (store : List store_entry) (refs : List (store_v v)) (l : Nat) :
    LIST_REL store_entry_rel store refs → l < LENGTH store → l < LENGTH refs ∧ store_entry_rel (EL l store) (EL l refs) := by
  hol4 ⟨⟩ (intro h hl
  \\ (induction store generalizing refs l with
      | nil => simp at hl
      | cons a s ih => ?_)
  \\ (cases refs with
      | nil => simp [LIST_REL] at h
      | cons b r => ?_)
  \\ (simp only [LIST_REL] at h)
  \\ (cases l with
      | zero => exact ⟨by simp, h.1⟩
      | succ n => ?_)
  \\ (have h2 := ih r n h.2 (by simpa using hl))
  \\ (exact ⟨by simpa using h2.1, by simpa [EL] using h2.2⟩))

/- HOL4: helper -/
theorem step_preservation_var {ffi : Type} [Nonempty ffi] (env : fmap mlstring Nat) (cenv : sem_env v) (store : List store_entry) (refs : List (store_v v)) (x : mlstring) :
    env_rel env cenv → can_lookup env store → FDOM env x → LIST_REL store_entry_rel store refs →
      «namespace».nsLookup (sem_env.v cenv) («namespace».Short (strcat (implode (lit "var")) x)) = some (Loc True (FAPPLY env x)) ∧
        FAPPLY env x < LENGTH store ∧ FAPPLY env x < LENGTH refs ∧
          ∃ vo, EL (FAPPLY env x) store = store_entry.Mut vo ∧ store_entry_rel (store_entry.Mut vo) (EL (FAPPLY env x) refs) := by
  hol4 ⟨⟩ (intro h1 h2 h3 h4
  \\ (cases h1 with | rule1 g1 => ?_)
  \\ (cases h2 with | rule1 g2 => ?_)
  \\ (have e1 := g1 x h3)
  \\ (have e2 := g2 x h3)
  \\ (simp only at e1 e2)
  \\ (obtain ⟨vo, hl, hm⟩ := e2)
  \\ (have h5 := step_preservation_rel_el store refs (FAPPLY env x) h4 hl)
  \\ (exact ⟨e1, hl, h5.1, vo, hm, hm ▸ h5.2⟩))

/- HOL4: helper -/
theorem step_preservation_eval_None {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (x : mlstring) (k : mlstring) (l : Nat) (e1 : ast.exp) :
    sem_env.c env = scheme_cons_env →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (strcat (implode (lit "var")) x)) = some (Loc True l) →
        l < LENGTH (state.refs st) → EL l (state.refs st) = Refv (Conv (some (TypeStamp (implode (lit "None")) 2 0)) []) →
          evaluate st env
              [Mat (App ast.Opderef [Ident («namespace».Short (strcat (implode (lit "var")) x))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [], e1),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "t"))],
                App Opapp [Ident («namespace».Short k), Ident («namespace».Short (implode (lit "t")))])]] =
            evaluate st env [e1] := by
  hol4 ⟨⟩ (intro hc hv hl hr
  \\ (obtain ⟨hS, hN⟩ := (step_preservation_opt_cons (ffi := ffi) env hc))
  \\ (cases env with | mk ev ec => ?_)
  \\ (simp only at hc hS hN hv ⊢)
  \\ rw [hc] at hS hN ⊢
  \\ (simp_ [evaluate_def, scheme_do_app, store_lookup_def])
  \\ (fs [evaluate_def, scheme_do_app, store_lookup_def, can_pmatch_all_def, pmatch_def, same_type_def, same_ctor_def, pat_bindings_def])
  \\ (fs [semanticPrimitives.pmatch_list, semanticPrimitives.pmatch, semanticPrimitives.same_type, semanticPrimitives.same_ctor, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT, «namespace».nsAppend, «namespace».alist_to_ns, «namespace».nsBind])
  \\ (cases ev)
  \\ rfl)

/- HOL4: helper -/
theorem step_preservation_eval_Some {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (x : mlstring) (k : mlstring) (l : Nat) (e1 : ast.exp) (mlv : semanticPrimitives.v) :
    sem_env.c env = scheme_cons_env →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (strcat (implode (lit "var")) x)) = some (Loc True l) →
        l < LENGTH (state.refs st) → EL l (state.refs st) = Refv (Conv (some (TypeStamp (implode (lit "Some")) 2 1)) [mlv]) →
          evaluate st env
              [Mat (App ast.Opderef [Ident («namespace».Short (strcat (implode (lit "var")) x))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [], e1),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "t"))],
                App Opapp [Ident («namespace».Short k), Ident («namespace».Short (implode (lit "t")))])]] =
            evaluate st { env with v := «namespace».nsBind (implode (lit "t")) mlv (sem_env.v env) }
            [App Opapp [Ident («namespace».Short k), Ident («namespace».Short (implode (lit "t")))]] := by
  hol4 ⟨⟩ (intro hc hv hl hr
  \\ (obtain ⟨hS, hN⟩ := (step_preservation_opt_cons (ffi := ffi) env hc))
  \\ (cases env with | mk ev ec => ?_)
  \\ (simp only at hc hS hN hv ⊢)
  \\ rw [hc] at hS hN ⊢
  \\ (simp_ [evaluate_def, scheme_do_app, store_lookup_def])
  \\ (fs [evaluate_def, scheme_do_app, store_lookup_def, can_pmatch_all_def, pmatch_def, same_type_def, same_ctor_def, pat_bindings_def])
  \\ (fs [semanticPrimitives.pmatch_list, semanticPrimitives.pmatch, semanticPrimitives.same_type, semanticPrimitives.same_ctor, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT, «namespace».nsAppend, «namespace».alist_to_ns, «namespace».nsBind]))

/- HOL4: helper -/
theorem step_preservation_rel_lupdate (store : List store_entry) (refs : List (store_v v)) (l : Nat) (a : store_entry) (b : store_v v) :
    LIST_REL store_entry_rel store refs → store_entry_rel a b → LIST_REL store_entry_rel (LUPDATE a l store) (LUPDATE b l refs) := by
  hol4 ⟨⟩ (intro h hab
  \\ (induction store generalizing refs l with
      | nil => ?_
      | cons c s ih => ?_)
  \\ (cases refs with
      | nil => ?_
      | cons d r => ?_)
  \\ (cases l)
  \\ (all_goals simp_all [LIST_REL, HOL.LUPDATE]))

/- HOL4: helper -/
theorem step_preservation_eval_assign {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (x : mlstring) (l : Nat) (mlv : semanticPrimitives.v) (cv : semanticPrimitives.v) (e2 : ast.exp) :
    sem_env.c env = scheme_cons_env →
      «namespace».nsLookup (sem_env.v env) («namespace».Short (strcat (implode (lit "var")) x)) = some (Loc True l) →
        «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "t"))) = some mlv →
          l < LENGTH (state.refs st) → EL l (state.refs st) = Refv cv →
            evaluate st env
                [Let none (App ast.Opassign [Ident («namespace».Short (strcat (implode (lit "var")) x)), Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "t")))]]) e2] =
              evaluate { st with refs := LUPDATE (Refv (Conv (some (TypeStamp (implode (lit "Some")) 2 1)) [mlv])) l (state.refs st) } env [e2] := by
  hol4 ⟨⟩ (intro hc hv ht hl hr
  \\ (obtain ⟨hS, hN⟩ := (step_preservation_opt_cons (ffi := ffi) env hc))
  \\ (cases env with | mk ev ec => ?_)
  \\ (simp only at hc hS hN hv ht ⊢)
  \\ rw [hc] at hS hN ⊢
  \\ (simp_ [evaluate_def, scheme_do_app, store_lookup_def, store_assign_def, store_v_same_type_def, do_con_check_def, build_conv_def, nsOptBind_def])
  \\ (fs [evaluate_def, scheme_do_app, store_lookup_def, store_assign_def, store_v_same_type_def, do_con_check_def, build_conv_def, nsOptBind_def]))

/- HOL4: helper -/
theorem step_preservation_valid_SetK (store : List store_entry) (env : fmap mlstring Nat) (x : mlstring) (ks : List (fmap mlstring Nat × cont)) (w : val) :
    valid_state store ((env, cont.SetK x) :: ks) (e_or_v.Val w) → FDOM env x ∧ can_lookup env store := by
  hol4 ⟨⟩ (intro h
  \\ (cases h with | rule1 _ h => ?_)
  \\ (have h2 := h.2.1)
  \\ (cases h2)
  \\ (exact ⟨by assumption, by assumption⟩))

/- HOL4: helper -/
theorem step_preservation_Refv (b : store_v v) (vo : Option val) :
    store_entry_rel (store_entry.Mut vo) b → ∃ cv, b = Refv cv := by
  hol4 ⟨⟩ (intro h
  \\ (cases h)
  \\ (all_goals exact ⟨_, rfl⟩))

/- HOL4: helper -/
theorem step_preservation_Some_rel (mlv : semanticPrimitives.v) (w : val) :
    ml_v_vals w mlv → store_entry_rel (store_entry.Mut (some w)) (Refv (Conv (some (TypeStamp (implode (lit "Some")) 2 1)) [mlv])) := by
  hol4 ⟨⟩ (intro h
  \\ (have h2 := store_entry_rel.rule2 mlv w h)
  \\ (simpa [scheme_typestamp_eq] using h2))

/- HOL4: helper -/
theorem step_preservation_not_t (x : mlstring) :
    strcat (implode (lit "var")) x ≠ implode (lit "t") := by
  hol4 ⟨⟩ (intro h
  \\ exact (step_preservation_names (implode (lit "t")) (Or.inr (Or.inl rfl))).2 x h.symm)

/- HOL4: helper -/
theorem step_preservation_valid_ApplyK_NONE (store : List store_entry) (env : fmap mlstring Nat) (es : List scheme_ast.exp) (ks : List (fmap mlstring Nat × cont)) (w : val) :
    valid_state store ((env, cont.ApplyK none es) :: ks) (e_or_v.Val w) → valid_val store w ∧ valid_cont store ks := by
  hol4 ⟨⟩ (intro h
  \\ (cases h with | rule1 _ h => ?_)
  \\ (have h1 := h.1)
  \\ (have h2 := h.2.1)
  \\ (cases h2)
  \\ (exact ⟨h1, by assumption⟩))

/- HOL4: helper -/
theorem step_preservation_valid_ApplyK_SOME (store : List store_entry) (env : fmap mlstring Nat) (es : List scheme_ast.exp) (ks : List (fmap mlstring Nat × cont)) (w : val) (fn : val) (vs : List val) :
    valid_state store ((env, cont.ApplyK (some (fn, vs)) es) :: ks) (e_or_v.Val w) →
      valid_val store w ∧ valid_val store fn ∧ (∀ (x : val), x ∈ vs → valid_val store x) ∧ valid_cont store ks := by
  hol4 ⟨⟩ (intro h
  \\ (cases h with | rule1 _ h => ?_)
  \\ (have h1 := h.1)
  \\ (have h2 := h.2.1)
  \\ (cases h2)
  \\ (exact ⟨h1, by assumption, by assumption, by assumption⟩))

/- HOL4: helper -/
theorem step_preservation_rel_bind (env : sem_env v) (t : mlstring) (w : semanticPrimitives.v) (ts : List mlstring) (ms : List v) :
    LIST_REL (fun x m => «namespace».nsLookup (sem_env.v env) («namespace».Short x) = some m) ts ms → ¬MEM t ts →
      LIST_REL (fun x m => «namespace».nsLookup («namespace».nsBind t w (sem_env.v env)) («namespace».Short x) = some m) ts ms := by
  hol4 ⟨⟩ (intro h hn
  \\ (induction ts generalizing ms with
      | nil => ?_
      | cons a ts ih => ?_)
  >- ((cases ms)
      \\ (all_goals simp_all [LIST_REL]))
  \\ (cases ms with
      | nil => simp [LIST_REL] at h
      | cons b ms => ?_)
  \\ (simp only [LIST_REL] at h ⊢)
  \\ (simp only [MEM, List.mem_cons, not_or] at hn)
  \\ (refine ⟨?_, ih ms h.2 hn.2⟩)
  \\ (simp [step_preservation_lookup_bind, Ne.symm hn.1, h.1]))

/- HOL4: helper -/
theorem step_preservation_rel_append {α β : Type} (R : α → β → Prop) (a : List α) (b : List β) (c : List α) (d : List β) :
    LIST_REL R a b → LIST_REL R c d → LIST_REL R (a ++ c) (b ++ d) := by
  hol4 ⟨⟩ (intro h h2
  \\ (induction a generalizing b with
      | nil => ?_
      | cons x a ih => ?_)
  >- ((cases b)
      \\ (all_goals simp_all [LIST_REL]))
  \\ (cases b with
      | nil => simp [LIST_REL] at h
      | cons y b => ?_)
  \\ (simp only [LIST_REL, List.cons_append] at h ⊢)
  \\ (exact ⟨h.1, ih b h.2⟩))

/- HOL4: helper -/
theorem step_preservation_rel_reverse {α β : Type} (R : α → β → Prop) (a : List α) (b : List β) :
    LIST_REL R a b → LIST_REL R (REVERSE a) (REVERSE b) := by
  hol4 ⟨⟩ (intro h
  \\ (induction a generalizing b with
      | nil => ?_
      | cons x a ih => ?_)
  >- ((cases b)
      \\ (all_goals simp_all [LIST_REL]))
  \\ (cases b with
      | nil => simp [LIST_REL] at h
      | cons y b => ?_)
  \\ (simp only [LIST_REL, REVERSE, List.reverse_cons] at h ⊢)
  \\ (exact step_preservation_rel_append R _ _ _ _ (ih b h.2) (by (simp [LIST_REL, h.1]))))

/- HOL4: helper -/
theorem step_preservation_every (P : val → Prop) (l : List val) : (∀ (x : val), x ∈ l → P x) → EVERY P l := by
  hol4 ⟨⟩ (intro h
  \\ (induction l with
      | nil => exact trivial
      | cons a l ih => exact ⟨h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))⟩))

/- HOL4: helper -/
theorem step_preservation_every_reverse (P : val → Prop) (w : val) (vs : List val) :
    P w → (∀ (x : val), x ∈ vs → P x) → EVERY P (REVERSE (w :: vs)) := by
  hol4 ⟨⟩ (intro h1 h2
  \\ (refine step_preservation_every P _ (fun x hx => ?_))
  \\ (simp only [REVERSE, List.mem_reverse, List.mem_cons] at hx)
  \\ (rcases hx with rfl | hx)
  >- (exact h1)
  \\ (exact h2 x hx))

/- HOL4: helper -/
theorem step_preservation_t0 : strcat (implode (lit "t")) (num_to_str 0) = implode (lit "t0") := by
  hol4 ⟨⟩ (simp_ [strcat_thm, num_to_str_thm]
  \\ (simp [HOL.num_to_dec_string, HOL.n2s, HOL.n2l, HOL.lit, HOL.HEX])
  \\ (simp [show "t".toList = ['t'] from (by decide), show "t0".toList = ['t', '0'] from (by decide)])
  \\ rfl)

/- HOL4: helper -/
theorem step_preservation_var_not_runtime (x : mlstring) : ¬MEM (strcat (implode (lit "var")) x) scheme_runtime_funs := by
  hol4 ⟨⟩ (simp_ [scheme_runtime_funs_def, strcat_thm]
  \\ (simp (config := {decide := true}) [HOL.lit, show "sadd".toList = ['s', 'a', 'd', 'd'] from (by decide), show "smul".toList = ['s', 'm', 'u', 'l'] from (by decide), show "sminus".toList = ['s', 'm', 'i', 'n', 'u', 's'] from (by decide), show "seqv".toList = ['s', 'e', 'q', 'v'] from (by decide), show "cons".toList = ['c', 'o', 'n', 's'] from (by decide), show "car".toList = ['c', 'a', 'r'] from (by decide), show "cdr".toList = ['c', 'd', 'r'] from (by decide), show "isnull".toList = ['i', 's', 'n', 'u', 'l', 'l'] from (by decide), show "ispair".toList = ['i', 's', 'p', 'a', 'i', 'r'] from (by decide), show "throw".toList = ['t', 'h', 'r', 'o', 'w'] from (by decide), show "allocate_list".toList = ['a', 'l', 'l', 'o', 'c', 'a', 't', 'e', '_', 'l', 'i', 's', 't'] from (by decide), show "callcc".toList = ['c', 'a', 'l', 'l', 'c', 'c'] from (by decide), show "app".toList = ['a', 'p', 'p'] from (by decide), show "var".toList = ['v', 'a', 'r'] from (by decide)]))

/- HOL4: helper -/
theorem step_preservation_scheme_env_binds (mlenv : sem_env v) (l : List (mlstring × semanticPrimitives.v)) :
    (∀ (p : mlstring × semanticPrimitives.v), p ∈ l → ¬MEM p.1 scheme_runtime_funs) → scheme_env mlenv →
      scheme_env { mlenv with v := «namespace».nsAppend («namespace».Bind l []) (sem_env.v mlenv) } := by
  hol4 ⟨⟩ (intro h hs
  \\ (induction l with
      | nil => ?_
      | cons a l ih => ?_)
  >- ((cases mlenv with | mk ev ec => ?_)
   \\ (cases ev)
   \\ (exact hs))
  \\ (have h1 := ih (fun p hp => h p (List.mem_cons_of_mem a hp)))
  \\ (have e : ∀ (ns : «namespace».namespace mlstring mlstring v), «namespace».nsAppend («namespace».Bind (a :: l) []) ns = «namespace».nsBind a.1 a.2 («namespace».nsAppend («namespace».Bind l []) ns) := fun ⟨_, _⟩ => rfl)
  \\ (rw [e, scheme_env_sub mlenv _ a.1 a.2 (h a List.mem_cons_self)])
  \\ (exact h1))

/- HOL4: helper -/
theorem step_preservation_lookup_binds (mlenv : sem_env v) (l : List (mlstring × semanticPrimitives.v)) (y : mlstring) :
    (∀ (p : mlstring × semanticPrimitives.v), p ∈ l → ¬y = p.1) →
      «namespace».nsLookup («namespace».nsAppend («namespace».Bind l []) (sem_env.v mlenv)) («namespace».Short y) =
        «namespace».nsLookup (sem_env.v mlenv) («namespace».Short y) := by
  hol4 ⟨⟩ (intro h
  \\ (induction l with
      | nil => ?_
      | cons a l ih => ?_)
  >- ((cases mlenv with | mk ev ec => ?_)
   \\ (cases ev)
   \\ rfl)
  \\ (have e : ∀ (ns : «namespace».namespace mlstring mlstring v), «namespace».nsAppend («namespace».Bind (a :: l) []) ns = «namespace».nsBind a.1 a.2 («namespace».nsAppend («namespace».Bind l []) ns) := fun ⟨_, _⟩ => rfl)
  \\ (cases mlenv with | mk ev ec => ?_)
  \\ (have h1 := ih (fun p hp => h p (List.mem_cons_of_mem a hp)))
  \\ (rw [e, step_preservation_lookup_bind { v := «namespace».nsAppend («namespace».Bind l []) ev, c := ec } a.1 y a.2, if_neg (h a List.mem_cons_self)])
  \\ (exact h1))

/- HOL4: helper -/
theorem step_preservation_keys (xs : List mlstring) (l : Nat) (p : mlstring × semanticPrimitives.v) :
    p ∈ REVERSE (MAP (fun (p : mlstring × Nat) => (strcat (implode (lit "var")) (Prod.fst p), Loc True (l + Prod.snd p))) (ZIP (xs, GENLIST I (LENGTH xs)))) →
      ∃ x, p.1 = strcat (implode (lit "var")) x := by
  hol4 ⟨⟩ (intro hp
  \\ (simp only [REVERSE, MAP, List.mem_reverse, List.mem_map] at hp)
  \\ (obtain ⟨q, _, rfl⟩ := hp)
  \\ (exact ⟨q.1, rfl⟩))

/- HOL4: helper -/
theorem step_preservation_preinit (mlenv : sem_env v) (xs : List mlstring) (l : Nat) (kv : v) :
    scheme_env mlenv → «namespace».nsLookup (sem_env.v mlenv) («namespace».Short (implode (lit "k"))) = some kv →
      scheme_env (letpreinit_mlenv mlenv xs l) ∧
        «namespace».nsLookup (sem_env.v (letpreinit_mlenv mlenv xs l)) («namespace».Short (implode (lit "k"))) = some kv := by
  hol4 ⟨⟩ (intro hs hk
  \\ (unfold letpreinit_mlenv)
  \\ (refine ⟨step_preservation_scheme_env_binds mlenv _ (fun p hp => ?_) hs, (step_preservation_lookup_binds mlenv _ _ (fun p hp => ?_)).trans hk⟩)
  >- ((obtain ⟨x, hx⟩ := step_preservation_keys xs l p hp)
      \\ (rw [hx])
      \\ (exact step_preservation_var_not_runtime x))
  \\ (obtain ⟨x, hx⟩ := step_preservation_keys xs l p hp)
  \\ (rw [hx])
  \\ (intro h)
  \\ (exact (step_preservation_names (implode (lit "k")) (Or.inl rfl)).2 x h))

/- HOL4: helper -/
theorem step_preservation_preinit_rel (store : List store_entry) (refs : List (store_v v)) (n : Nat) :
    LIST_REL store_entry_rel store refs →
      LIST_REL store_entry_rel (APPEND store (GENLIST (K (store_entry.Mut none)) n))
        (APPEND refs (GENLIST (K (Refv (Conv (some (scheme_typestamp (implode (lit "None")))) []))) n)) := by
  hol4 ⟨⟩ (intro h
  \\ (refine step_preservation_rel_append _ _ _ _ _ h ?_)
  \\ (induction n with
      | zero => exact trivial
      | succ n ih => ?_)
  \\ (simp_ [GENLIST, SNOC_APPEND])
  \\ (exact step_preservation_rel_append _ _ _ _ _ ih ⟨store_entry_rel.rule1, trivial⟩))

/- HOL4: helper -/
theorem step_preservation_lex_Letrecstar (start : Nat) (env : fmap mlstring Nat) (env' : fmap mlstring Nat) (bs : List (mlstring × scheme_ast.exp)) (b : scheme_ast.exp) :
    lex_sim_order (start, e_or_v.Exp env' (scheme_ast.exp.Begin (MAP (fun (x, x_1) => scheme_ast.exp.Set x x_1) bs) b))
      (start + 0, e_or_v.Exp env (scheme_ast.exp.Letrecstar bs b)) := by
  hol4 ⟨⟩ (have h : ∀ (bs : List (mlstring × scheme_ast.exp)), exp_size (scheme_ast.exp.Begin (MAP (fun (x, x_1) => scheme_ast.exp.Set x x_1) bs) b) = exp_size (scheme_ast.exp.Letrecstar bs b) := (by
      intro bs
      induction bs with
      | nil => simp [exp_size, list_size]
      | cons a bs ih => simp [exp_size, list_size, pair_size, MAP] at ih ⊢
                        omega)
  \\ (simp [lex_sim_order, lex_scheme_exp_order, HOL.LEX, HOL.inv_image, h]))

/- HOL4: helper -/
theorem step_preservation_rel_length {α β : Type} (R : α → β → Prop) (a : List α) (b : List β) :
    LIST_REL R a b → LENGTH a = LENGTH b := by
  hol4 ⟨⟩ (intro h
  \\ (induction a generalizing b with
      | nil => ?_
      | cons x a ih => ?_)
  >- ((cases b)
      \\ (all_goals simp_all [LIST_REL]))
  \\ (cases b with
      | nil => simp [LIST_REL] at h
      | cons y b => ?_)
  \\ (simp only [LIST_REL] at h)
  \\ (simp [LENGTH, ih b h.2]))

/- HOL4: helper -/
theorem step_preservation_valid_LetinitK (store : List store_entry) (env : fmap mlstring Nat) (xvs : List (mlstring × val)) (x : mlstring) (bs : List (mlstring × scheme_ast.exp)) (b : scheme_ast.exp) (ks : List (fmap mlstring Nat × cont)) (w : val) :
    valid_state store ((env, cont.LetinitK xvs x bs b) :: ks) (e_or_v.Val w) →
      EVERY (FDOM env) (MAP Prod.fst ((x, w) :: xvs)) ∧ EVERY (valid_val store) (MAP Prod.snd ((x, w) :: xvs)) ∧ can_lookup env store := by
  hol4 ⟨⟩ (intro h
  \\ (cases h with | rule1 _ h => ?_)
  \\ (have h1 := h.1)
  \\ (have h2 := h.2.1)
  \\ (cases h2)
  \\ (refine ⟨⟨by assumption, by assumption⟩, ⟨h1, step_preservation_every _ _ (by assumption)⟩, by assumption⟩))

/- HOL4: helper -/
theorem step_preservation_length_zip (xs : List mlstring) (ys : List ast.exp) :
    LENGTH xs = LENGTH ys → LENGTH (ZIP (xs, ys)) = LENGTH ys := by
  hol4 ⟨⟩ (intro h
  \\ (induction xs generalizing ys with
      | nil => ?_
      | cons a xs ih => ?_)
  >- ((cases ys)
      \\ (all_goals simp_all [HOL.ZIP]))
  \\ (cases ys with
      | nil => simp at h
      | cons b ys => ?_)
  \\ (have h1 := ih ys (by simpa using h))
  \\ (simpa [HOL.ZIP] using h1))

/- HOL4: helper -/
theorem step_preservation_len (xvs : List (mlstring × val)) (ts : List mlstring) (mlvs : List v) :
    LENGTH (MAP Prod.snd xvs) = LENGTH mlvs → LENGTH ts = LENGTH mlvs → LENGTH (MAP Prod.fst xvs) = LENGTH (MAP (Ident ∘ «namespace».Short) ts) := by
  hol4 ⟨⟩ (intro h1 h2
  \\ (simp [LENGTH, MAP] at h1 h2 ⊢)
  \\ omega)

/- HOL4: helper (case Exception of step_preservation) -/
theorem step_preservation_Exception {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (s : mlstring) :
    step (store, ks, (e_or_v.Exception s)) = (store', ks', e') ∧
        valid_state store ks (e_or_v.Exception s) ∧
          cont_rel ks kv ∧ cps_rel st (e_or_v.Exception s) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ks, (e_or_v.Exception s)) → lex_sim_order (start, e') (start + ck, (e_or_v.Exception s)))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule step_preservation_cps_Exception
  \\ strip_tac
  \\ gvs [step_def]
  \\ refine ⟨0, st, mlenv, k, Closure scheme_to_cake_env (implode (lit "t")) (Ident («namespace».Short (implode (lit "t")))), Con (some («namespace».Short (implode (lit "Ex")))) [ast.Lit (StrLit s)], ?_⟩
  \\ simp_ [terminating_state_def, Once cps_rel.rule3, Once cont_rel_cases, basis_scheme_env])

/- HOL4: helper (case Lit of step_preservation) -/
theorem step_preservation_Lit {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (l : scheme_ast.lit) :
    step (store, ks, (e_or_v.Exp env (scheme_ast.exp.Lit l))) = (store', ks', e') ∧
        valid_state store ks (e_or_v.Exp env (scheme_ast.exp.Lit l)) ∧
          cont_rel ks kv ∧ cps_rel st (e_or_v.Exp env (scheme_ast.exp.Lit l)) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ks, (e_or_v.Exp env (scheme_ast.exp.Lit l))) → lex_sim_order (start, e') (start + ck, (e_or_v.Exp env (scheme_ast.exp.Lit l))))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule step_preservation_cps_Exp
  \\ strip_tac
  \\ obtain ⟨mlv, hv, he⟩ := step_preservation_lit (ffi := ffi) mlenv l (by assumption)
  \\ gvs [step_def, cps_transform_def]
  \\ refine ⟨0, st, mlenv, implode (lit "k"), kv, App Opapp [Ident («namespace».Short (implode (lit "k"))), scheme_to_cake.lit_to_ml_val l], fun start => ⟨?_, fun _ => step_preservation_lex_Val start _ _ _⟩, ?_, cps_rel.rule1 st mlenv _ kv mlv _ _ ⟨hv, he, ?_⟩, ?_, rfl⟩
  \\ gvs [Nat.add_comm])

/- HOL4: helper (case Ident of step_preservation) -/
theorem step_preservation_Ident {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (x : mlstring) :
    step (store, ks, (e_or_v.Exp env (scheme_ast.exp.Ident x))) = (store', ks', e') ∧
        valid_state store ks (e_or_v.Exp env (scheme_ast.exp.Ident x)) ∧
          cont_rel ks kv ∧ cps_rel st (e_or_v.Exp env (scheme_ast.exp.Ident x)) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ks, (e_or_v.Exp env (scheme_ast.exp.Ident x))) → lex_sim_order (start, e') (start + ck, (e_or_v.Exp env (scheme_ast.exp.Ident x))))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (intro ⟨hstep, hvalid, hcont, hcps, hrefs⟩
  \\ (obtain ⟨hk, hs, he, rfl⟩ := (step_preservation_cps_Exp _ _ _ _ _ _ _ hcps))
  \\ (cases hvalid with | rule2 _ _ hval => ?_)
  \\ (have hx : FDOM env x := (by simpa [scheme_ast.static_scope] using hval.1))
  \\ (obtain ⟨hlv, hl1, hl2, vo, hm, hrel⟩ := (step_preservation_var (ffi := ffi) env mlenv store st.refs x he hval.2.2.1 hx hrefs))
  \\ (have hc := (step_preservation_env_c mlenv hs))
  \\ (simp [step, hm, scheme_semantics.mut_entry] at hstep)
  \\ (obtain ⟨rfl, rfl, rfl⟩ := hstep)
  \\ (generalize hsv : EL (FAPPLY env x) st.refs = sv at hrel)
  \\ (cases hrel with
      | rule1 => ?_
      | rule2 mlv val hv => ?_)
  >- ((rw [show scheme_typestamp (implode (lit "None")) = TypeStamp (implode (lit "None")) 2 0 from (by simp [scheme_typestamp_eq])] at hsv)
   \\ refine ⟨0, st, mlenv, implode (lit "k"), kv, Con (some («namespace».Short (implode (lit "Ex")))) [ast.Lit (StrLit (implode (lit "Letrec variable touched")))], fun start => ⟨?_, fun _ => step_preservation_lex_Exn start _ _ _⟩, hcont, cps_rel.rule3 st mlenv kv _ _ hc, hrefs, rfl⟩
   \\ (simp only [cps_transform, Nat.add_zero])
   \\ (exact step_preservation_eval_None _ mlenv x _ _ _ hc hlv hl2 hsv))
  \\ (rw [show scheme_typestamp (implode (lit "Some")) = TypeStamp (implode (lit "Some")) 2 1 from (by simp [scheme_typestamp_eq])] at hsv)
  \\ obtain ⟨env1, henv1⟩ : ∃ env1, env1 = { mlenv with v := «namespace».nsBind (implode (lit "t")) mlv (sem_env.v mlenv) } := ⟨_, rfl⟩
  \\ refine ⟨0, st, env1, implode (lit "k"), kv, App Opapp [Ident («namespace».Short (implode (lit "k"))), Ident («namespace».Short (implode (lit "t")))], fun start => ⟨?_, fun _ => step_preservation_lex_Val start _ _ _⟩, hcont, cps_rel.rule1 st env1 _ kv mlv _ _ ⟨hv, fun st => var_trivial_eval env1 st _ mlv (henv1 ▸ step_preservation_lookup_same mlenv _ _), (by simp [henv1, step_preservation_lookup_bind, hk, step_preservation_neq.1])⟩, hrefs, rfl⟩
  \\ (simp only [cps_transform, Nat.add_zero, henv1])
  \\ (exact step_preservation_eval_Some _ mlenv x _ _ _ _ hc hlv hl2 hsv))

/- HOL4: helper (case Lambda of step_preservation) -/
theorem step_preservation_Lambda {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (xs : List mlstring) (xp : Option mlstring) (b : scheme_ast.exp) :
    step (store, ks, (e_or_v.Exp env (scheme_ast.exp.Lambda xs xp b))) = (store', ks', e') ∧
        valid_state store ks (e_or_v.Exp env (scheme_ast.exp.Lambda xs xp b)) ∧
          cont_rel ks kv ∧ cps_rel st (e_or_v.Exp env (scheme_ast.exp.Lambda xs xp b)) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ks, (e_or_v.Exp env (scheme_ast.exp.Lambda xs xp b))) → lex_sim_order (start, e') (start + ck, (e_or_v.Exp env (scheme_ast.exp.Lambda xs xp b))))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule step_preservation_cps_Exp
  \\ strip_tac
  \\ (obtain ⟨_, hProc, _⟩ := (@cons_trivial_eval_2 ffi _))
  \\ gvs [step_def, cps_transform_def]
  \\ refine ⟨0, st, mlenv, implode (lit "k"), kv, _, fun start => ⟨by (simp only [Nat.add_zero]), fun _ => step_preservation_lex_Val start _ _ _⟩, by assumption, cps_rel.rule1 st mlenv _ kv (Conv (some (TypeStamp (implode (lit "Proc")) 4 7)) [Closure mlenv (implode (lit "k")) (Fun (implode (lit "ts")) (proc_ml xs xp (cps_transform b (implode (lit "k")))))]) _ _ ⟨?_, fun st => hProc mlenv (Fun (implode (lit "k")) (Fun (implode (lit "ts")) (proc_ml xs xp (cps_transform b (implode (lit "k")))))) _ st (by assumption) (fun st => ?_), by assumption⟩, by assumption, rfl⟩
  >- (rw [ml_v_vals_cases]
   \\ exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, mlenv, env, xp, xs, rfl, rfl, by assumption, by assumption⟩)))))
  \\ (simp_ [evaluate_def]))

/- HOL4: helper (case Cond of step_preservation) -/
theorem step_preservation_Cond {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (c : scheme_ast.exp) (t : scheme_ast.exp) (f : scheme_ast.exp) :
    step (store, ks, (e_or_v.Exp env (scheme_ast.exp.Cond c t f))) = (store', ks', e') ∧
        valid_state store ks (e_or_v.Exp env (scheme_ast.exp.Cond c t f)) ∧
          cont_rel ks kv ∧ cps_rel st (e_or_v.Exp env (scheme_ast.exp.Cond c t f)) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ks, (e_or_v.Exp env (scheme_ast.exp.Cond c t f))) → lex_sim_order (start, e') (start + ck, (e_or_v.Exp env (scheme_ast.exp.Cond c t f))))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule step_preservation_cps_Exp
  \\ strip_tac
  \\ gvs [step_def, cps_transform_def]
  \\ obtain ⟨clos, hc⟩ : ∃ clos, clos = Closure mlenv (implode (lit "t")) (Mat (Ident («namespace».Short (implode (lit "t")))) [(Pcon (some («namespace».Short (implode (lit "SBool")))) [Pcon (some («namespace».Short (implode (lit "False")))) []], cps_transform f (implode (lit "k"))), (Pany, cps_transform t (implode (lit "k")))]) := ⟨_, rfl⟩
  \\ (obtain ⟨hs, he⟩ := (step_preservation_bind_name env mlenv (implode (lit "k")) clos (Or.inl rfl) (by assumption) (by assumption)))
  \\ refine ⟨0, st, { mlenv with v := «namespace».nsBind (implode (lit "k")) clos (sem_env.v mlenv) }, implode (lit "k"), clos, cps_transform c (implode (lit "k")), fun start => ⟨?_, fun _ => step_preservation_lex_Exp start env (scheme_ast.exp.Cond c t f) env c ?_⟩, ?_, cps_rel.rule2 st c _ _ env _ ⟨?_, hs, he⟩, ?_, rfl⟩
  >- (simp [step_preservation_eval_Let, hc])
  >- (simp [exp_size]
      \\ omega)
  >- (rw [cont_rel_cases]
   \\ exact Or.inr (Or.inl ⟨mlenv, f, ks, kv, env, t, rfl, hc, by assumption, by assumption, by assumption, by assumption⟩))
  >- (simp [step_preservation_lookup_bind])
  \\ assumption)

/- HOL4: helper (case Apply of step_preservation) -/
theorem step_preservation_Apply {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (fn : scheme_ast.exp) (args : List scheme_ast.exp) :
    step (store, ks, (e_or_v.Exp env (scheme_ast.exp.Apply fn args))) = (store', ks', e') ∧
        valid_state store ks (e_or_v.Exp env (scheme_ast.exp.Apply fn args)) ∧
          cont_rel ks kv ∧ cps_rel st (e_or_v.Exp env (scheme_ast.exp.Apply fn args)) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ks, (e_or_v.Exp env (scheme_ast.exp.Apply fn args))) → lex_sim_order (start, e') (start + ck, (e_or_v.Exp env (scheme_ast.exp.Apply fn args))))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule step_preservation_cps_Exp
  \\ strip_tac
  \\ gvs [step_def, cps_transform_def]
  \\ (refine step_preservation_push _ _ _ _ _ _ _ _ _ _ (by assumption) (by assumption) ?_ (by assumption) ?_)
  >- (rw [cont_rel_cases]
   \\ exact Or.inr (Or.inr (Or.inl ⟨mlenv, args, _, ks, kv, env, rfl, rfl, by assumption, by assumption, rfl, by assumption, by assumption⟩)))
  \\ (simp [exp_size])
  \\ omega)

/- HOL4: helper (case Begin of step_preservation) -/
theorem step_preservation_Begin {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (es : List scheme_ast.exp) (b : scheme_ast.exp) :
    step (store, ks, (e_or_v.Exp env (scheme_ast.exp.Begin es b))) = (store', ks', e') ∧
        valid_state store ks (e_or_v.Exp env (scheme_ast.exp.Begin es b)) ∧
          cont_rel ks kv ∧ cps_rel st (e_or_v.Exp env (scheme_ast.exp.Begin es b)) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ks, (e_or_v.Exp env (scheme_ast.exp.Begin es b))) → lex_sim_order (start, e') (start + ck, (e_or_v.Exp env (scheme_ast.exp.Begin es b))))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule step_preservation_cps_Exp
  \\ strip_tac
  \\ rcases es with _ | ⟨a, es⟩
  >- (gvs [step_def, cps_transform_def]
   \\ refine ⟨0, st, mlenv, implode (lit "k"), kv, cps_transform b (implode (lit "k")), fun start => ⟨?_, fun _ => step_preservation_lex_Exp start env _ env b ?_⟩, by assumption, cps_rel.rule2 st b _ _ env _ ⟨by assumption, by assumption, by assumption⟩, by assumption, rfl⟩
   >- (simp [cps_transform_seq])
   \\ (simp [exp_size])
   \\ omega)
  \\ gvs [step_def, cps_transform_def]
  \\ (simp only [cps_transform_seq])
  \\ (refine step_preservation_push _ _ _ _ _ _ _ _ _ _ (by assumption) (by assumption) ?_ (by assumption) ?_)
  >- (rw [cont_rel_cases]
   \\ exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, mlenv, es, _, ks, kv, env, rfl, rfl, by assumption, by assumption, rfl, by assumption, by assumption⟩)))))
  \\ (simp [exp_size, list_size])
  \\ omega)

/- HOL4: helper (case Set of step_preservation) -/
theorem step_preservation_Set {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (x : mlstring) (b : scheme_ast.exp) :
    step (store, ks, (e_or_v.Exp env (scheme_ast.exp.Set x b))) = (store', ks', e') ∧
        valid_state store ks (e_or_v.Exp env (scheme_ast.exp.Set x b)) ∧
          cont_rel ks kv ∧ cps_rel st (e_or_v.Exp env (scheme_ast.exp.Set x b)) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ks, (e_or_v.Exp env (scheme_ast.exp.Set x b))) → lex_sim_order (start, e') (start + ck, (e_or_v.Exp env (scheme_ast.exp.Set x b))))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ drule step_preservation_cps_Exp
  \\ strip_tac
  \\ gvs [step_def, cps_transform_def]
  \\ (refine step_preservation_push _ _ _ _ _ _ _ _ _ _ (by assumption) (by assumption) ?_ (by assumption) ?_)
  >- (rw [cont_rel_cases]
   \\ exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mlenv, _, ks, kv, env, x, rfl, rfl, by assumption, by assumption, rfl, by assumption, by assumption⟩))))))
  \\ (simp [exp_size])
  \\ omega)

/- HOL4: helper (case Letrec of step_preservation) -/
theorem step_preservation_Letrec {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (bs : List (mlstring × scheme_ast.exp)) (b : scheme_ast.exp) :
    step (store, ks, (e_or_v.Exp env (scheme_ast.exp.Letrec bs b))) = (store', ks', e') ∧
        valid_state store ks (e_or_v.Exp env (scheme_ast.exp.Letrec bs b)) ∧
          cont_rel ks kv ∧ cps_rel st (e_or_v.Exp env (scheme_ast.exp.Letrec bs b)) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ks, (e_or_v.Exp env (scheme_ast.exp.Letrec bs b))) → lex_sim_order (start, e') (start + ck, (e_or_v.Exp env (scheme_ast.exp.Letrec bs b))))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (intro ⟨hstep, hvalid, hcont, hcps, hrefs⟩
  \\ (obtain ⟨hk, hs, he, rfl⟩ := (step_preservation_cps_Exp _ _ _ _ _ _ _ hcps))
  \\ (rcases bs with _ | ⟨⟨x, a⟩, bs⟩)
  >- ((simp only [step, Prod.mk.injEq] at hstep)
      \\ (obtain ⟨rfl, rfl, rfl⟩ := hstep)
      \\ refine ⟨0, st, mlenv, implode (lit "k"), kv, cps_transform b (implode (lit "k")), fun start => ⟨?_, fun _ => step_preservation_lex_Exp start env _ env b ?_⟩, hcont, cps_rel.rule2 st b _ _ env _ ⟨hk, hs, he⟩, hrefs, rfl⟩
      >- (simp [cps_transform, cps_transform_letinit, letpreinit_ml, letinit_ml, MAP])
      \\ (simp [exp_size, list_size])
      \\ omega)
  \\ (simp only [step, scheme_semanticsProps.letrec_preinit_APPEND, Prod.mk.injEq] at hstep)
  \\ (obtain ⟨rfl, rfl, rfl⟩ := hstep)
  \\ (have hlen := (step_preservation_rel_length _ _ _ hrefs))
  \\ obtain ⟨xs, hxs⟩ : ∃ xs, xs = (x :: MAP Prod.fst bs) := ⟨_, rfl⟩
  \\ (have hxs' : MAP Prod.fst ((x, a) :: bs) = xs := (hxs ▸ rfl))
  \\ (rw [hxs'])
  \\ (have hp := (step_preservation_preinit mlenv xs (LENGTH st.refs) kv hs hk))
  \\ obtain ⟨env1, henv1⟩ : ∃ env1, env1 = (letpreinit_mlenv mlenv xs (LENGTH st.refs)) := ⟨_, rfl⟩
  \\ (have he1 := (letpreinit_env_rel mlenv xs env (LENGTH st.refs) he))
  \\ (rw [← henv1] at hp he1)
  \\ obtain ⟨clos, hclos⟩ : ∃ clos, clos = (Closure env1 (implode (lit "t0")) (cps_transform_letinit [(x, Ident («namespace».Short (implode (lit "t0"))))] bs b (implode (lit "k")))) := ⟨_, rfl⟩
  \\ (have hb := (step_preservation_bind_name (letrec_preinit_env env xs (LENGTH st.refs)) env1 (implode (lit "k")) clos (Or.inl rfl) hp.1 he1))
  \\ refine ⟨0, { st with refs := APPEND st.refs (GENLIST (K (Refv (Conv (some (scheme_typestamp (implode (lit "None")))) []))) (LENGTH xs)) }, { env1 with v := «namespace».nsBind (implode (lit "k")) clos (sem_env.v env1) }, implode (lit "k"), clos, cps_transform a (implode (lit "k")), fun start => ⟨?_, fun _ => step_preservation_lex_Exp start env _ _ a ?_⟩, ?_, cps_rel.rule2 _ a _ clos (letrec_preinit_env env xs (LENGTH store)) _ ⟨step_preservation_lookup_same _ _ _, hb.1, (hlen.symm ▸ hb.2)⟩, step_preservation_preinit_rel _ _ _ hrefs, rfl⟩
  >- ((simp only [cps_transform, hxs', Nat.add_zero])
      \\ (refine (letpreinit_ml_eval _ _ mlenv _ hs).trans ?_)
      \\ (rw [← henv1])
      \\ (simp [cps_transform_letinit, hclos, step_preservation_t0, step_preservation_eval_Let]))
  >- ((simp [exp_size, list_size, pair_size])
      \\ omega)
  \\ (rw [cont_rel_cases])
  \\ (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨bs, b, env1, (cps_transform_letinit [(x, Ident («namespace».Short (implode (lit "t0"))))] bs b (implode (lit "k"))), ks, kv, [], (letrec_preinit_env env xs (LENGTH store)), implode (lit "t0"), [], x, [], rfl, hclos, hcont, hp.2, ?_, ?_, ?_, ?_, hp.1, ?_⟩))))))
  >- (simp [cps_app_ts])
  >- (simp [ZIP, MAP])
  >- (simp [LIST_REL, MAP])
  >- (simp [LIST_REL])
  \\ (rw [hlen])
  \\ (exact he1))

/- HOL4: helper (case Letrecstar of step_preservation) -/
theorem step_preservation_Letrecstar {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (bs : List (mlstring × scheme_ast.exp)) (b : scheme_ast.exp) :
    step (store, ks, (e_or_v.Exp env (scheme_ast.exp.Letrecstar bs b))) = (store', ks', e') ∧
        valid_state store ks (e_or_v.Exp env (scheme_ast.exp.Letrecstar bs b)) ∧
          cont_rel ks kv ∧ cps_rel st (e_or_v.Exp env (scheme_ast.exp.Letrecstar bs b)) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ks, (e_or_v.Exp env (scheme_ast.exp.Letrecstar bs b))) → lex_sim_order (start, e') (start + ck, (e_or_v.Exp env (scheme_ast.exp.Letrecstar bs b))))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (intro ⟨hstep, hvalid, hcont, hcps, hrefs⟩
  \\ (obtain ⟨hk, hs, he, rfl⟩ := (step_preservation_cps_Exp _ _ _ _ _ _ _ hcps))
  \\ (simp only [step, scheme_semanticsProps.letrec_preinit_APPEND, Prod.mk.injEq] at hstep)
  \\ (obtain ⟨rfl, rfl, rfl⟩ := hstep)
  \\ (have hlen := (step_preservation_rel_length _ _ _ hrefs))
  \\ (have hp := (step_preservation_preinit mlenv (MAP Prod.fst bs) (LENGTH st.refs) kv hs hk))
  \\ refine ⟨0, { st with refs := APPEND st.refs (GENLIST (K (Refv (Conv (some (scheme_typestamp (implode (lit "None")))) []))) (LENGTH (MAP Prod.fst bs))) }, letpreinit_mlenv mlenv (MAP Prod.fst bs) (LENGTH st.refs), implode (lit "k"), kv, cps_transform (scheme_ast.exp.Begin (MAP (fun (x, x_1) => scheme_ast.exp.Set x x_1) bs) b) (implode (lit "k")), fun start => ⟨?_, fun _ => step_preservation_lex_Letrecstar start _ _ _ _⟩, hcont, cps_rel.rule2 _ _ _ kv _ _ ⟨hp.2, hp.1, (hlen.symm ▸ letpreinit_env_rel mlenv (MAP Prod.fst bs) env (LENGTH st.refs) he)⟩, step_preservation_preinit_rel _ _ _ hrefs, rfl⟩
  \\ (simp only [cps_transform, Nat.add_zero])
  \\ (exact letpreinit_ml_eval _ _ mlenv _ hs))

/- HOL4: helper (case nil of step_preservation) -/
theorem step_preservation_nil {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (w : val) :
    step (store, ([] : List (fmap mlstring Nat × cont)), (e_or_v.Val w)) = (store', ks', e') ∧
        valid_state store ([] : List (fmap mlstring Nat × cont)) (e_or_v.Val w) ∧
          cont_rel ([] : List (fmap mlstring Nat × cont)) kv ∧ cps_rel st (e_or_v.Val w) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ([] : List (fmap mlstring Nat × cont)), (e_or_v.Val w)) → lex_sim_order (start, e') (start + ck, (e_or_v.Val w)))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (intro ⟨hstep, hvalid, hcont, hcps, hrefs⟩
  \\ (simp [step, scheme_semantics.«return»] at hstep)
  \\ (obtain ⟨rfl, rfl, rfl⟩ := hstep)
  \\ refine ⟨0, st, mlenv, k, kv, mle, fun start => ⟨?_, fun h => absurd ?_ h⟩, hcont, hcps, hrefs, rfl⟩
  >- (simp)
  \\ (simp_ [terminating_state_def]))

/- HOL4: helper (case CondK of step_preservation) -/
theorem step_preservation_CondK {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (k0 : List (fmap mlstring Nat × cont)) (w : val) (te : scheme_ast.exp) (fe : scheme_ast.exp) :
    step (store, ((env, cont.CondK te fe) :: k0), (e_or_v.Val w)) = (store', ks', e') ∧
        valid_state store ((env, cont.CondK te fe) :: k0) (e_or_v.Val w) ∧
          cont_rel ((env, cont.CondK te fe) :: k0) kv ∧ cps_rel st (e_or_v.Val w) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ((env, cont.CondK te fe) :: k0), (e_or_v.Val w)) → lex_sim_order (start, e') (start + ck, (e_or_v.Val w)))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (intro ⟨hstep, hvalid, hcont, hcps, hrefs⟩
  \\ (obtain ⟨mlv, ve, rfl, hv, hev, hk⟩ := (step_preservation_cps_Val _ _ _ _ _ _ hcps))
  \\ rw [cont_rel_cases] at hcont
  \\ (simp at hcont)
  \\ (obtain ⟨cenv, fe1, ks1, kvk, se, te1, ⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl, hks, hkk, hs, he⟩ := hcont)
  \\ hol_have (step (store, (env, cont.CondK te fe) :: k0, e_or_v.Val w) = (store, k0, e_or_v.Exp env (if w = val.SBool False then fe else te))) by_ (((by_cases hw : w = val.SBool False) \\ (simp [step, scheme_semantics.«return», hw])))
  \\ (rename_i hstep')
  \\ rw [hstep'] at hstep
  \\ (simp only [Prod.mk.injEq] at hstep)
  \\ (obtain ⟨rfl, rfl, rfl⟩ := hstep)
  \\ (have hb := (step_preservation_bind_name env cenv (implode (lit "t")) mlv (Or.inr (Or.inl rfl)) hs he))
  \\ refine ⟨1, st, { cenv with v := «namespace».nsBind (implode (lit "t")) mlv (sem_env.v cenv) }, implode (lit "k"), kvk, cps_transform (if w = val.SBool False then fe else te) (implode (lit "k")), fun start => ⟨?_, fun _ => step_preservation_lex_clock start 1 _ _ (by omega)⟩, hks, cps_rel.rule2 st _ _ kvk env _ ⟨?_, hb.1, hb.2⟩, hrefs, rfl⟩
  >- ((refine (step_preservation_eval_app st start mlenv cenv k _ _ ve mlv hev hk).trans ?_)
   \\ (refine (step_preservation_eval_CondK _ { cenv with v := «namespace».nsBind (implode (lit "t")) mlv (sem_env.v cenv) } w mlv _ _ hv (step_preservation_env_c cenv hs) (step_preservation_lookup_same cenv _ _)).trans ?_)
   \\ (by_cases hw : w = val.SBool False)
   \\ (simp [hw]))
  \\ (simp [step_preservation_lookup_bind, hkk, step_preservation_neq.1]))

/- HOL4: helper (case BeginK of step_preservation) -/
theorem step_preservation_BeginK {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (k0 : List (fmap mlstring Nat × cont)) (w : val) (es : List scheme_ast.exp) (b : scheme_ast.exp) :
    step (store, ((env, cont.BeginK es b) :: k0), (e_or_v.Val w)) = (store', ks', e') ∧
        valid_state store ((env, cont.BeginK es b) :: k0) (e_or_v.Val w) ∧
          cont_rel ((env, cont.BeginK es b) :: k0) kv ∧ cps_rel st (e_or_v.Val w) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ((env, cont.BeginK es b) :: k0), (e_or_v.Val w)) → lex_sim_order (start, e') (start + ck, (e_or_v.Val w)))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (intro ⟨hstep, hvalid, hcont, hcps, hrefs⟩
  \\ (obtain ⟨mlv, ve, rfl, hv, hev, hk⟩ := (step_preservation_cps_Val _ _ _ _ _ _ hcps))
  \\ rw [cont_rel_cases] at hcont
  \\ (simp at hcont)
  \\ (obtain ⟨b1, cenv, es1, inner, ks1, kvk, se, ⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl, hks, hkk, rfl, hs, he⟩ := hcont)
  \\ (have hb := (step_preservation_bind_name env cenv (implode (lit "_")) mlv (Or.inr (Or.inr rfl)) hs he))
  \\ (rcases es with _ | ⟨a, es⟩)
  >- ((simp [step, scheme_semantics.«return»] at hstep)
   \\ (obtain ⟨rfl, rfl, rfl⟩ := hstep)
   \\ refine ⟨1, st, { cenv with v := «namespace».nsBind (implode (lit "_")) mlv (sem_env.v cenv) }, implode (lit "k"), kvk, cps_transform b (implode (lit "k")), fun start => ⟨?_, fun _ => step_preservation_lex_clock start 1 _ _ (by omega)⟩, hks, cps_rel.rule2 st _ _ kvk env _ ⟨?_, hb.1, hb.2⟩, hrefs, rfl⟩
   >- ((refine (step_preservation_eval_app st start mlenv cenv k _ _ ve mlv hev hk).trans ?_)
    \\ (simp [cps_transform_seq]))
   \\ (simp [step_preservation_lookup_bind, hkk, step_preservation_neq.2]))
  \\ (simp [step, scheme_semantics.«return»] at hstep)
  \\ (obtain ⟨rfl, rfl, rfl⟩ := hstep)
  \\ obtain ⟨env1, henv1⟩ : ∃ env1, env1 = { cenv with v := «namespace».nsBind (implode (lit "_")) mlv (sem_env.v cenv) } := ⟨_, rfl⟩
  \\ (rw [← henv1] at hb)
  \\ obtain ⟨clos, hclos⟩ : ∃ clos, clos = Closure env1 (implode (lit "_")) (cps_transform_seq (implode (lit "k")) es b) := ⟨_, rfl⟩
  \\ (have hb2 := (step_preservation_bind_name env env1 (implode (lit "k")) clos (Or.inl rfl) hb.1 hb.2))
  \\ refine ⟨1, st, { env1 with v := «namespace».nsBind (implode (lit "k")) clos (sem_env.v env1) }, implode (lit "k"), clos, cps_transform a (implode (lit "k")), fun start => ⟨?_, fun _ => step_preservation_lex_clock start 1 _ _ (by omega)⟩, ?_, cps_rel.rule2 st _ _ clos env _ ⟨step_preservation_lookup_same _ _ _, hb2.1, hb2.2⟩, hrefs, rfl⟩
  >- ((refine (step_preservation_eval_app st start mlenv cenv k _ _ ve mlv hev hk).trans ?_)
      \\ (simp [henv1, hclos, cps_transform_seq, step_preservation_eval_Let]))
  \\ (rw [cont_rel_cases])
  \\ (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, env1, es, _, k0, kvk, env, rfl, hclos, hks, (by simp [henv1, step_preservation_lookup_bind, hkk, step_preservation_neq.2]), rfl, hb.1, hb.2⟩))))))

/- HOL4: helper (case SetK of step_preservation) -/
theorem step_preservation_SetK {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (k0 : List (fmap mlstring Nat × cont)) (w : val) (x : mlstring) :
    step (store, ((env, cont.SetK x) :: k0), (e_or_v.Val w)) = (store', ks', e') ∧
        valid_state store ((env, cont.SetK x) :: k0) (e_or_v.Val w) ∧
          cont_rel ((env, cont.SetK x) :: k0) kv ∧ cps_rel st (e_or_v.Val w) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ((env, cont.SetK x) :: k0), (e_or_v.Val w)) → lex_sim_order (start, e') (start + ck, (e_or_v.Val w)))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (intro ⟨hstep, hvalid, hcont, hcps, hrefs⟩
  \\ (obtain ⟨mlv, ve, rfl, hv, hev, hk⟩ := (step_preservation_cps_Val _ _ _ _ _ _ hcps))
  \\ rw [cont_rel_cases] at hcont
  \\ (simp at hcont)
  \\ (obtain ⟨cenv, inner, ks1, kvk, se, x1, ⟨⟨rfl, rfl⟩, rfl⟩, rfl, hks, hkk, rfl, hs, he⟩ := hcont)
  \\ (obtain ⟨hx, hcl⟩ := (step_preservation_valid_SetK _ _ _ _ _ hvalid))
  \\ (obtain ⟨hlv, hl1, hl2, vo, hm, hrel⟩ := (step_preservation_var (ffi := ffi) env cenv store st.refs x he hcl hx hrefs))
  \\ (simp [step, scheme_semantics.«return»] at hstep)
  \\ (obtain ⟨rfl, rfl, rfl⟩ := hstep)
  \\ (obtain ⟨cv, hcv⟩ := (step_preservation_Refv _ _ hrel))
  \\ (have hb := (step_preservation_bind_name env cenv (implode (lit "t")) mlv (Or.inr (Or.inl rfl)) hs he))
  \\ obtain ⟨env1, henv1⟩ : ∃ env1, env1 = { cenv with v := «namespace».nsBind (implode (lit "t")) mlv (sem_env.v cenv) } := ⟨_, rfl⟩
  \\ (rw [← henv1] at hb)
  \\ (obtain ⟨_, _, _, hWrong, _⟩ := (@cons_trivial_eval_2 ffi _))
  \\ refine ⟨1, { st with refs := LUPDATE (Refv (Conv (some (TypeStamp (implode (lit "Some")) 2 1)) [mlv])) (FAPPLY env x) st.refs }, env1, implode (lit "k"), kvk, App Opapp [Ident («namespace».Short (implode (lit "k"))), Con (some («namespace».Short (implode (lit "Wrong")))) [ast.Lit (StrLit (implode (lit "Unspecified")))]], fun start => ⟨?_, fun _ => step_preservation_lex_clock start 1 _ _ (by omega)⟩, hks, cps_rel.rule1 _ env1 _ kvk (Conv (some (TypeStamp (implode (lit "Wrong")) 4 5)) [Litv (StrLit (implode (lit "Unspecified")))]) _ _ ⟨?_, fun st => hWrong env1 (ast.Lit (StrLit (implode (lit "Unspecified")))) _ st hb.1 (fun st => lit_trivial_eval_2 env1 st _), (by simp [henv1, step_preservation_lookup_bind, hkk, step_preservation_neq.1])⟩, step_preservation_rel_lupdate _ _ _ _ _ hrefs (step_preservation_Some_rel mlv w hv), rfl⟩
  >- ((refine (step_preservation_eval_app st start mlenv cenv k _ _ ve mlv hev hk).trans ?_)
      \\ (rw [← henv1])
      \\ (simp only [refunc_set])
      \\ (refine step_preservation_eval_assign _ env1 x (FAPPLY env x) mlv cv _ (step_preservation_env_c _ hb.1) ?_ ?_ hl2 hcv)
      >- (simp [henv1, step_preservation_lookup_bind, hlv, step_preservation_not_t])
      \\ (simp [henv1, step_preservation_lookup_bind]))
  \\ (rw [ml_v_vals_cases])
  \\ (exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lit "Unspecified", rfl, rfl⟩)))))

/- HOL4: helper (case LetinitK of step_preservation) -/
theorem step_preservation_LetinitK {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (k0 : List (fmap mlstring Nat × cont)) (w : val) (xvs : List (mlstring × val)) (x : mlstring) (bs : List (mlstring × scheme_ast.exp)) (b : scheme_ast.exp) :
    step (store, ((env, cont.LetinitK xvs x bs b) :: k0), (e_or_v.Val w)) = (store', ks', e') ∧
        valid_state store ((env, cont.LetinitK xvs x bs b) :: k0) (e_or_v.Val w) ∧
          cont_rel ((env, cont.LetinitK xvs x bs b) :: k0) kv ∧ cps_rel st (e_or_v.Val w) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ((env, cont.LetinitK xvs x bs b) :: k0), (e_or_v.Val w)) → lex_sim_order (start, e') (start + ck, (e_or_v.Val w)))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (intro ⟨hstep, hvalid, hcont, hcps, hrefs⟩
  \\ (obtain ⟨mlv, ve, rfl, hv, hev, hk⟩ := (step_preservation_cps_Val _ _ _ _ _ _ hcps))
  \\ rw [cont_rel_cases] at hcont
  \\ (simp at hcont)
  \\ (obtain ⟨bs1, b1, cenv, inner, ks1, kvk, mlvs, se, t, ts, x1, xvs1, ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl⟩⟩, rfl⟩, rfl, hks, hkk, hts, rfl, hvs, hlts, hs, he⟩ := hcont)
  \\ (obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := (cps_app_ts_distinct t ts xvs hts))
  \\ (obtain ⟨hdom, hvals, hcl⟩ := (step_preservation_valid_LetinitK _ _ _ _ _ _ _ _ hvalid))
  \\ (have hb := (step_preservation_bind env cenv t mlv d7 d9 hs he))
  \\ obtain ⟨env1, henv1⟩ : ∃ env1, env1 = { cenv with v := «namespace».nsBind t mlv (sem_env.v cenv) } := ⟨_, rfl⟩
  \\ (rw [← henv1] at hb)
  \\ (rcases bs with _ | ⟨⟨x2, a⟩, bs⟩)
  >- ((simp only [step, scheme_semantics.«return», Prod.mk.injEq] at hstep)
   \\ (obtain ⟨h1, h2, h3⟩ := hstep)
   \\ (rw [← h1, ← h2, ← h3])
   \\ (have happ := (letinit_preservation st env1 (mlv :: mlvs) store env b k0 kvk ((x, w) :: xvs) (t :: ts) ⟨hdom, hvals, ⟨hv, hvs⟩, ⟨(henv1 ▸ step_preservation_lookup_same cenv t mlv), (henv1 ▸ step_preservation_rel_bind cenv t mlv ts mlvs hlts d1)⟩, hks, (by simp [henv1, step_preservation_lookup_bind, hkk, Ne.symm d4]), hb.1, hb.2, hcl, hrefs⟩))
   \\ (obtain ⟨ck, st', env2, k', kv', mle', hev2, hcont', hcps', hrefs', hffi⟩ := happ)
   \\ refine ⟨ck + 1, st', env2, k', kv', mle', fun start => ⟨?_, fun _ => step_preservation_lex_clock start _ _ _ (by omega)⟩, hcont', hcps', hrefs', hffi⟩
   \\ (refine (step_preservation_eval_app st (start + ck) mlenv cenv k _ _ ve mlv hev hk).trans ?_)
   \\ (rw [← henv1, Nat.add_comm start ck])
   \\ (have h3 := (hev2 start))
   \\ (simp only [cps_transform_letinit, ZIP, MAP, List.map_cons, List.zip_cons_cons, Function.comp] at h3 ⊢)
   \\ (exact h3))
  \\ (simp only [step, scheme_semantics.«return», Prod.mk.injEq] at hstep)
  \\ (obtain ⟨h1, h2, h3⟩ := hstep)
  \\ (rw [← h1, ← h2, ← h3])
  \\ (have hl1 := (step_preservation_rel_length _ _ _ hvs))
  \\ (have hl2 := (step_preservation_rel_length _ _ _ hlts))
  \\ (have hlen : LENGTH (MAP Prod.fst xvs) = LENGTH (MAP (Ident ∘ «namespace».Short) ts) := (step_preservation_len xvs ts mlvs hl1 hl2))
  \\ obtain ⟨tn, htn⟩ : ∃ tn, tn = (strcat (implode (lit "t")) (num_to_str (Nat.succ (LENGTH ts)))) := ⟨_, rfl⟩
  \\ obtain ⟨clos, hclos⟩ : ∃ clos, clos = (Closure env1 tn (cps_transform_letinit ((x2, Ident («namespace».Short tn)) :: (x, Ident («namespace».Short t)) :: ZIP (MAP Prod.fst xvs, MAP (Ident ∘ «namespace».Short) ts)) bs b (implode (lit "k")))) := ⟨_, rfl⟩
  \\ (have hb2 := (step_preservation_bind_name env env1 (implode (lit "k")) clos (Or.inl rfl) hb.1 hb.2))
  \\ refine ⟨1, st, { env1 with v := «namespace».nsBind (implode (lit "k")) clos (sem_env.v env1) }, implode (lit "k"), clos, cps_transform a (implode (lit "k")), fun start => ⟨?_, fun _ => step_preservation_lex_clock start 1 _ _ (by omega)⟩, ?_, cps_rel.rule2 st _ _ clos env _ ⟨step_preservation_lookup_same _ _ _, hb2.1, hb2.2⟩, hrefs, rfl⟩
  >- ((refine (step_preservation_eval_app st start mlenv cenv k _ _ ve mlv hev hk).trans ?_)
      \\ (rw [← henv1])
      \\ (simp only [cps_transform_letinit, step_preservation_eval_Let, List.length_cons, step_preservation_length_zip _ _ hlen, List.length_map, ← htn, ← hclos]))
  \\ (rw [cont_rel_cases])
  \\ (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨bs, b, env1, (cps_transform_letinit ((x2, Ident («namespace».Short tn)) :: (x, Ident («namespace».Short t)) :: ZIP (MAP Prod.fst xvs, MAP (Ident ∘ «namespace».Short) ts)) bs b (implode (lit "k"))), k0, kvk, mlv :: mlvs, env, tn, t :: ts, x2, (x, w) :: xvs, rfl, hclos, hks, ?_, ?_, ?_, ?_, ?_, hb.1, hb.2⟩))))))
  >- (simp [henv1, step_preservation_lookup_bind, hkk, Ne.symm d4])
  >- (simp [cps_app_ts, ← hts, htn])
  >- (simp [ZIP, MAP])
  >- (exact ⟨hv, hvs⟩)
  \\ (exact ⟨(henv1 ▸ step_preservation_lookup_same cenv t mlv), (henv1 ▸ step_preservation_rel_bind cenv t mlv ts mlvs hlts d1)⟩))

/- HOL4: helper (case ApplyK_NONE_cons of step_preservation) -/
theorem step_preservation_ApplyK_NONE_cons {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (k0 : List (fmap mlstring Nat × cont)) (w : val) (a : scheme_ast.exp) (es : List scheme_ast.exp) :
    step (store, ((env, cont.ApplyK none (a :: es)) :: k0), (e_or_v.Val w)) = (store', ks', e') ∧
        valid_state store ((env, cont.ApplyK none (a :: es)) :: k0) (e_or_v.Val w) ∧
          cont_rel ((env, cont.ApplyK none (a :: es)) :: k0) kv ∧ cps_rel st (e_or_v.Val w) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ((env, cont.ApplyK none (a :: es)) :: k0), (e_or_v.Val w)) → lex_sim_order (start, e') (start + ck, (e_or_v.Val w)))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (intro ⟨hstep, hvalid, hcont, hcps, hrefs⟩
  \\ (obtain ⟨mlv, ve, rfl, hv, hev, hk⟩ := (step_preservation_cps_Val _ _ _ _ _ _ hcps))
  \\ rw [cont_rel_cases] at hcont
  \\ (simp at hcont)
  \\ (obtain ⟨cenv, es1, inner, ks1, kvk, se, ⟨⟨rfl, rfl⟩, rfl⟩, rfl, hks, hkk, rfl, hs, he⟩ := hcont)
  \\ (simp only [step, scheme_semantics.«return»] at hstep)
  \\ (obtain ⟨rfl, rfl, rfl⟩ := hstep)
  \\ (have hb := (step_preservation_bind_name env cenv (implode (lit "t")) mlv (Or.inr (Or.inl rfl)) hs he))
  \\ obtain ⟨env1, henv1⟩ : ∃ env1, env1 = { cenv with v := «namespace».nsBind (implode (lit "t")) mlv (sem_env.v cenv) } := ⟨_, rfl⟩
  \\ (rw [← henv1] at hb)
  \\ obtain ⟨clos, hclos⟩ : ∃ clos, clos = (Closure env1 (implode (lit "t0")) (cps_transform_app (Ident («namespace».Short (implode (lit "t")))) [Ident («namespace».Short (implode (lit "t0")))] es (implode (lit "k")))) := ⟨_, rfl⟩
  \\ (have hb2 := (step_preservation_bind_name env env1 (implode (lit "k")) clos (Or.inl rfl) hb.1 hb.2))
  \\ refine ⟨1, st, { env1 with v := «namespace».nsBind (implode (lit "k")) clos (sem_env.v env1) }, implode (lit "k"), clos, cps_transform a (implode (lit "k")), fun start => ⟨?_, fun _ => step_preservation_lex_clock start 1 _ _ (by omega)⟩, ?_, cps_rel.rule2 st _ _ clos env _ ⟨step_preservation_lookup_same _ _ _, hb2.1, hb2.2⟩, hrefs, rfl⟩
  >- ((refine (step_preservation_eval_app st start mlenv cenv k _ _ ve mlv hev hk).trans ?_)
      \\ (rw [← henv1])
      \\ (simp [cps_transform_app, hclos, step_preservation_t0, step_preservation_eval_Let]))
  \\ (rw [cont_rel_cases])
  \\ (exact Or.inr (Or.inr (Or.inr (Or.inl ⟨env1, es, w, _, k0, kvk, mlv, [], env, implode (lit "t0"), [], [], rfl, hclos, hks, (by simp [henv1, step_preservation_lookup_bind, hkk, step_preservation_neq.1]), rfl, rfl, hv, (by simp [henv1, step_preservation_lookup_bind]), (by simp [LIST_REL]), (by simp [LIST_REL]), hb.1, hb.2⟩)))))

/- HOL4: helper (case ApplyK_SOME_cons of step_preservation) -/
theorem step_preservation_ApplyK_SOME_cons {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (k0 : List (fmap mlstring Nat × cont)) (w : val) (fn : val) (vs : List val) (a : scheme_ast.exp) (es : List scheme_ast.exp) :
    step (store, ((env, cont.ApplyK (some (fn, vs)) (a :: es)) :: k0), (e_or_v.Val w)) = (store', ks', e') ∧
        valid_state store ((env, cont.ApplyK (some (fn, vs)) (a :: es)) :: k0) (e_or_v.Val w) ∧
          cont_rel ((env, cont.ApplyK (some (fn, vs)) (a :: es)) :: k0) kv ∧ cps_rel st (e_or_v.Val w) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ((env, cont.ApplyK (some (fn, vs)) (a :: es)) :: k0), (e_or_v.Val w)) → lex_sim_order (start, e') (start + ck, (e_or_v.Val w)))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (intro ⟨hstep, hvalid, hcont, hcps, hrefs⟩
  \\ (obtain ⟨mlv, ve, rfl, hv, hev, hk⟩ := (step_preservation_cps_Val _ _ _ _ _ _ hcps))
  \\ rw [cont_rel_cases] at hcont
  \\ (simp at hcont)
  \\ (obtain ⟨cenv, es1, fn1, inner, ks1, kvk, mlfn, mlvs, se, t, ts, vs1, ⟨⟨rfl, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl, hks, hkk, hts, rfl, hfn, hlt, hvs, hlts, hs, he⟩ := hcont)
  \\ (obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := (cps_app_ts_distinct t ts vs hts))
  \\ (simp only [step, scheme_semantics.«return»] at hstep)
  \\ (obtain ⟨rfl, rfl, rfl⟩ := hstep)
  \\ (have hb := (step_preservation_bind env cenv t mlv d7 d9 hs he))
  \\ obtain ⟨env1, henv1⟩ : ∃ env1, env1 = { cenv with v := «namespace».nsBind t mlv (sem_env.v cenv) } := ⟨_, rfl⟩
  \\ (rw [← henv1] at hb)
  \\ obtain ⟨tn, htn⟩ : ∃ tn, tn = (strcat (implode (lit "t")) (num_to_str (Nat.succ (LENGTH ts)))) := ⟨_, rfl⟩
  \\ obtain ⟨clos, hclos⟩ : ∃ clos, clos = (Closure env1 tn (cps_transform_app (Ident («namespace».Short (implode (lit "t")))) (Ident («namespace».Short tn) :: Ident («namespace».Short t) :: List.map (Ident ∘ «namespace».Short) ts) es (implode (lit "k")))) := ⟨_, rfl⟩
  \\ (have hb2 := (step_preservation_bind_name env env1 (implode (lit "k")) clos (Or.inl rfl) hb.1 hb.2))
  \\ refine ⟨1, st, { env1 with v := «namespace».nsBind (implode (lit "k")) clos (sem_env.v env1) }, implode (lit "k"), clos, cps_transform a (implode (lit "k")), fun start => ⟨?_, fun _ => step_preservation_lex_clock start 1 _ _ (by omega)⟩, ?_, cps_rel.rule2 st _ _ clos env _ ⟨step_preservation_lookup_same _ _ _, hb2.1, hb2.2⟩, hrefs, rfl⟩
  >- ((refine (step_preservation_eval_app st start mlenv cenv k _ _ ve mlv hev hk).trans ?_)
      \\ (rw [← henv1])
      \\ (simp [cps_transform_app, hclos, htn, step_preservation_eval_Let]))
  \\ (rw [cont_rel_cases])
  \\ (exact Or.inr (Or.inr (Or.inr (Or.inl ⟨env1, es, fn, _, k0, kvk, mlfn, mlv :: mlvs, env, tn, t :: ts, w :: vs, rfl, hclos, hks, (by simp [henv1, step_preservation_lookup_bind, hkk, Ne.symm d4]), (by simp [cps_app_ts, ← hts, htn]), rfl, hfn, (by simp [henv1, step_preservation_lookup_bind, hlt, Ne.symm d3]), ⟨hv, hvs⟩, ⟨(henv1 ▸ step_preservation_lookup_same cenv t mlv), (henv1 ▸ step_preservation_rel_bind cenv t mlv ts mlvs hlts d1)⟩, hb.1, hb.2⟩)))))

/- HOL4: helper (case ApplyK_NONE_nil of step_preservation) -/
theorem step_preservation_ApplyK_NONE_nil {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (k0 : List (fmap mlstring Nat × cont)) (w : val) :
    step (store, ((env, cont.ApplyK none []) :: k0), (e_or_v.Val w)) = (store', ks', e') ∧
        valid_state store ((env, cont.ApplyK none []) :: k0) (e_or_v.Val w) ∧
          cont_rel ((env, cont.ApplyK none []) :: k0) kv ∧ cps_rel st (e_or_v.Val w) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ((env, cont.ApplyK none []) :: k0), (e_or_v.Val w)) → lex_sim_order (start, e') (start + ck, (e_or_v.Val w)))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (intro ⟨hstep, hvalid, hcont, hcps, hrefs⟩
  \\ (obtain ⟨mlv, ve, rfl, hv, hev, hk⟩ := (step_preservation_cps_Val _ _ _ _ _ _ hcps))
  \\ rw [cont_rel_cases] at hcont
  \\ (simp at hcont)
  \\ (obtain ⟨cenv, es1, inner, ks1, kvk, se, ⟨⟨rfl, rfl⟩, rfl⟩, rfl, hks, hkk, rfl, hs, he⟩ := hcont)
  \\ (obtain ⟨hvw, hvc⟩ := (step_preservation_valid_ApplyK_NONE _ _ _ _ _ hvalid))
  \\ (simp only [step, scheme_semantics.«return»] at hstep)
  \\ (have hb := (step_preservation_bind_name env cenv (implode (lit "t")) mlv (Or.inr (Or.inl rfl)) hs he))
  \\ obtain ⟨env1, henv1⟩ : ∃ env1, env1 = { cenv with v := «namespace».nsBind (implode (lit "t")) mlv (sem_env.v cenv) } := ⟨_, rfl⟩
  \\ (rw [← henv1] at hb)
  \\ (have happ := (application_preservation (α := Unit) (β := Unit) store store' env () w [] e' k0 ks' st (implode (lit "t")) mlv [] [] env1 (implode (lit "k")) kvk () ⟨hstep, hvw, (by simp [HOL.EVERY]), hvc, hks, hrefs, (by simp [henv1, step_preservation_lookup_bind, hkk, step_preservation_neq.1]), hv, (by simp [henv1, step_preservation_lookup_bind]), (by simp [LIST_REL]), (by simp [LIST_REL]), hb.1, hb.2⟩))
  \\ (obtain ⟨ck, st', env2, k', kv', mle', hev2, hcont', hcps', hrefs', hffi⟩ := happ)
  \\ refine ⟨ck + 1, st', env2, k', kv', mle', fun start => ⟨?_, fun _ => step_preservation_lex_clock start _ _ _ (by omega)⟩, hcont', hcps', hrefs', hffi⟩
  \\ (refine (step_preservation_eval_app st (start + ck) mlenv cenv k _ _ ve mlv hev hk).trans ?_)
  \\ (rw [← henv1])
  \\ (simp only [cps_transform_app, HOL.REVERSE, HOL.MAP, List.map_nil, List.reverse_nil] at hev2 ⊢)
  \\ (exact hev2 start))

/- HOL4: helper (case ApplyK_SOME_nil of step_preservation) -/
theorem step_preservation_ApplyK_SOME_nil {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e' : e_or_v) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) (env : fmap mlstring Nat) (k0 : List (fmap mlstring Nat × cont)) (w : val) (fn : val) (vs : List val) :
    step (store, ((env, cont.ApplyK (some (fn, vs)) []) :: k0), (e_or_v.Val w)) = (store', ks', e') ∧
        valid_state store ((env, cont.ApplyK (some (fn, vs)) []) :: k0) (e_or_v.Val w) ∧
          cont_rel ((env, cont.ApplyK (some (fn, vs)) []) :: k0) kv ∧ cps_rel st (e_or_v.Val w) k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ((env, cont.ApplyK (some (fn, vs)) []) :: k0), (e_or_v.Val w)) → lex_sim_order (start, e') (start + ck, (e_or_v.Val w)))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (intro ⟨hstep, hvalid, hcont, hcps, hrefs⟩
  \\ (obtain ⟨mlv, ve, rfl, hv, hev, hk⟩ := (step_preservation_cps_Val _ _ _ _ _ _ hcps))
  \\ rw [cont_rel_cases] at hcont
  \\ (simp at hcont)
  \\ (obtain ⟨cenv, es1, fn1, inner, ks1, kvk, mlfn, mlvs, se, t, ts, vs1, ⟨⟨rfl, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl, hks, hkk, hts, rfl, hfn, hlt, hvs, hlts, hs, he⟩ := hcont)
  \\ (obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := (cps_app_ts_distinct t ts vs hts))
  \\ (obtain ⟨hvw, hvf, hvvs, hvc⟩ := (step_preservation_valid_ApplyK_SOME _ _ _ _ _ _ _ hvalid))
  \\ (simp only [step, scheme_semantics.«return»] at hstep)
  \\ (have hb := (step_preservation_bind env cenv t mlv d7 d9 hs he))
  \\ obtain ⟨env1, henv1⟩ : ∃ env1, env1 = { cenv with v := «namespace».nsBind t mlv (sem_env.v cenv) } := ⟨_, rfl⟩
  \\ (rw [← henv1] at hb)
  \\ (have happ := (application_preservation (α := Unit) (β := Unit) store store' env () fn (REVERSE (w :: vs)) e' k0 ks' st (implode (lit "t")) mlfn (REVERSE (t :: ts)) (REVERSE (mlv :: mlvs)) env1 (implode (lit "k")) kvk () ⟨hstep, hvf, step_preservation_every_reverse _ w vs hvw hvvs, hvc, hks, hrefs, (by simp [henv1, step_preservation_lookup_bind, hkk, Ne.symm d4]), hfn, (by simp [henv1, step_preservation_lookup_bind, hlt, Ne.symm d3]), step_preservation_rel_reverse ml_v_vals (w :: vs) (mlv :: mlvs) ⟨hv, hvs⟩, step_preservation_rel_reverse _ (t :: ts) (mlv :: mlvs) ⟨(henv1 ▸ step_preservation_lookup_same cenv t mlv), (henv1 ▸ step_preservation_rel_bind cenv t mlv ts mlvs hlts d1)⟩, hb.1, hb.2⟩))
  \\ (obtain ⟨ck, st', env2, k', kv', mle', hev2, hcont', hcps', hrefs', hffi⟩ := happ)
  \\ refine ⟨ck + 1, st', env2, k', kv', mle', fun start => ⟨?_, fun _ => step_preservation_lex_clock start _ _ _ (by omega)⟩, hcont', hcps', hrefs', hffi⟩
  \\ (refine (step_preservation_eval_app st (start + ck) mlenv cenv k _ _ ve mlv hev hk).trans ?_)
  \\ (rw [← henv1])
  \\ (have h3 := (hev2 start))
  \\ (simp only [cps_transform_app, REVERSE, MAP, List.map_cons, List.map_reverse, Function.comp] at h3 ⊢)
  \\ (exact h3))

/- HOL4: ∀store store' e e' ks ks' st mlenv k kv mle.
    $step (store,ks,e) = (store',ks',e') ∧ valid_state store ks e ∧ cont_rel ks kv ∧ cps_rel st e k mlenv kv mle ∧
    LIST_REL store_entry_rel store st.refs ⇒
    ∃ck st' mlenv' k' kv' mle'.
      (∀start.
         evaluate (st with clock := start + ck) mlenv [mle] = evaluate (st' with clock := start) mlenv' [mle'] ∧
         (¬terminating_state (store,ks,e) ⇒ lex_sim_order (start,e') (start + ck,e))) ∧ cont_rel ks' kv' ∧
      cps_rel st' e' k' mlenv' kv' mle' ∧ LIST_REL store_entry_rel store' st'.refs ∧ st.ffi = st'.ffi -/
theorem step_preservation {ffi : Type} [Nonempty ffi] (store : List store_entry) (store' : List store_entry) (e : e_or_v) (e' : e_or_v) (ks : List (fmap mlstring Nat × cont)) (ks' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (k : mlstring) (kv : v) (mle : ast.exp) :
    step (store, ks, e) = (store', ks', e') ∧
        valid_state store ks e ∧
          cont_rel ks kv ∧ cps_rel st e k mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' k' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle'] ∧
              (¬terminating_state (store, ks, e) → lex_sim_order (start, e') (start + ck, e))) ∧
          cont_rel ks' kv' ∧
            cps_rel st' e' k' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨⟩ (rcases e with ⟨env, ex⟩ | w | s
  >- (rcases ex with ⟨fn, args⟩ | l | ⟨c, t, f⟩ | x | ⟨xs, xp, b⟩ | ⟨es, b⟩ | ⟨x, b⟩ | ⟨bs, b⟩ | ⟨bs, b⟩
   >- exact step_preservation_Apply store store' e' ks ks' st mlenv k kv mle env fn args
   >- exact step_preservation_Lit store store' e' ks ks' st mlenv k kv mle env l
   >- exact step_preservation_Cond store store' e' ks ks' st mlenv k kv mle env c t f
   >- exact step_preservation_Ident store store' e' ks ks' st mlenv k kv mle env x
   >- exact step_preservation_Lambda store store' e' ks ks' st mlenv k kv mle env xs xp b
   >- exact step_preservation_Begin store store' e' ks ks' st mlenv k kv mle env es b
   >- exact step_preservation_Set store store' e' ks ks' st mlenv k kv mle env x b
   >- exact step_preservation_Letrec store store' e' ks ks' st mlenv k kv mle env bs b
   \\ exact step_preservation_Letrecstar store store' e' ks ks' st mlenv k kv mle env bs b)
  >- (rcases ks with _ | ⟨⟨env, h⟩, k0⟩
   >- exact step_preservation_nil store store' e' ks' st mlenv k kv mle w
   \\ rcases h with ⟨o, es⟩ | ⟨te, fe⟩ | ⟨es, b⟩ | x | ⟨xvs, x, bs, b⟩
   >- (rcases o with _ | ⟨fn, vs⟩
    >- (rcases es with _ | ⟨a, es⟩
     >- exact step_preservation_ApplyK_NONE_nil store store' e' ks' st mlenv k kv mle env k0 w
     \\ exact step_preservation_ApplyK_NONE_cons store store' e' ks' st mlenv k kv mle env k0 w a es)
    \\ rcases es with _ | ⟨a, es⟩
    >- exact step_preservation_ApplyK_SOME_nil store store' e' ks' st mlenv k kv mle env k0 w fn vs
    \\ exact step_preservation_ApplyK_SOME_cons store store' e' ks' st mlenv k kv mle env k0 w fn vs a es)
   >- exact step_preservation_CondK store store' e' ks' st mlenv k kv mle env k0 w te fe
   >- exact step_preservation_BeginK store store' e' ks' st mlenv k kv mle env k0 w es b
   >- exact step_preservation_SetK store store' e' ks' st mlenv k kv mle env k0 w x
   \\ exact step_preservation_LetinitK store store' e' ks' st mlenv k kv mle env k0 w xvs x bs b)
  >- (exact (step_preservation_Exception store store' e' ks ks' st mlenv k kv mle s)))

/- HOL4: ∀n store store' e e' k k' st mlenv var kv mle.
    FUNPOW $step n (store,k,e) = (store',k',e') ∧ valid_state store k e ∧ cont_rel k kv ∧
    cps_rel st e var mlenv kv mle ∧ LIST_REL store_entry_rel store st.refs ⇒
    ∃ck st' mlenv' var' kv' mle'.
      (∀start. evaluate (st with clock := start + ck) mlenv [mle] = evaluate (st' with clock := start) mlenv' [mle']) ∧
      cont_rel k' kv' ∧ cps_rel st' e' var' mlenv' kv' mle' ∧ LIST_REL store_entry_rel store' st'.refs ∧
      st.ffi = st'.ffi -/
theorem steps_preservation {ffi : Type} [Nonempty ffi] (n : Nat) (store : List store_entry) (store' : List store_entry) (e : e_or_v) (e' : e_or_v) (k : List (fmap mlstring Nat × cont)) (k' : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (var : mlstring) (kv : v) (mle : ast.exp) :
    FUNPOW step n (store, k, e) = (store', k', e') ∧
        valid_state store k e ∧
          cont_rel k kv ∧ cps_rel st e var mlenv kv mle ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlenv' var' kv' mle',
        (∀ (start : Nat),
            evaluate { st with clock := start + ck } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle']) ∧
          cont_rel k' kv' ∧
            cps_rel st' e' var' mlenv' kv' mle' ∧
              LIST_REL store_entry_rel store' (state.refs st') ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨n store store' e e' k k' st mlenv var kv mle⟩ (Induct_on n
  >- (rpt strip_tac
      \\ gvs [FUNPOW]
      \\ qexists_tac (0)
      \\ qexists_tac (st)
      \\ qexists_tac (mlenv)
      \\ qexists_tac (var)
      \\ qexists_tac (kv)
      \\ qexists_tac (mle)
      \\ simp_ [])
  \\ rpt strip_tac
  \\ mp_tac_spec valid_state_progress [e, store, k] mp_tac
  \\ simp_ []
  \\ strip_tac
  \\ mp_tac_spec step_preservation [store, store'', e, state', k, ks', st, mlenv, var, kv, mle] mp_tac
  \\ simp_ []
  \\ strip_tac
  \\ qpat_x_assum (FUNPOW step _ _ = _) mp_tac
  \\ simp_ [FUNPOW]
  \\ strip_tac
  \\ first_x_assum (qspecl_then [store'', store', state', e', ks', k', st', mlenv', k'', kv', mle'] mp_tac)
  \\ simp_ []
  \\ strip_tac
  \\ qexists_tac (ck' + ck)
  \\ qexists_tac (st'')
  \\ qexists_tac (mlenv'')
  \\ qexists_tac (var')
  \\ qexists_tac (kv'')
  \\ qexists_tac (mle'')
  \\ simp_ []
  \\ gen_tac
  \\ rewrite_tac [GSYM Nat.add_assoc]
  \\ first_x_assum (qspecl_then [start] assume_tac)
  \\ first_x_assum (qspecl_then [start + ck'] mp_tac)
  \\ simp_ [])

/- HOL4: helper -/
theorem halt_app {ffi : Type} (st : state ffi) (env env2 : sem_env semanticPrimitives.v) (k : mlstring) (ve : ast.exp) (mv : semanticPrimitives.v) :
    «namespace».nsLookup (sem_env.v env) («namespace».Short k) =
        some (Closure env2 (implode (lit "t")) (ast.Ident («namespace».Short (implode (lit "t"))))) →
      (∀ (s : state ffi), trivial_eval s env ve mv) →
        evaluate { st with clock := 1 } env [App Opapp [ast.Ident («namespace».Short k), ve]] =
          ({ st with clock := 0 }, Rval [mv]) := by
  intro hk hv
  obtain ⟨⟨a, b⟩, c⟩ := env2
  unfold trivial_eval at hv
  simp [evaluate.evaluate_def, hk, hv, semanticPrimitives.do_opapp, evaluate.dec_clock, «namespace».nsBind,
    «namespace».nsLookup, ALOOKUP]
  rfl

/- HOL4: helper -/
theorem cps_rel_inv {α : Type} (st : state α) (e : e_or_v) (k : mlstring) (env : sem_env v) (kv : v) (mle : ast.exp) :
    cps_rel st e k env kv mle →
      (∃ val0 mlv ve, e = e_or_v.Val val0 ∧ mle = App Opapp [ast.Ident («namespace».Short k), ve] ∧ ml_v_vals val0 mlv ∧
          (∀ (s : state α), trivial_eval s env ve mlv) ∧ «namespace».nsLookup (sem_env.v env) («namespace».Short k) = some kv) ∨
        (∃ e0 senv, e = e_or_v.Exp senv e0 ∧ mle = cps_transform e0 (implode (lit "k")) ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv ∧
            scheme_env env ∧ env_rel senv env) ∨
          (∃ s, e = e_or_v.Exception s ∧ sem_env.c env = scheme_cons_env ∧
            mle = Con (some («namespace».Short (implode (lit "Ex")))) [ast.Lit (StrLit s)]) := by
  intro h
  cases h with
  | rule1 _ _ _ mlv val0 ve h =>
    exact Or.inl ⟨val0, mlv, ve, rfl, rfl, h.1, h.2.1, h.2.2⟩
  | rule2 e0 _ _ senv _ h => exact Or.inr (Or.inl ⟨e0, senv, rfl, rfl, h⟩)
  | rule3 _ _ s _ h => exact Or.inr (Or.inr ⟨s, rfl, h, rfl⟩)

/- HOL4: ∀n e v mle mlv store store' ks st mlenv var kv.
    FUNPOW $step n (store,ks,e) = (store',[],Val v) ∧ valid_state store ks e ∧ cps_rel st e var mlenv kv mle ∧
    cont_rel ks kv ∧ LIST_REL store_entry_rel store st.refs ⇒
    ∃ck st' mlv. evaluate (st with clock := ck) mlenv [mle] = (st',Rval [mlv]) ∧ ml_v_vals v mlv ∧ st.ffi = st'.ffi -/
theorem value_terminating {α ffi : Type} [Nonempty α] [Nonempty ffi] (n : Nat) (e : e_or_v) (v : val) (mle : ast.exp) (mlv : α) (store : List store_entry) (store' : List store_entry) (ks : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env semanticPrimitives.v) (var : mlstring) (kv : semanticPrimitives.v) :
    FUNPOW step n (store, ks, e) = (store', [], e_or_v.Val v) ∧
        valid_state store ks e ∧
          cps_rel st e var mlenv kv mle ∧ cont_rel ks kv ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st' mlv,
        evaluate { st with clock := ck } mlenv [mle] = (st', Rval [mlv]) ∧ ml_v_vals v mlv ∧ state.ffi st = state.ffi st' := by
  hol4 ⟨n e v mle mlv store store' ks st mlenv var kv⟩ (rpt strip_tac
  \\ mp_tac_spec steps_preservation [n, store, store', e, (e_or_v.Val v), ks, [], st, mlenv, var, kv, mle] mp_tac
  \\ simp_ []
  \\ strip_tac
  \\ first_x_assum (qspecl_then [1] assume_tac)
  \\ qexists_tac (1 + ck)
  \\ imp_res_tac cps_rel_inv
  \\ gvs []
  \\ qpat_x_assum (cont_rel [] _) mp_tac
  \\ once_rewrite_tac [cont_rel_cases]
  \\ strip_tac
  \\ gvs []
  \\ qexists_tac ({ st' with clock := 0 })
  \\ qexists_tac (x)
  \\ mp_tac_spec halt_app [st', mlenv', env, var', x', x] mp_tac
  \\ simp_ [])

/- HOL4: helper -/
theorem ex_con_eval {ffi : Type} (st : state ffi) (env : sem_env v) (s : mlstring) :
    sem_env.c env = scheme_cons_env →
      evaluate st env [Con (some («namespace».Short (implode (lit "Ex")))) [ast.Lit (StrLit s)]] =
        (st, Rval [Conv (some (scheme_typestamp (implode (lit "Ex")))) [Litv (StrLit s)]]) := by
  intro hc
  have hE : «namespace».nsLookup scheme_cons_env («namespace».Short (implode (lit "Ex"))) =
      some (1, scheme_typestamp (implode (lit "Ex"))) := by
    simp +decide [scheme_typestamp, THE, scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]
  simp [evaluate.evaluate_def, hc, hE, semanticPrimitives.do_con_check, semanticPrimitives.build_conv]

/- HOL4: helper -/
theorem scheme_typestamp_Ex : scheme_typestamp (implode (lit "Ex")) = TypeStamp (implode (lit "Ex")) 4 6 := by
  simp +decide [scheme_typestamp, THE, scheme_cons_env_simp, «namespace».nsLookup, ALOOKUP]

/- HOL4: ∀n e s mle store store' ks st mlenv var kv.
    FUNPOW step n (store,ks,e) = (store',[],Exception s) ∧ valid_state store ks e ∧ cps_rel st e var mlenv kv mle ∧ cont_rel ks kv ∧
    LIST_REL store_entry_rel store st.refs ⇒
    ∃ck st' mlv. evaluate (st with clock := ck) mlenv [mle] = (st',Rval [Conv (SOME (scheme_typestamp «Ex»)) [Litv (StrLit s)]]) ∧ st.ffi = st'.ffi -/
theorem exception_terminating {α ffi : Type} [Nonempty α] [Nonempty ffi] (n : Nat) (e : e_or_v) (s : mlstring) (mle : ast.exp) (store : List store_entry) (store' : List store_entry) (ks : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (var : mlstring) (kv : v) :
    FUNPOW step n (store, ks, e) = (store', [], e_or_v.Exception s) ∧
        valid_state store ks e ∧
          cps_rel st e var mlenv kv mle ∧ cont_rel ks kv ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ (ck : Nat),
        ∃ (st' : state ffi),
          ∃ (mlv : α),
            evaluate { st with clock := ck } mlenv [mle] =
                (st', Rval [Conv (some (scheme_typestamp (implode (lit "Ex")))) [Litv (StrLit s)]]) ∧
              state.ffi st = state.ffi st' := by
  hol4 ⟨n e s mle store store' ks st mlenv var kv⟩ (rpt strip_tac
  \\ mp_tac_spec steps_preservation [n, store, store', e, (e_or_v.Exception s), ks, [], st, mlenv, var, kv, mle] mp_tac
  \\ simp_ []
  \\ strip_tac
  \\ first_x_assum (qspecl_then [1] assume_tac)
  \\ qexists_tac (1 + ck)
  \\ imp_res_tac cps_rel_inv
  \\ gvs []
  \\ qexists_tac ({ st' with clock := 1 })
  \\ mp_tac_spec ex_con_eval [{ st' with clock := 1 }, mlenv', s] mp_tac
  \\ simp_ [])

/- HOL4: ∀n e s mle store store' ks st mlenv var kv.
    FUNPOW $step n (store,ks,e) = (store',[],Exception s) ∧ valid_state store ks e ∧ cps_rel st e var mlenv kv mle ∧
    cont_rel ks kv ∧ LIST_REL store_entry_rel store st.refs ⇒
    ∃ck st'.
      evaluate (st with clock := ck) mlenv [mle] = (st',Rval [Conv (SOME (TypeStamp «Ex» 4 6)) [Litv (StrLit s)]]) ∧
      st.ffi = st'.ffi -/
theorem exception_terminating_2 {ffi : Type} [Nonempty ffi] (n : Nat) (e : e_or_v) (s : mlstring) (mle : ast.exp) (store : List store_entry) (store' : List store_entry) (ks : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env v) (var : mlstring) (kv : v) :
    FUNPOW step n (store, ks, e) = (store', [], e_or_v.Exception s) ∧
        valid_state store ks e ∧
          cps_rel st e var mlenv kv mle ∧ cont_rel ks kv ∧ LIST_REL store_entry_rel store (state.refs st) →
      ∃ ck st',
        evaluate { st with clock := ck } mlenv [mle] =
            (st', Rval [Conv (some (TypeStamp (implode (lit "Ex")) 4 6)) [Litv (StrLit s)]]) ∧
          state.ffi st = state.ffi st' := by
  hol4 ⟨n e s mle store store' ks st mlenv var kv⟩ (rpt strip_tac
  \\ mp_tac_spec exception_terminating [n, e, s, mle, store, store', ks, st, mlenv, var, kv] mp_tac
  \\ simp_ [scheme_typestamp_Ex])

/- HOL4: helper -/
theorem evaluate_imp_clock_helper {ffi : Type} [Nonempty ffi] (s : state ffi) (env : sem_env v) (es : List ast.exp) (s' : state ffi) (r : result (List v) v) :
    evaluate s env es = (s', r) →
      io_events_mono (state.ffi s) (state.ffi s') ∧
        state.clock s' ≤ state.clock s ∧
          state.next_type_stamp s ≤ state.next_type_stamp s' ∧
            state.next_exn_stamp s ≤ state.next_exn_stamp s' ∧
              LENGTH (state.refs s) ≤ LENGTH (state.refs s') ∧
                ∀ (clk : Nat) (s'' : state ffi) (r' : result (List v) v),
                  evaluate { s with clock := clk } env es = (s'', r') →
                    (¬r' = Rerr (Rabort Rtimeout_error) →
                        ¬r = Rerr (Rabort Rtimeout_error) →
                          r' = r ∧ s'' = { s' with clock := clk - (state.clock s - state.clock s') }) ∧
                      (¬r = Rerr (Rabort Rtimeout_error) →
                          (clk ≥ state.clock s - state.clock s') = ¬r' = Rerr (Rabort Rtimeout_error)) ∧
                        (¬r' = Rerr (Rabort Rtimeout_error) → clk ≤ state.clock s → ¬r = Rerr (Rabort Rtimeout_error)) ∧
                          (clk ≤ state.clock s → io_events_mono (state.ffi s'') (state.ffi s')) := by
  intro h
  have m := (evaluateProps.is_clock_io_mono_evaluate (φ := ffi)).1 s env es
  unfold evaluateProps.is_clock_io_mono at m
  simp only [h] at m
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := m
  refine ⟨m1, m2, m3, m4, m5, fun clk s'' r' h' => ?_⟩
  have k := m6 clk
  simp only [h'] at k
  exact ⟨k.1, fun h => propext (k.2.1 h), k.2.2⟩

/- HOL4: ∀s env es s' r. evaluate s env es = (s',r) ⇒ s'.clock ≤ s.clock -/
theorem evaluate_clock_dec {ffi : Type} [Nonempty ffi] (s : state ffi) (env : sem_env v) (es : List ast.exp) (s' : state ffi) (r : result (List v) v) :
    evaluate s env es = (s', r) → state.clock s' ≤ state.clock s := by
  hol4 ⟨s env es s' r⟩ (strip_tac
  \\ mp_tac_spec evaluate_imp_clock_helper [s, env, es, s', r] mp_tac
  \\ simp_ []
  \\ rpt strip_tac)

/- HOL4: ∀s env es s' r. evaluate s env es = (s',r) ⇒ io_events_mono s.ffi s'.ffi -/
theorem clock_to_io_mono {ffi : Type} [Nonempty ffi] (s : state ffi) (env : sem_env v) (es : List ast.exp) (s' : state ffi) (r : result (List v) v) :
    evaluate s env es = (s', r) → io_events_mono (state.ffi s) (state.ffi s') := by
  hol4 ⟨s env es s' r⟩ (strip_tac
  \\ mp_tac_spec evaluate_imp_clock_helper [s, env, es, s', r] mp_tac
  \\ simp_ []
  \\ rpt strip_tac)

/- HOL4: ∀s env es s' r.
    evaluate s env es = (s',r) ⇒
    io_events_mono s.ffi s'.ffi ∧ s'.clock ≤ s.clock ∧ s.next_type_stamp ≤ s'.next_type_stamp ∧ s.next_exn_stamp ≤ s'.next_exn_stamp ∧
    LENGTH s.refs ≤ LENGTH s'.refs ∧
    ∀clk s'' r'.
      evaluate (s with clock := clk) env es = (s'',r') ⇒
      (r' ≠ Rerr (Rabort Rtimeout_error) ⇒ r ≠ Rerr (Rabort Rtimeout_error) ⇒ r' = r ∧ s'' = s' with clock := clk − (s.clock − s'.clock)) ∧
      (r ≠ Rerr (Rabort Rtimeout_error) ⇒ (clk ≥ s.clock − s'.clock ⇔ r' ≠ Rerr (Rabort Rtimeout_error))) ∧
      (r' ≠ Rerr (Rabort Rtimeout_error) ⇒ clk ≤ s.clock ⇒ r ≠ Rerr (Rabort Rtimeout_error)) ∧ (clk ≤ s.clock ⇒ io_events_mono s''.ffi s'.ffi) -/
theorem evaluate_imp_clock {ffi : Type} [Nonempty ffi] (s : state ffi) (env : sem_env v) (es : List ast.exp) (s' : state ffi) (r : result (List v) v) :
    evaluate s env es = (s', r) →
      io_events_mono (state.ffi s) (state.ffi s') ∧
        state.clock s' ≤ state.clock s ∧
          state.next_type_stamp s ≤ state.next_type_stamp s' ∧
            state.next_exn_stamp s ≤ state.next_exn_stamp s' ∧
              LENGTH (state.refs s) ≤ LENGTH (state.refs s') ∧
                ∀ (clk : Nat) (s'' : state ffi) (r' : result (List v) v),
                  evaluate { s with clock := clk } env es = (s'', r') →
                    (¬r' = Rerr (Rabort Rtimeout_error) →
                        ¬r = Rerr (Rabort Rtimeout_error) →
                          r' = r ∧ s'' = { s' with clock := clk - (state.clock s - state.clock s') }) ∧
                      (¬r = Rerr (Rabort Rtimeout_error) →
                          (clk ≥ state.clock s - state.clock s') = ¬r' = Rerr (Rabort Rtimeout_error)) ∧
                        (¬r' = Rerr (Rabort Rtimeout_error) → clk ≤ state.clock s → ¬r = Rerr (Rabort Rtimeout_error)) ∧
                          (clk ≤ state.clock s → io_events_mono (state.ffi s'') (state.ffi s')) := by
  hol4 ⟨s env es s' r⟩ (mp_tac_spec evaluate_imp_clock_helper [s, env, es, s', r] mp_tac
  \\ simp_ [])

/- HOL4: evaluate (st with clock := ck') mlenv es = evaluate (st' with clock := 0) mlenv' es' ∧ evaluate (st' with clock := 0) mlenv' es' = (q,r) ∧ st'.ffi = q.ffi ∧
  st.ffi = st'.ffi ∧ ck < ck' ⇒
  ∃st''. evaluate (st with clock := ck) mlenv es = (st'',Rerr (Rabort Rtimeout_error)) ∧ st'.ffi = st''.ffi -/
theorem evaluate_too_small_clock_lemma {α : Type} [Nonempty α] (ck' : Nat) (st : state α) (mlenv : sem_env v) (es : List ast.exp) (st' : state α) (mlenv' : sem_env v) (es' : List ast.exp) (q : state α) (r : result (List v) v) (ck : Nat) :
    evaluate { st with clock := ck' } mlenv es = evaluate { st' with clock := 0 } mlenv' es' ∧
        evaluate { st' with clock := 0 } mlenv' es' = (q, r) ∧
          state.ffi st' = state.ffi q ∧ state.ffi st = state.ffi st' ∧ ck < ck' →
      ∃ st'',
        evaluate { st with clock := ck } mlenv es = (st'', Rerr (Rabort Rtimeout_error)) ∧ state.ffi st' = state.ffi st'' := by
  hol4 ⟨⟩ (Cases_on (evaluate ({ st' with clock := 0 }) mlenv' es' = (q,r))
  \\ simp_ []
  \\ Cases_on (q.ffi = st'.ffi)
  \\ simp_ []
  \\ Cases_on (r = Rerr (Rabort Rtimeout_error))
  >- (Cases_on (evaluate ({ st with clock := ck }) mlenv es)
   \\ gvs []
   \\ strip_tac
   \\ drule evaluate_imp_clock
   \\ strip_tac
   \\ gvs []
   \\ first_x_assum (qspecl_then [ck] assume_tac)
   \\ rfs []
   \\ gvs []
   \\ imp_res_tac evaluateProps.evaluate_io_events_mono_imp
   \\ fs []
   \\ hol_have (r' = Rerr (Rabort Rtimeout_error)) by_ (Cases_on (r' = Rerr (Rabort Rtimeout_error))
     \\ fs []
     \\ decide_tac)
   \\ mp_tac_spec clock_to_io_mono [({ st with clock := ck }), mlenv, es, q', r'] mp_tac
   \\ simp_ []
   \\ strip_tac
   \\ metis_tac [evaluateProps.io_events_mono_antisym])
  \\ hol_have (q.clock = 0) by_ (drule evaluate_imp_clock
                                 \\ simp_ [])
  \\ strip_tac
  \\ CCONTR_TAC
  \\ fs []
  \\ Cases_on (evaluate ({ st with clock := ck }) mlenv es)
  \\ gvs []
  \\ hol_have (∃ extra, ck' = ck + extra ∧ extra ≠ 0) by_
       (qexists_tac (ck' - ck)
        \\ decide_tac)
  \\ gvs []
  \\ Cases_on (r' = Rerr (Rabort Rtimeout_error))
  \\ gvs []
  >- (drule evaluate_imp_clock
   \\ strip_tac
   \\ gvs []
   \\ pop_assum (qspecl_then [ck + extra] assume_tac)
   \\ gvs []
   \\ hol_have (evaluate ({ st with clock := ck + extra }) mlenv es = (q,r)) by_ (fs [])
   \\ drule evaluate_imp_clock
   \\ rpt strip_tac
   \\ first_x_assum (qspecl_then [ck] mp_tac)
   \\ simp_ []
   \\ strip_tac
   \\ qpat_x_assum (st'.ffi ≠ q'.ffi) mp_tac
   \\ simp_ []
   \\ metis_tac [evaluateProps.io_events_mono_antisym])
  \\ mp_tac_spec evaluateProps.evaluate_add_to_clock [({ st with clock := ck }), mlenv, es, q', r', extra] mp_tac
  \\ simp_ []
  \\ fs [state_component_equality])

/- HOL4: helper -/
theorem let_fun_eval {ffi : Type} (st : state ffi) (env : sem_env v) (x y : mlstring) (b e : ast.exp) :
    evaluate st env [Let (some x) (Fun y b) e] =
      evaluate st { env with v := «namespace».nsBind x (Closure env y b) (sem_env.v env) } [e] := by
  obtain ⟨_, _, _, _, _, _, _, eFun, _, _, _, _, eLet, _⟩ := @evaluate.evaluate_def ffi
  rw [eLet, eFun]
  simp [«namespace».nsOptBind, HD]

/- HOL4: helper -/
theorem letpreinit_ffi {ffi : Type} (inner : ast.exp)
    (h : ∀ (st : state ffi) (env : sem_env v), st.clock = 0 → (evaluate st env [inner]).1.ffi = st.ffi) (xs : List mlstring) :
    ∀ (st : state ffi) (env : sem_env v), st.clock = 0 → (evaluate st env [letpreinit_ml xs inner]).1.ffi = st.ffi := by
  induction xs with
  | nil => intro st env hc; rw [letpreinit_ml]; exact h st env hc
  | cons x xs ih =>
    intro st env hc
    rw [letpreinit_ml]
    by_cases hN : ∃ ts, «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "None"))) = some (0, ts)
    · obtain ⟨ts, hN⟩ := hN
      rw [letpreinit_step st env _ _ ts hN]
      exact ih _ _ hc
    · cases hl : «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "None"))) with
      | none => simp [evaluate.evaluate_def, semanticPrimitives.do_con_check, hl]
      | some p =>
        obtain ⟨n, ts⟩ := p
        have hn : ¬ 0 = n := fun e => hN ⟨ts, by rw [hl, ← e]⟩
        simp [evaluate.evaluate_def, semanticPrimitives.do_con_check, hl, hn]

/- HOL4: helper -/
theorem pure0_nil {ffi : Type} (env : sem_env v) :
    ∀ st : state ffi, st.clock = 0 → ∃ r, evaluate st env [] = (st, r) :=
  fun st _ => by simp [evaluate.evaluate_def]

/- HOL4: helper -/
theorem pure0_cons {ffi : Type} (env : sem_env v) (e : ast.exp) (es : List ast.exp)
    (h1 : ∀ st : state ffi, st.clock = 0 → ∃ r, evaluate st env [e] = (st, r))
    (h2 : ∀ st : state ffi, st.clock = 0 → ∃ r, evaluate st env es = (st, r)) :
    ∀ st : state ffi, st.clock = 0 → ∃ r, evaluate st env (e :: es) = (st, r) := by
  intro st hc
  cases es with
  | nil => exact h1 st hc
  | cons e2 es =>
    obtain ⟨r1, q1⟩ := h1 st hc
    obtain ⟨r2, q2⟩ := h2 st hc
    obtain ⟨_, ec, _⟩ := @evaluate.evaluate_def ffi
    rw [ec, q1]
    cases r1 with
    | Rerr x => exact ⟨_, rfl⟩
    | Rval x => simp only [q2]; cases r2 <;> exact ⟨_, rfl⟩

/- HOL4: helper -/
theorem pure0_lit {ffi : Type} (env : sem_env v) (l : ast.lit) :
    ∀ st : state ffi, st.clock = 0 → ∃ r, evaluate st env [ast.exp.Lit l] = (st, r) :=
  fun st _ => by simp [evaluate.evaluate_def]

/- HOL4: helper -/
theorem pure0_ident {ffi : Type} (env : sem_env v) (n : «namespace».id ast.modN ast.varN) :
    ∀ st : state ffi, st.clock = 0 → ∃ r, evaluate st env [ast.Ident n] = (st, r) := by
  intro st _
  simp [evaluate.evaluate_def]
  split <;> exact ⟨_, rfl⟩

/- HOL4: helper -/
theorem pure0_fun {ffi : Type} (env : sem_env v) (x : ast.varN) (e : ast.exp) :
    ∀ st : state ffi, st.clock = 0 → ∃ r, evaluate st env [ast.exp.Fun x e] = (st, r) :=
  fun st _ => by simp [evaluate.evaluate_def]

/- HOL4: helper -/
theorem pure0_con {ffi : Type} (env : sem_env v) (cn : Option («namespace».id ast.modN ast.conN)) (es : List ast.exp)
    (h : ∀ st : state ffi, st.clock = 0 → ∃ r, evaluate st env (REVERSE es) = (st, r)) :
    ∀ st : state ffi, st.clock = 0 → ∃ r, evaluate st env [ast.exp.Con cn es] = (st, r) := by
  intro st hc
  obtain ⟨r, q⟩ := h st hc
  obtain ⟨_, _, _, _, _, ec, _⟩ := @evaluate.evaluate_def ffi
  rw [ec, q]
  split
  · cases r with
    | Rerr x => exact ⟨_, rfl⟩
    | Rval x => simp only []; split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/- HOL4: helper -/
theorem pure0_opapp {ffi : Type} (env : sem_env v) (es : List ast.exp)
    (h : ∀ st : state ffi, st.clock = 0 → ∃ r, evaluate st env (REVERSE es) = (st, r)) :
    ∀ st : state ffi, st.clock = 0 → ∃ r, evaluate st env [ast.exp.App ast.op.Opapp es] = (st, r) := by
  intro st hc
  obtain ⟨r, q⟩ := h st hc
  obtain ⟨_, _, _, _, _, _, _, _, eapp, _⟩ := @evaluate.evaluate_def ffi
  rw [eapp, q]
  cases r with
  | Rerr x => exact ⟨_, rfl⟩
  | Rval x =>
    simp only [if_true, hc]
    split <;> exact ⟨_, rfl⟩

/- HOL4: helper -/
theorem cps_ffi_zero {ffi : Type} (prog : scheme_ast.exp) :
    ∀ (k : mlstring) (st : state ffi) (env : sem_env v), st.clock = 0 →
      (evaluate st env [cps_transform prog k]).1.ffi = st.ffi := by
  intro k st env hc
  have key : ∀ e : ast.exp, (∀ st : state ffi, st.clock = 0 → ∃ r, evaluate st env [e] = (st, r)) →
      (evaluate st env [e]).1.ffi = st.ffi := by
    intro e h
    obtain ⟨r, q⟩ := h st hc
    rw [q]
  match prog with
  | .Lit l =>
    rw [cps_transform]
    refine key _ (pure0_opapp _ _ (pure0_cons _ _ _ ?_ (pure0_ident _ _)))
    cases l with
    | LitPrim p =>
      cases p <;> (simp only [scheme_to_cake.lit_to_ml_val];
                   exact pure0_con _ _ _ (pure0_con _ _ _ (pure0_nil _)))
    | LitNum n =>
      simp only [scheme_to_cake.lit_to_ml_val]
      exact pure0_con _ _ _ (pure0_lit _ _)
    | LitBool b =>
      simp only [scheme_to_cake.lit_to_ml_val]
      exact pure0_con _ _ _ (pure0_con _ _ _ (pure0_nil _))
    | LitNull =>
      simp only [scheme_to_cake.lit_to_ml_val]
      exact pure0_con _ _ _ (pure0_nil _)
  | .Lambda xs xp e =>
    rw [cps_transform]
    exact key _ (pure0_opapp _ _ (pure0_cons _ _ _ (pure0_con _ _ _ (pure0_fun _ _ _)) (pure0_ident _ _)))
  | .Cond c t f => rw [cps_transform, let_fun_eval]; exact cps_ffi_zero c _ st _ hc
  | .Apply fn args => rw [cps_transform, let_fun_eval]; exact cps_ffi_zero fn _ st _ hc
  | .Set x e => rw [cps_transform, let_fun_eval]; exact cps_ffi_zero e _ st _ hc
  | .Begin [] e => rw [cps_transform, cps_transform_seq]; exact cps_ffi_zero e _ st _ hc
  | .Begin (e' :: es) e => rw [cps_transform, cps_transform_seq, let_fun_eval]; exact cps_ffi_zero e' _ st _ hc
  | .Letrec [] e =>
    rw [cps_transform]
    simp only [MAP, List.map, letpreinit_ml, cps_transform_letinit, letinit_ml]
    exact cps_ffi_zero e _ st _ hc
  | .Letrec ((x, e') :: bs) e =>
    rw [cps_transform]
    refine letpreinit_ffi _ (fun st' env' hc' => ?_) _ st env hc
    rw [cps_transform_letinit, let_fun_eval]
    exact cps_ffi_zero e' _ st' _ hc'
  | .Letrecstar [] e =>
    rw [cps_transform]
    simp only [MAP, List.map, letpreinit_ml]
    rw [cps_transform, cps_transform_seq]
    exact cps_ffi_zero e _ st _ hc
  | .Letrecstar ((x, e') :: bs) e =>
    rw [cps_transform]
    refine letpreinit_ffi _ (fun st' env' hc' => ?_) _ st env hc
    simp only [MAP, List.map]
    rw [cps_transform, cps_transform_seq, let_fun_eval, cps_transform, let_fun_eval]
    exact cps_ffi_zero e' _ st' _ hc'
  | .Ident x =>
    rw [cps_transform]
    have hb1 : ∀ env' : sem_env v, ∀ s : state ffi, s.clock = 0 → ∃ r, evaluate s env'
        [ast.exp.Con (some («namespace».Short (implode (lit "Ex")))) [ast.exp.Lit (ast.lit.StrLit (implode (lit "Letrec variable touched")))]] = (s, r) :=
      fun env' => pure0_con _ _ _ (pure0_lit _ _)
    have hb2 : ∀ env' : sem_env v, ∀ s : state ffi, s.clock = 0 → ∃ r, evaluate s env'
        [ast.exp.App ast.op.Opapp [ast.Ident («namespace».Short k), ast.Ident («namespace».Short (implode (lit "t")))]] = (s, r) :=
      fun env' => pure0_opapp _ _ (pure0_cons _ _ _ (pure0_ident _ _) (pure0_ident _ _))
    obtain ⟨e1, e2, _, _, _, e6, e7, _, eapp, _, _, e12, _, _, _, _, _, _, e19, e20⟩ := @evaluate.evaluate_def ffi
    rw [e12, eapp]
    simp only [REVERSE, List.reverse_cons, List.reverse_nil, List.nil_append, e7]
    cases hv : «namespace».nsLookup env.v («namespace».Short (strcat (implode (lit "var")) x)) with
    | none => simp
    | some w =>
      simp only [reduceCtorEq, if_false]
      cases hd : semanticPrimitives.do_app (st.refs, st.ffi) ast.op.Opderef [w] with
      | none => simp [hd]
      | some res =>
        obtain ⟨⟨refs, ffi'⟩, r⟩ := res
        have hf : ffi' = st.ffi := by
          unfold semanticPrimitives.do_app at hd
          cases w <;> simp at hd
          all_goals (repeat' (split at hd)) <;> simp_all
        subst hf
        erw [hd]
        cases r with
        | Rerr er => simp [evaluate.list_result]
        | Rval w' =>
          simp only [evaluate.list_result]
          repeat' first
            | rfl
            | (obtain ⟨r2, q2⟩ := hb1 _ { st with refs := refs } hc; rw [q2])
            | (obtain ⟨r2, q2⟩ := hb2 _ { st with refs := refs } hc; rw [q2])
            | rw [e19]
            | rw [e20]
            | split
termination_by sizeOf prog
decreasing_by all_goals (simp_wf; try omega)

/- HOL4: ∀prog k kv st env st' res.
    scheme_env env ∧ evaluate (st with clock := 0) env [cps_transform prog k] = (st',res) ⇒ st.ffi = st'.ffi -/
theorem cps_transform_clock_zero_ffi_eq {α ffi : Type} [Nonempty α] [Nonempty ffi] (prog : scheme_ast.exp) (k : mlstring) (kv : α) (st : state ffi) (env : sem_env v) (st' : state ffi) (res : result (List v) v) :
    scheme_env env ∧ evaluate { st with clock := 0 } env [cps_transform prog k] = (st', res) →
      state.ffi st = state.ffi st' := by
  hol4 ⟨prog k kv st env st' res⟩ (strip_tac
  \\ mp_tac_spec cps_ffi_zero [prog, k, ({ st with clock := 0 }), env] mp_tac
  \\ simp_ [])

/- HOL4: helper -/
theorem cps_rel_ffi_zero {α : Type} (st : state α) (e : e_or_v) (k : mlstring) (env : sem_env v) (kv : v) (mle : ast.exp) :
    cps_rel st e k env kv mle → ∀ s : state α, s.clock = 0 → (evaluate s env [mle]).1.ffi = s.ffi := by
  intro h s hc
  rcases cps_rel_inv st e k env kv mle h with ⟨val0, mlv, ve, _, rfl, _, hv, _⟩ | ⟨e0, senv, _, rfl, _⟩ | ⟨s0, _, he, rfl⟩
  · have h1 : ∀ s' : state α, s'.clock = 0 → ∃ r, evaluate s' env [ve] = (s', r) := by
      intro s' _
      have := hv s'
      unfold trivial_eval at this
      exact ⟨_, this⟩
    obtain ⟨r, q⟩ := pure0_opapp env [ast.Ident («namespace».Short k), ve]
      (pure0_cons env _ _ h1 (pure0_ident env _)) s hc
    rw [q]
  · exact cps_ffi_zero e0 _ s env hc
  · rw [ex_con_eval s env s0 he]

/- HOL4: cps_rel st e k mlenv kv mle ∧ evaluate (st with clock := 0) mlenv [mle] = (st1,res) ⇒ st.ffi = st1.ffi -/
theorem cps_rel_clock_zero_ffi_eq {α : Type} [Nonempty α] (st : state α) (e : e_or_v) (k : mlstring) (mlenv : sem_env v) (kv : v) (mle : ast.exp) (st1 : state α) (res : result (List v) v) :
    cps_rel st e k mlenv kv mle ∧ evaluate { st with clock := 0 } mlenv [mle] = (st1, res) → state.ffi st = state.ffi st1 := by
  hol4 ⟨st e k mlenv kv mle st1 res⟩ (rpt strip_tac
  \\ drule cps_rel_ffi_zero
  \\ disch_then (qspecl_then [({ st with clock := 0 } : state α)] mp_tac)
  \\ simp_ [])

/- HOL4: helper -/
theorem diverges_aux {ffi : Type} [Nonempty ffi] (x : Nat × e_or_v) :
    ∀ (mle : ast.exp) (store : List store_entry) (ks : List (fmap mlstring Nat × cont)) (st : state ffi)
      (mlenv : sem_env semanticPrimitives.v) (var : mlstring) (kv : semanticPrimitives.v),
      (∀ (n : Nat), ¬terminating_state (FUNPOW step n (store, ks, x.2))) →
      valid_state store ks x.2 → cps_rel st x.2 var mlenv kv mle → cont_rel ks kv →
      LIST_REL store_entry_rel store (state.refs st) →
      ∃ st', evaluate { st with clock := x.1 } mlenv [mle] = (st', Rerr (Rabort Rtimeout_error)) ∧
        state.ffi st = state.ffi st' := by
  refine lex_sim_order_ind (fun x => ∀ (mle : ast.exp) (store : List store_entry) (ks : List (fmap mlstring Nat × cont)) (st : state ffi)
      (mlenv : sem_env semanticPrimitives.v) (var : mlstring) (kv : semanticPrimitives.v),
      (∀ (n : Nat), ¬terminating_state (FUNPOW step n (store, ks, x.2))) →
      valid_state store ks x.2 → cps_rel st x.2 var mlenv kv mle → cont_rel ks kv →
      LIST_REL store_entry_rel store (state.refs st) →
      ∃ st', evaluate { st with clock := x.1 } mlenv [mle] = (st', Rerr (Rabort Rtimeout_error)) ∧
        state.ffi st = state.ffi st') ?_ x
  rintro ⟨ck, e⟩ ih mle store ks st mlenv var kv hnt hvs hcps hcont hrel
  obtain ⟨store', ks', e', hstep, hvs'⟩ := scheme_semanticsProps.valid_state_progress e store ks hvs
  obtain ⟨ck2, st', mlenv', k', kv', mle', hev, hcont', hcps', hrel', hffi⟩ :=
    step_preservation store store' e e' ks ks' st mlenv var kv mle ⟨hstep, hvs, hcont, hcps, hrel⟩
  have hnt0 : ¬terminating_state (store, ks, e) := hnt 0
  have hnt' : ∀ (n : Nat), ¬terminating_state (FUNPOW step n (store', ks', e')) := by
    intro n
    have h := hnt (n + 1)
    simp only [FUNPOW, hstep] at h
    exact h
  by_cases hle : ck2 ≤ ck
  · have hs : ck - ck2 + ck2 = ck := Nat.sub_add_cancel hle
    obtain ⟨heq, hlex⟩ := hev (ck - ck2)
    have hl := hlex hnt0
    rw [hs] at heq hl
    obtain ⟨st'', h1, h2⟩ := ih (ck - ck2, e') hl mle' store' ks' st' mlenv' k' kv' hnt' hvs' hcps' hcont' hrel'
    exact ⟨st'', heq.trans h1, hffi.trans h2⟩
  · obtain ⟨heq, _⟩ := hev 0
    rw [Nat.zero_add] at heq
    cases hq : evaluate { st' with clock := 0 } mlenv' [mle'] with
    | mk q r =>
      have hz := cps_rel_ffi_zero st' e' k' mlenv' kv' mle' hcps' { st' with clock := 0 } rfl
      rw [hq] at hz
      obtain ⟨st'', h1, h2⟩ := evaluate_too_small_clock_lemma ck2 st mlenv [mle] st' mlenv' [mle'] q r ck
        ⟨heq, hq, hz.symm, hffi, by omega⟩
      exact ⟨st'', h1, hffi.trans h2⟩

/- HOL4: ∀e v mle mlv store ks st mlenv var kv ck_e ck.
    ck_e = (ck,e) ⇒
    (∀n. ¬terminating_state (FUNPOW $step n (store,ks,e))) ∧ valid_state store ks e ∧ cps_rel st e var mlenv kv mle ∧
    cont_rel ks kv ∧ LIST_REL store_entry_rel store st.refs ⇒
    ∃st'. evaluate (st with clock := ck) mlenv [mle] = (st',Rerr (Rabort Rtimeout_error)) ∧ st.ffi = st'.ffi -/
theorem diverges {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (e : e_or_v) (v : α) (mle : ast.exp) (mlv : β) (store : List store_entry) (ks : List (fmap mlstring Nat × cont)) (st : state ffi) (mlenv : sem_env semanticPrimitives.v) (var : mlstring) (kv : semanticPrimitives.v) (ck_e : Nat × e_or_v) (ck : Nat) :
    ck_e = (ck, e) →
      (∀ (n : Nat), ¬terminating_state (FUNPOW step n (store, ks, e))) ∧
          valid_state store ks e ∧
            cps_rel st e var mlenv kv mle ∧ cont_rel ks kv ∧ LIST_REL store_entry_rel store (state.refs st) →
        ∃ st',
          evaluate { st with clock := ck } mlenv [mle] = (st', Rerr (Rabort Rtimeout_error)) ∧
            state.ffi st = state.ffi st' := by
  hol4 ⟨e v mle mlv store ks st mlenv var kv ck_e ck⟩ (rpt strip_tac
  \\ mp_tac_spec diverges_aux [(ck, e), mle, store, ks, st, mlenv, var, kv] mp_tac
  \\ simp_ [])

end scheme_to_cakeProof
