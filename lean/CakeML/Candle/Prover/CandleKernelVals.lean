import CakeML.Candle.Prover.CandleKernelProg
import CakeML.Candle.Prover.Perms
import CakeML.Candle.Standard.MlKernel.PrintThm
import CakeML.Aux.M16PartK.Match
import CakeML.Aux.M16PartKA.ListShapes
import CakeML.Aux.M16PartL.Heads
import CakeML.Aux.M16PartLA.Heads
import CakeML.Aux.M16PartLA.KernelLookups
import CakeML.Aux.M16PartLB.Heads
import CakeML.Aux.M16PartM.Heads

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace candle_kernel_vals
open HOL
open candle_kernelProg (Kernel_print_thm_v compute_add_v compute_v)
open ffi (ExtCall IO_event ffiname io_event)
open holKernel (thm)
open holKernelProof (TERM THM TYPE)
open holSyntax (init_ctxt term type update)
open ml_hol_kernel_funsProg (TERM_TYPE THM_TYPE TYPE_TYPE abs_1_v assume_v axioms_v beta_v call_frees_v call_freesin_v call_new_type_v call_type_of_v call_type_subst_v call_type_vars_in_term_v call_tyvars_v call_variant_v call_vfree_in_v concl_v constants_v deduct_antisym_rule_v dest_abs_v dest_comb_v dest_const_v dest_eq_v dest_thm_v dest_type_v dest_var_v dest_vartype_v eq_mp_v freesl_v get_const_type_v get_type_arity_v hyp_v inst_1_v inst_type_v inst_v is_abs_v is_comb_v is_const_v is_type_v is_var_v is_vartype_v mk_abs_v mk_comb_1_v mk_comb_v mk_const_v mk_type_v mk_var_v mk_vartype_v new_axiom_v new_basic_definition_v new_basic_type_definition_v new_constant_v new_specification_v rand_v rator_v refl_v the_axioms the_context the_term_constants the_type_constants trans_v types_v vsubst_v)
open ml_translator (INT LIST_TYPE PAIR_TYPE STRING_TYPE)
open mlstring (explode implode mlstring)
open perms (permission)
open print_thm (thm_to_string)
open semanticPrimitives (Conv Loc TypeStamp stamp v)

/- HOL4: kernel_funs =
  {types_v; get_type_arity_v; call_new_type_v; mk_type_v; mk_vartype_v; dest_type_v; dest_vartype_v; is_type_v;
   is_vartype_v; call_tyvars_v; call_type_subst_v; constants_v; get_const_type_v; new_constant_v; call_type_of_v;
   is_var_v; is_const_v; is_abs_v; is_comb_v; mk_var_v; mk_const_v; mk_abs_v; mk_comb_v; dest_var_v; dest_const_v;
   dest_comb_v; dest_abs_v; call_frees_v; freesl_v; call_freesin_v; call_vfree_in_v; call_type_vars_in_term_v;
   call_variant_v; vsubst_v; inst_v; rand_v; rator_v; dest_eq_v; dest_thm_v; hyp_v; concl_v; refl_v; trans_v;
   mk_comb_1_v; abs_v; beta_v; assume_v; eq_mp_v; deduct_antisym_rule_v; inst_type_v; inst_1_v; axioms_v; new_axiom_v;
   new_basic_definition_v; new_basic_type_definition_v; new_specification_v; Kernel_print_thm_v; compute_add_v;
   compute_v} -/
def kernel_funs : v → Prop :=
  INSERT types_v
    (INSERT get_type_arity_v
      (INSERT call_new_type_v
        (INSERT mk_type_v
          (INSERT mk_vartype_v
            (INSERT dest_type_v
              (INSERT dest_vartype_v
                (INSERT is_type_v
                  (INSERT is_vartype_v
                    (INSERT call_tyvars_v
                      (INSERT call_type_subst_v
                        (INSERT constants_v
                          (INSERT get_const_type_v
                            (INSERT new_constant_v
                              (INSERT call_type_of_v
                                (INSERT is_var_v
                                  (INSERT is_const_v
                                    (INSERT is_abs_v
                                      (INSERT is_comb_v
                                        (INSERT mk_var_v
                                          (INSERT mk_const_v
                                            (INSERT mk_abs_v
                                              (INSERT mk_comb_v
                                                (INSERT dest_var_v
                                                  (INSERT dest_const_v
                                                    (INSERT dest_comb_v
                                                      (INSERT dest_abs_v
                                                        (INSERT call_frees_v
                                                          (INSERT freesl_v
                                                            (INSERT call_freesin_v
                                                              (INSERT call_vfree_in_v
                                                                (INSERT call_type_vars_in_term_v
                                                                  (INSERT call_variant_v
                                                                    (INSERT vsubst_v
                                                                      (INSERT inst_v
                                                                        (INSERT rand_v
                                                                          (INSERT rator_v
                                                                            (INSERT dest_eq_v
                                                                              (INSERT dest_thm_v
                                                                                (INSERT hyp_v
                                                                                  (INSERT concl_v
                                                                                    (INSERT refl_v
                                                                                      (INSERT trans_v
                                                                                        (INSERT mk_comb_1_v
                                                                                          (INSERT abs_1_v
                                                                                            (INSERT beta_v
                                                                                              (INSERT assume_v
                                                                                                (INSERT eq_mp_v
                                                                                                  (INSERT
                                                                                                    deduct_antisym_rule_v
                                                                                                    (INSERT inst_type_v
                                                                                                      (INSERT inst_1_v
                                                                                                        (INSERT axioms_v
                                                                                                          (INSERT
                                                                                                            new_axiom_v
                                                                                                            (INSERT
                                                                                                              new_basic_definition_v
                                                                                                              (INSERT
                                                                                                                new_basic_type_definition_v
                                                                                                                (INSERT
                                                                                                                  new_specification_v
                                                                                                                  (INSERT
                                                                                                                    Kernel_print_thm_v
                                                                                                                    (INSERT
                                                                                                                      compute_add_v
                                                                                                                      (INSERT
                                                                                                                        compute_v
                                                                                                                        EMPTY))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/- HOL4: kernel_locs = {l | Loc T l ∈ {the_type_constants; the_term_constants; the_axioms; the_context}} -/
def kernel_locs : Nat → Prop :=
  GSPEC fun l =>
    (l,
      IN (Loc True l)
        (INSERT the_type_constants (INSERT the_term_constants (INSERT the_axioms (INSERT the_context EMPTY)))))

/- HOL4: kernel_perms = IMAGE RefMention kernel_locs ∪ {RefUpdate} -/
def kernel_perms : permission → Prop :=
  UNION (IMAGE permission.RefMention kernel_locs) (INSERT permission.RefUpdate EMPTY)

/- HOL4: kernel_ctors = {«Tyapp»; «Tyvar»} ∪ {«Abs»; «Comb»; «Const»; «Var»} ∪ {«Sequent»} -/
def kernel_ctors : mlstring → Prop :=
  UNION
    (UNION (INSERT (implode (lit "Tyapp")) (INSERT (implode (lit "Tyvar")) EMPTY))
      (INSERT (implode (lit "Abs"))
        (INSERT (implode (lit "Comb")) (INSERT (implode (lit "Const")) (INSERT (implode (lit "Var")) EMPTY)))))
    (INSERT (implode (lit "Sequent")) EMPTY)

/- HOL4: kernel_types = {41; 42; 43} -/
def kernel_types : Nat → Prop := INSERT 41 (INSERT 42 (INSERT 43 EMPTY))

/- HOL4: kernel_ffi = «kernel_ffi» -/
def kernel_ffi : mlstring := implode (lit "kernel_ffi")

/- HOL4: ∀ctxt th. thm2bytes ctxt th = MAP n2w (MAP ORD (explode (thm_to_string ctxt th))) -/
def thm2bytes (ctxt : List update) (th : thm) : List (word (Fin 8)) :=
  MAP n2w (MAP ORD (explode (thm_to_string ctxt th)))

/- HOL4: ∀out. bytes2str out = implode (MAP (CHR ∘ w2n) out) -/
def bytes2str (out : List (word (Fin 8))) : mlstring := implode (MAP (CHR ∘ w2n) out)

/- HOL4: ∀n out y.
    ok_event (IO_event n out y) ⇔
    n = ExtCall kernel_ffi ⇒ ∃ctxt th. THM ctxt th ∧ thm2bytes ctxt th = out ∧ ctxt extends init_ctxt -/
def ok_event : io_event → Prop
  | IO_event n out y =>
    n = ExtCall kernel_ffi → ∃ ctxt th, THM ctxt th ∧ thm2bytes ctxt th = out ∧ holSyntax.extends ctxt init_ctxt

/- HOL4: ∀v. TYPE_TYPE_HEAD v ⇔ ∃s pos vs. v = Conv (SOME (TypeStamp s 41 pos)) vs -/
def TYPE_TYPE_HEAD (v : semanticPrimitives.v) : Prop := ∃ s pos vs, v = Conv (some (TypeStamp s 41 pos)) vs

/- HOL4: ∀v. TERM_TYPE_HEAD v ⇔ ∃s pos vs. v = Conv (SOME (TypeStamp s 42 pos)) vs -/
def TERM_TYPE_HEAD (v : semanticPrimitives.v) : Prop := ∃ s pos vs, v = Conv (some (TypeStamp s 42 pos)) vs

/- HOL4: ∀v. THM_TYPE_HEAD v ⇔ ∃s pos vs. v = Conv (SOME (TypeStamp s 43 pos)) vs -/
def THM_TYPE_HEAD (v : semanticPrimitives.v) : Prop := ∃ s pos vs, v = Conv (some (TypeStamp s 43 pos)) vs

/- HOL4: ∀h v. LIST_TYPE_HEAD h v ⇔ ∃l. LIST_TYPE (K h) l v -/
def LIST_TYPE_HEAD (h : semanticPrimitives.v → Prop) (v : semanticPrimitives.v) : Prop :=
  ∃ (l : List Unit), LIST_TYPE (K h) l v

/- HOL4: ∀h1 h2 v. PAIR_TYPE_HEAD h1 h2 v ⇔ PAIR_TYPE (K h1) (K h2) ((),()) v -/
def PAIR_TYPE_HEAD (h1 : semanticPrimitives.v → Prop) (h2 : semanticPrimitives.v → Prop) (v : semanticPrimitives.v) : Prop :=
  PAIR_TYPE (K h1) (K h2) (PUnit.unit, PUnit.unit) v

/- HOL4: ∀v. STRING_TYPE_HEAD v ⇔ ∃s. STRING_TYPE s v -/
def STRING_TYPE_HEAD (v : semanticPrimitives.v) : Prop := ∃ s, STRING_TYPE s v

/- HOL4: ∀v. INT_HEAD v ⇔ ∃n. INT n v -/
def INT_HEAD (v : semanticPrimitives.v) : Prop := ∃ n, INT n v

/- HOL4: (∀ctxt f. f ∈ kernel_funs ⇒ inferred ctxt f) ∧ (∀ctxt ty v. TYPE ctxt ty ∧ TYPE_TYPE ty v ⇒ inferred ctxt v) ∧
  (∀ctxt tm v. TERM ctxt tm ∧ TERM_TYPE tm v ⇒ inferred ctxt v) ∧
  ∀ctxt th v. THM ctxt th ∧ THM_TYPE th v ⇒ inferred ctxt v -/
inductive inferred : List update → v → Prop where
  | rule1 : ∀ (ctxt : List update) (f : v), IN f kernel_funs → inferred ctxt f
  | rule2 : ∀ (ctxt : List update) (ty : type) (v : v), TYPE ctxt ty ∧ TYPE_TYPE ty v → inferred ctxt v
  | rule3 : ∀ (ctxt : List update) (tm : term) (v : v), TERM ctxt tm ∧ TERM_TYPE tm v → inferred ctxt v
  | rule4 : ∀ (ctxt : List update) (th : thm) (v : v), THM ctxt th ∧ THM_TYPE th v → inferred ctxt v

end candle_kernel_vals

namespace candle_kernel_vals
open HOL
open ast (App Arith Assert BoolT Compare Con ConsA Equality Explode FFI Fun Handle Ident If Implode IntLit IntT Leq Let ListA Lit Log Lt Mat Opapp Opassign Opderef Orelse Pcon Plit PrimA Pvar Raise StrLit StrT Test TupleA arith exp lop op opb pat prim_type shape_assert test)
open ast_extras (do_partial_app)
open candle_kernelProg (Kernel_print_thm_v candle_kernelProg_env_3 candle_kernelProg_env_4 candle_kernelProg_env_55 candle_kernelProg_env_56 compute_add_v compute_v cv_f_refs cv_t_refs)
open candle_kernelProg (EqualityType_TYPE_TYPE EqualityType_TERM_TYPE EqualityType_THM_TYPE)
open ml_hol_kernel_funsProg (TYPE_v)
open evaluate (evaluate)
open holKernel (thm)
open holKernelProof (TERM THM TYPE)
open holSyntax (term type update)
open ml_hol_kernel_funsProg (TERM_TYPE THM_TYPE TYPE_TYPE abs_1_v assume_v axioms_v beta_v call_frees_v call_freesin_v call_new_type_v call_type_of_v call_type_subst_v call_type_vars_in_term_v call_tyvars_v call_variant_v call_vfree_in_v concl_v constants_v deduct_antisym_rule_v dest_abs_v dest_comb_v dest_const_v dest_eq_v dest_thm_v dest_type_v dest_var_v dest_vartype_v eq_mp_v freesl_v get_const_type_v get_type_arity_v hyp_v inst_1_v inst_type_v inst_v is_abs_v is_comb_v is_const_v is_type_v is_var_v is_vartype_v mk_abs_v mk_comb_1_v mk_comb_v mk_const_v mk_type_v mk_var_v mk_vartype_v ml_hol_kernel_funsProg_env_100 ml_hol_kernel_funsProg_env_103 ml_hol_kernel_funsProg_env_104 ml_hol_kernel_funsProg_env_105 ml_hol_kernel_funsProg_env_106 ml_hol_kernel_funsProg_env_107 ml_hol_kernel_funsProg_env_108 ml_hol_kernel_funsProg_env_109 ml_hol_kernel_funsProg_env_110 ml_hol_kernel_funsProg_env_111 ml_hol_kernel_funsProg_env_112 ml_hol_kernel_funsProg_env_113 ml_hol_kernel_funsProg_env_114 ml_hol_kernel_funsProg_env_115 ml_hol_kernel_funsProg_env_116 ml_hol_kernel_funsProg_env_117 ml_hol_kernel_funsProg_env_118 ml_hol_kernel_funsProg_env_20 ml_hol_kernel_funsProg_env_21 ml_hol_kernel_funsProg_env_22 ml_hol_kernel_funsProg_env_23 ml_hol_kernel_funsProg_env_25 ml_hol_kernel_funsProg_env_26 ml_hol_kernel_funsProg_env_29 ml_hol_kernel_funsProg_env_30 ml_hol_kernel_funsProg_env_31 ml_hol_kernel_funsProg_env_32 ml_hol_kernel_funsProg_env_33 ml_hol_kernel_funsProg_env_34 ml_hol_kernel_funsProg_env_4 ml_hol_kernel_funsProg_env_41 ml_hol_kernel_funsProg_env_42 ml_hol_kernel_funsProg_env_43 ml_hol_kernel_funsProg_env_44 ml_hol_kernel_funsProg_env_45 ml_hol_kernel_funsProg_env_46 ml_hol_kernel_funsProg_env_47 ml_hol_kernel_funsProg_env_48 ml_hol_kernel_funsProg_env_49 ml_hol_kernel_funsProg_env_50 ml_hol_kernel_funsProg_env_51 ml_hol_kernel_funsProg_env_52 ml_hol_kernel_funsProg_env_64 ml_hol_kernel_funsProg_env_65 ml_hol_kernel_funsProg_env_66 ml_hol_kernel_funsProg_env_67 ml_hol_kernel_funsProg_env_68 ml_hol_kernel_funsProg_env_69 ml_hol_kernel_funsProg_env_70 ml_hol_kernel_funsProg_env_71 ml_hol_kernel_funsProg_env_72 ml_hol_kernel_funsProg_env_73 ml_hol_kernel_funsProg_env_74 ml_hol_kernel_funsProg_env_75 ml_hol_kernel_funsProg_env_76 ml_hol_kernel_funsProg_env_83 ml_hol_kernel_funsProg_env_84 ml_hol_kernel_funsProg_env_85 ml_hol_kernel_funsProg_env_86 ml_hol_kernel_funsProg_env_87 ml_hol_kernel_funsProg_env_90 ml_hol_kernel_funsProg_env_91 ml_hol_kernel_funsProg_env_93 ml_hol_kernel_funsProg_env_94 ml_hol_kernel_funsProg_env_95 ml_hol_kernel_funsProg_env_96 ml_hol_kernel_funsProg_env_97 ml_hol_kernel_funsProg_env_98 ml_hol_kernel_funsProg_env_99 new_axiom_v new_basic_definition_v new_basic_type_definition_v new_constant_v new_specification_v rand_v rator_v refl_v the_axioms the_context the_term_constants the_type_constants trans_v types_v vsubst_v)
open ml_prog (empty_env init_env merge_env)
open ml_translator (STRING_TYPE UNIT_TYPE LIST_TYPE)
open ml_translator (STRING_v)
open mlstring (implode mlstring)
open print_thm (thm_to_string)
open semanticPrimitives (Closure Conv Env Loc Rabort Rerr Rraise Rtimeout_error Rtype_error TypeStamp Vectorv abort bind_exn_v bool_type_num check_shape do_opapp error_result list_type_num result sem_env stamp state store_v v v_to_list pmatch pmatch_list con_arity same_type same_ctor)
open semanticPrimitives (check_type)

/- HOL4: the statement is omitted here because of its size (145,587 term nodes) -/
theorem kernel_funs_v_def :
    constants_v =
        Closure
          (merge_env ml_hol_kernel_funsProg_env_117
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env))))))))))))))))))))))))))
          (implode (lit "v1"))
          (Mat (Ident («namespace».Short (implode (lit "v1"))))
            [(Pcon none [], App Opderef [Ident («namespace».Short (implode (lit "the_term_constants")))])]) ∧
      abs_1_v =
          Closure
            (merge_env ml_hol_kernel_funsProg_env_106
              (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                  (merge_env ml_hol_kernel_funsProg_env_99
                    (merge_env ml_hol_kernel_funsProg_env_98
                      (merge_env ml_hol_kernel_funsProg_env_93
                        (merge_env ml_hol_kernel_funsProg_env_91
                          (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                              (merge_env ml_hol_kernel_funsProg_env_83
                                (merge_env ml_hol_kernel_funsProg_env_76
                                  (merge_env ml_hol_kernel_funsProg_env_64
                                    (merge_env ml_hol_kernel_funsProg_env_52
                                      (merge_env ml_hol_kernel_funsProg_env_49
                                        (merge_env ml_hol_kernel_funsProg_env_48
                                          (merge_env ml_hol_kernel_funsProg_env_41
                                            (merge_env ml_hol_kernel_funsProg_env_34
                                              (merge_env ml_hol_kernel_funsProg_env_29
                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                  (merge_env ml_hol_kernel_funsProg_env_25
                                                    (merge_env ml_hol_kernel_funsProg_env_23
                                                      (merge_env ml_hol_kernel_funsProg_env_20
                                                        (merge_env empty_env
                                                          (merge_env ml_hol_kernel_funsProg_env_4
                                                            init_env))))))))))))))))))))))))
            (implode (lit "v40"))
            (Fun (implode (lit "v41"))
              (Mat (Ident («namespace».Short (implode (lit "v41"))))
                [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                      (MAP Pvar [implode (lit "v39"), implode (lit "v38")]),
                    Let none
                      (Assert (Ident («namespace».Short (implode (lit "v40"))))
                        (ConsA («namespace».Short (implode (lit "Const")))))
                      (Mat
                        (Con none
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Ident («namespace».Short (implode (lit "v38")))])
                        [(Pcon none
                              [Pcon (some («namespace».Short (implode (lit "Var"))))
                                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v25"))],
                                Pcon (some («namespace».Short (implode (lit "Comb"))))
                                  [Pcon (some («namespace».Short (implode (lit "Comb"))))
                                      [Pcon (some («namespace».Short (implode (lit "Const"))))
                                          [Plit (StrLit (implode (lit "="))), Pvar (implode (lit "v23"))],
                                        Pvar (implode (lit "v21"))],
                                    Pvar (implode (lit "v20"))]],
                            If
                              (App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "exists")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "vfree_in_aux"))),
                                          Ident («namespace».Short (implode (lit "v40")))]],
                                  Ident («namespace».Short (implode (lit "v39")))])
                              (Raise
                                (Con (some («namespace».Short (implode (lit "Failure"))))
                                  [Lit (StrLit (implode (lit "ABS: variable is free in assumptions")))]))
                              (Let (some (implode (lit "v19")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "safe_mk_eq"))),
                                        Con (some («namespace».Short (implode (lit "Abs"))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Ident («namespace».Short (implode (lit "v21")))]],
                                    Con (some («namespace».Short (implode (lit "Abs"))))
                                      [Ident («namespace».Short (implode (lit "v40"))),
                                        Ident («namespace».Short (implode (lit "v20")))]])
                                (Con (some («namespace».Short (implode (lit "Sequent"))))
                                  [Ident («namespace».Short (implode (lit "v39"))),
                                    Ident («namespace».Short (implode (lit "v19")))]))),
                          (Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                            Raise
                              (Con (some («namespace».Short (implode (lit "Failure"))))
                                [Lit (StrLit (implode (lit "ABS: not an equation")))]))]))])) ∧
        compute_v =
            Closure
              (merge_env candle_kernelProg_env_56
                (merge_env candle_kernelProg_env_55
                  (merge_env candle_kernelProg_env_4
                    (merge_env candle_kernelProg_env_3
                      (merge_env ml_hol_kernel_funsProg_env_118
                        (merge_env ml_hol_kernel_funsProg_env_115
                          (merge_env ml_hol_kernel_funsProg_env_114
                            (merge_env ml_hol_kernel_funsProg_env_103
                              (merge_env ml_hol_kernel_funsProg_env_100
                                (merge_env ml_hol_kernel_funsProg_env_99
                                  (merge_env ml_hol_kernel_funsProg_env_98
                                    (merge_env ml_hol_kernel_funsProg_env_93
                                      (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                          (merge_env ml_hol_kernel_funsProg_env_87
                                            (merge_env ml_hol_kernel_funsProg_env_83
                                              (merge_env ml_hol_kernel_funsProg_env_76
                                                (merge_env ml_hol_kernel_funsProg_env_64
                                                  (merge_env ml_hol_kernel_funsProg_env_52
                                                    (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                        (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                            (merge_env ml_hol_kernel_funsProg_env_29
                                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                                (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                    (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                        (merge_env ml_hol_kernel_funsProg_env_4
                                                                          init_env))))))))))))))))))))))))))))))
              (implode (lit "v24"))
              (Fun (implode (lit "v23"))
                (Mat (Ident («namespace».Short (implode (lit "v24"))))
                  [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                      Let none
                        (Assert (Ident («namespace».Short (implode (lit "v22"))))
                          (ListA (ConsA («namespace».Short (implode (lit "Sequent"))))))
                        (Let none
                          (Assert (Ident («namespace».Short (implode (lit "v21"))))
                            (ListA (ConsA («namespace».Short (implode (lit "Sequent"))))))
                          (Let none
                            (Assert (Ident («namespace».Short (implode (lit "v23"))))
                              (ConsA («namespace».Short (implode (lit "Const")))))
                            (Handle
                              (If
                                (App (Arith ast.Not BoolT)
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "compute_init"))),
                                        Ident («namespace».Short (implode (lit "v22")))]])
                                (Raise
                                  (Con (some («namespace».Short (implode (lit "Failure"))))
                                    [Lit
                                        (StrLit
                                          (implode (lit "Kernel.compute: wrong theorems provided for initialization")))]))
                                (Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "dest_cexp"))),
                                      Ident («namespace».Short (implode (lit "v23")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Raise
                                        (Con (some («namespace».Short (implode (lit "Failure"))))
                                          [Lit (StrLit (implode (lit "Kernel.compute: term is not a compute_exp")))])),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v19"))],
                                      Let (some (implode (lit "v18")))
                                        (If
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "check_cexp_closed"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Ident («namespace».Short (implode (lit "v19")))])
                                          (Con none [])
                                          (Raise
                                            (Con (some («namespace».Short (implode (lit "Failure"))))
                                              [Lit
                                                  (StrLit
                                                    (implode
                                                      (lit "Kernel.compute: free variables in starting expression")))])))
                                        (Let (some (implode (lit "v17")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "map_2"))),
                                                  Ident («namespace».Short (implode (lit "check_eqn")))],
                                              Ident («namespace».Short (implode (lit "v21")))])
                                          (Let (some (implode (lit "v16")))
                                            (If
                                              (App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "all_distinct")))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "map")))),
                                                          Ident («namespace».Short (implode (lit "fst")))],
                                                      Ident («namespace».Short (implode (lit "v17")))]])
                                              (Con none [])
                                              (Raise
                                                (Con (some («namespace».Short (implode (lit "Failure"))))
                                                  [Lit
                                                      (StrLit
                                                        (implode
                                                          (lit
                                                            "Kernel.compute: non-distinct function names in equations")))])))
                                            (Let (some (implode (lit "v10")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "map")))),
                                                      Fun (implode (lit "v15"))
                                                        (Mat (Ident («namespace».Short (implode (lit "v15"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v13"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v12")),
                                                                        Pvar (implode (lit "v11"))],
                                                                    Con none
                                                                      [Ident («namespace».Short (implode (lit "v14"))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "length")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v12")))]])])])],
                                                  Ident («namespace».Short (implode (lit "v17")))])
                                              (Let (some (implode (lit "v9")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "check_consts"))),
                                                            Ident («namespace».Short (implode (lit "v10")))],
                                                        Lit (StrLit (implode (lit "starting cexpr")))],
                                                    Ident («namespace».Short (implode (lit "v19")))])
                                                (Let (some (implode (lit "v8")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "map_2"))),
                                                          Fun (implode (lit "v5"))
                                                            (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v4")),
                                                                      Pvar (implode (lit "v3"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v2")),
                                                                            Pvar (implode (lit "v1"))],
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "check_consts"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v10")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v4")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v1")))])])])],
                                                      Ident («namespace».Short (implode (lit "v17")))])
                                                  (Let (some (implode (lit "v7")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "exec"))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "build_funs"))),
                                                                        Ident («namespace».Short (implode (lit "v17")))]],
                                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                                            Ident
                                                              («namespace».Short
                                                                (implode (lit "compute_default_clock")))],
                                                        App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "to_ce"))),
                                                                    Ident («namespace».Short (implode (lit "v17")))],
                                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                                            Ident («namespace».Short (implode (lit "v19")))]])
                                                    (Let (some (implode (lit "v6")))
                                                      (App Opapp
                                                        [Ident («namespace».Short (implode (lit "mk_eq"))),
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v23"))),
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "cv2term"))),
                                                                  Ident («namespace».Short (implode (lit "v7")))]]])
                                                      (Con (some («namespace».Short (implode (lit "Sequent"))))
                                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                          Ident («namespace».Short (implode (lit "v6")))])))))))))]))
                              [(Pcon (some («namespace».Short (implode (lit "Clash")))) [Pvar (implode (lit "v20"))],
                                  Raise
                                    (Con (some («namespace».Short (implode (lit "Failure"))))
                                      [Lit (StrLit (implode (lit "impossible")))]))]))))])) ∧
          compute_add_v =
              Closure
                (merge_env empty_env
                  (merge_env candle_kernelProg_env_55
                    (merge_env candle_kernelProg_env_4
                      (merge_env candle_kernelProg_env_3
                        (merge_env ml_hol_kernel_funsProg_env_118
                          (merge_env ml_hol_kernel_funsProg_env_115
                            (merge_env ml_hol_kernel_funsProg_env_114
                              (merge_env ml_hol_kernel_funsProg_env_103
                                (merge_env ml_hol_kernel_funsProg_env_100
                                  (merge_env ml_hol_kernel_funsProg_env_99
                                    (merge_env ml_hol_kernel_funsProg_env_98
                                      (merge_env ml_hol_kernel_funsProg_env_93
                                        (merge_env ml_hol_kernel_funsProg_env_91
                                          (merge_env ml_hol_kernel_funsProg_env_90
                                            (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                (merge_env ml_hol_kernel_funsProg_env_76
                                                  (merge_env ml_hol_kernel_funsProg_env_64
                                                    (merge_env ml_hol_kernel_funsProg_env_52
                                                      (merge_env ml_hol_kernel_funsProg_env_49
                                                        (merge_env ml_hol_kernel_funsProg_env_48
                                                          (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                              (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                  (merge_env ml_hol_kernel_funsProg_env_25
                                                                    (merge_env ml_hol_kernel_funsProg_env_23
                                                                      (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                          (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env))))))))))))))))))))))))))))))
                (implode (lit "v8"))
                (Fun (implode (lit "v9"))
                  (Let none
                    (Assert (Ident («namespace».Short (implode (lit "v8"))))
                      (ListA (ConsA («namespace».Short (implode (lit "Sequent"))))))
                    (Let none
                      (Assert (Ident («namespace».Short (implode (lit "v9"))))
                        (ConsA («namespace».Short (implode (lit "Const")))))
                      (If
                        (App (Arith ast.Not BoolT)
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "compute_init"))),
                                Ident («namespace».Short (implode (lit "v8")))]])
                        (Raise
                          (Con (some («namespace».Short (implode (lit "Failure"))))
                            [Lit (StrLit (implode (lit "compute_add: wrong theorems provided for initialization")))]))
                        (Handle
                          (Let (some (implode (lit "v7")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "dest_binary"))),
                                    Con (some («namespace».Short (implode (lit "Const"))))
                                      [Lit (StrLit (implode (lit "+"))),
                                        Con (some («namespace».Short (implode (lit "Tyapp"))))
                                          [Lit (StrLit (implode (lit "fun"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                  [Lit (StrLit (implode (lit "num"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                      [Lit (StrLit (implode (lit "fun"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                              [Lit (StrLit (implode (lit "num"))),
                                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                                  [Lit (StrLit (implode (lit "num"))),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                Ident («namespace».Short (implode (lit "v9")))])
                            (Mat (Ident («namespace».Short (implode (lit "v7"))))
                              [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                  Let (some (implode (lit "v4")))
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "dest_numeral"))),
                                        Ident («namespace».Short (implode (lit "v6")))])
                                    (Let (some (implode (lit "v3")))
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "dest_numeral"))),
                                          Ident («namespace».Short (implode (lit "v5")))])
                                      (Let (some (implode (lit "v2")))
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "num2bit"))),
                                            App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                Ident («namespace».Short (implode (lit "v3")))]])
                                        (Let (some (implode (lit "v1")))
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "mk_eq"))),
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v9"))),
                                                  Con (some («namespace».Short (implode (lit "Comb"))))
                                                    [Con (some («namespace».Short (implode (lit "Const"))))
                                                        [Lit (StrLit (implode (lit "NUMERAL"))),
                                                          Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                            [Lit (StrLit (implode (lit "fun"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                                    [Lit (StrLit (implode (lit "num"))),
                                                                      Con (some («namespace».Short (implode (lit "[]"))))
                                                                        []],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some («namespace».Short (implode (lit "Tyapp"))))
                                                                        [Lit (StrLit (implode (lit "num"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []],
                                                                      Con (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]],
                                                      Ident («namespace».Short (implode (lit "v2")))]]])
                                          (Con (some («namespace».Short (implode (lit "Sequent"))))
                                            [Con (some («namespace».Short (implode (lit "[]")))) [],
                                              Ident («namespace».Short (implode (lit "v1")))])))))]))
                          [(Pvar (implode (lit "v")),
                              Raise
                                (Con (some («namespace».Short (implode (lit "Failure"))))
                                  [Lit (StrLit (implode (lit "compute_add")))]))]))))) ∧
            Kernel_print_thm_v =
                Closure
                  (merge_env empty_env
                    (merge_env candle_kernelProg_env_3
                      (merge_env ml_hol_kernel_funsProg_env_118
                        (merge_env ml_hol_kernel_funsProg_env_115
                          (merge_env ml_hol_kernel_funsProg_env_114
                            (merge_env ml_hol_kernel_funsProg_env_103
                              (merge_env ml_hol_kernel_funsProg_env_100
                                (merge_env ml_hol_kernel_funsProg_env_99
                                  (merge_env ml_hol_kernel_funsProg_env_98
                                    (merge_env ml_hol_kernel_funsProg_env_93
                                      (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                          (merge_env ml_hol_kernel_funsProg_env_87
                                            (merge_env ml_hol_kernel_funsProg_env_83
                                              (merge_env ml_hol_kernel_funsProg_env_76
                                                (merge_env ml_hol_kernel_funsProg_env_64
                                                  (merge_env ml_hol_kernel_funsProg_env_52
                                                    (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                        (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                            (merge_env ml_hol_kernel_funsProg_env_29
                                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                                (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                    (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                        (merge_env ml_hol_kernel_funsProg_env_4
                                                                          init_env))))))))))))))))))))))))))))
                  (implode (lit "th"))
                  (Mat (Ident («namespace».Short (implode (lit "th"))))
                    [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                          [Pvar (implode (lit "tms")), Pvar (implode (lit "c"))],
                        Let (some (implode (lit "ctxt")))
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "!"))),
                              Ident («namespace».Short (implode (lit "the_context")))])
                          (Let (some (implode (lit "str")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "thm_to_string"))),
                                    Ident («namespace».Short (implode (lit "ctxt")))],
                                Ident («namespace».Short (implode (lit "th")))])
                            (Let (some (implode (lit " v0")))
                              (App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "Word8"))
                                      («namespace».Short (implode (lit "fromInt")))),
                                  Lit (IntLit (int_of_num 0))])
                              (Let (some (implode (lit "arr")))
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Word8Array"))
                                            («namespace».Short (implode (lit "array")))),
                                        Lit (IntLit (int_of_num 0))],
                                    Ident («namespace».Short (implode (lit " v0")))])
                                (App (FFI (implode (lit "kernel_ffi")))
                                  [Ident («namespace».Short (implode (lit "str"))),
                                    Ident («namespace».Short (implode (lit "arr")))])))))]) ∧
              new_specification_v =
                  Closure
                    (merge_env ml_hol_kernel_funsProg_env_109
                      (merge_env ml_hol_kernel_funsProg_env_103
                        (merge_env ml_hol_kernel_funsProg_env_100
                          (merge_env ml_hol_kernel_funsProg_env_99
                            (merge_env ml_hol_kernel_funsProg_env_98
                              (merge_env ml_hol_kernel_funsProg_env_93
                                (merge_env ml_hol_kernel_funsProg_env_91
                                  (merge_env ml_hol_kernel_funsProg_env_90
                                    (merge_env ml_hol_kernel_funsProg_env_87
                                      (merge_env ml_hol_kernel_funsProg_env_83
                                        (merge_env ml_hol_kernel_funsProg_env_76
                                          (merge_env ml_hol_kernel_funsProg_env_64
                                            (merge_env ml_hol_kernel_funsProg_env_52
                                              (merge_env ml_hol_kernel_funsProg_env_49
                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                  (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                        (merge_env ml_hol_kernel_funsProg_env_26
                                                          (merge_env ml_hol_kernel_funsProg_env_25
                                                            (merge_env ml_hol_kernel_funsProg_env_23
                                                              (merge_env ml_hol_kernel_funsProg_env_20
                                                                (merge_env empty_env
                                                                  (merge_env ml_hol_kernel_funsProg_env_4
                                                                    init_env))))))))))))))))))))))))
                    (implode (lit "v28"))
                    (Mat (Ident («namespace».Short (implode (lit "v28"))))
                      [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                            (MAP Pvar [implode (lit "v27"), implode (lit "v26")]),
                          Let (some (implode (lit "v25")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "map_1"))),
                                    Fun (implode (lit "v7"))
                                      (Let (some (implode (lit "v6")))
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "dest_eq"))),
                                            Ident («namespace».Short (implode (lit "v7")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                              Let (some (implode (lit "v3")))
                                                (App Opapp
                                                  [Ident («namespace».Short (implode (lit "dest_var"))),
                                                    Ident («namespace».Short (implode (lit "v5")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                      If
                                                        (App (Arith ast.Not BoolT)
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short (implode (lit "freesin_aux"))),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v4")))]])
                                                        (Raise
                                                          (Con (some («namespace».Short (implode (lit "Failure"))))
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "String"))
                                                                          («namespace».Short (implode (lit "strcat")))),
                                                                      App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Long (implode (lit "String"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "strcat")))),
                                                                              Lit
                                                                                (StrLit
                                                                                  (implode
                                                                                    (lit
                                                                                      "new_specification: witness for ")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))]],
                                                                  Lit (StrLit (implode (lit " not closed")))]]))
                                                        (If
                                                          (App (Arith ast.Not BoolT)
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident («namespace».Short (implode (lit "subset"))),
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "type_vars_in_term_aux"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v4")))]],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "tyvars_aux"))),
                                                                      Ident («namespace».Short (implode (lit "v1")))]]])
                                                          (Raise
                                                            (Con (some («namespace».Short (implode (lit "Failure"))))
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "String"))
                                                                            («namespace».Short (implode (lit "strcat")))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "String"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "strcat")))),
                                                                                Lit
                                                                                  (StrLit
                                                                                    (implode
                                                                                      (lit
                                                                                        "new_specification: type variables for ")))],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v2")))]],
                                                                    Lit
                                                                      (StrLit
                                                                        (implode (lit " not contained in the type")))]]))
                                                          (Con none
                                                            [Con none
                                                                [Ident («namespace».Short (implode (lit "v2"))),
                                                                  Ident («namespace».Short (implode (lit "v1")))],
                                                              Ident («namespace».Short (implode (lit "v4")))])))]))]))],
                                Ident («namespace».Short (implode (lit "v27")))])
                            (Let (some (implode (lit "v24")))
                              (App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Ident («namespace».Short (implode (lit "fst")))],
                                  Ident («namespace».Short (implode (lit "v25")))])
                              (If
                                (App (Arith ast.Not BoolT)
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freesin_aux"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    Fun (implode (lit "v10"))
                                                      (Mat (Ident («namespace».Short (implode (lit "v10"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                                            Con (some («namespace».Short (implode (lit "Var"))))
                                                              [Ident («namespace».Short (implode (lit "v9"))),
                                                                Ident («namespace».Short (implode (lit "v8")))])])],
                                                Ident («namespace».Short (implode (lit "v24")))]],
                                        Ident («namespace».Short (implode (lit "v26")))]])
                                (Raise
                                  (Con (some («namespace».Short (implode (lit "Failure"))))
                                    [Lit
                                        (StrLit
                                          (implode
                                            (lit "new_specification: specification not closed by the definitions")))]))
                                (Let (some (implode (lit "v23")))
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "add_constants"))),
                                      Ident («namespace».Short (implode (lit "v24")))])
                                  (Let (some (implode (lit "v22")))
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "add_def"))),
                                        Con (some («namespace».Short (implode (lit "Constspec"))))
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    Fun (implode (lit "v16"))
                                                      (Mat (Ident («namespace».Short (implode (lit "v16"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                                                            App Opapp
                                                              [Mat (Ident («namespace».Short (implode (lit "v15"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v13")),
                                                                          Pvar (implode (lit "v12"))],
                                                                      Fun (implode (lit "v11"))
                                                                        (Con none
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v13"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v11")))]))],
                                                                Ident («namespace».Short (implode (lit "v14")))])])],
                                                Ident («namespace».Short (implode (lit "v25")))],
                                            Ident («namespace».Short (implode (lit "v26")))]])
                                    (Let (some (implode (lit "v18")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Fun (implode (lit "v21"))
                                                (Mat (Ident («namespace».Short (implode (lit "v21"))))
                                                  [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "Const"))))
                                                            [Ident («namespace».Short (implode (lit "v20"))),
                                                              Ident («namespace».Short (implode (lit "v19")))],
                                                          Con (some («namespace».Short (implode (lit "Var"))))
                                                            [Ident («namespace».Short (implode (lit "v20"))),
                                                              Ident («namespace».Short (implode (lit "v19")))]])])],
                                          Ident («namespace».Short (implode (lit "v24")))])
                                      (Let (some (implode (lit "v17")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "variant"))),
                                                Ident («namespace».Short (implode (lit "v18")))],
                                            Ident («namespace».Short (implode (lit "v26")))])
                                        (Con (some («namespace».Short (implode (lit "Sequent"))))
                                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                                            Ident («namespace».Short (implode (lit "v17")))]))))))))]) ∧
                new_basic_type_definition_v =
                    Closure
                      (merge_env ml_hol_kernel_funsProg_env_113
                        (merge_env ml_hol_kernel_funsProg_env_103
                          (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                              (merge_env ml_hol_kernel_funsProg_env_98
                                (merge_env ml_hol_kernel_funsProg_env_93
                                  (merge_env ml_hol_kernel_funsProg_env_91
                                    (merge_env ml_hol_kernel_funsProg_env_90
                                      (merge_env ml_hol_kernel_funsProg_env_87
                                        (merge_env ml_hol_kernel_funsProg_env_83
                                          (merge_env ml_hol_kernel_funsProg_env_76
                                            (merge_env ml_hol_kernel_funsProg_env_64
                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                (merge_env ml_hol_kernel_funsProg_env_49
                                                  (merge_env ml_hol_kernel_funsProg_env_48
                                                    (merge_env ml_hol_kernel_funsProg_env_41
                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                        (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                              (merge_env ml_hol_kernel_funsProg_env_23
                                                                (merge_env ml_hol_kernel_funsProg_env_20
                                                                  (merge_env empty_env
                                                                    (merge_env ml_hol_kernel_funsProg_env_4
                                                                      init_env))))))))))))))))))))))))
                      (implode (lit "v34"))
                      (Mat (Ident («namespace».Short (implode (lit "v34"))))
                        [(Pcon none [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                            Mat (Ident («namespace».Short (implode (lit "v32"))))
                              [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                  Mat (Ident («namespace».Short (implode (lit "v30"))))
                                    [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                                        Let none (Assert (Ident («namespace».Short (implode (lit "v33")))) (PrimA StrT))
                                          (Let none
                                            (Assert (Ident («namespace».Short (implode (lit "v31")))) (PrimA StrT))
                                            (Let none
                                              (Assert (Ident («namespace».Short (implode (lit "v29")))) (PrimA StrT))
                                              (Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                                      (MAP Pvar [implode (lit "v27"), implode (lit "v26")]),
                                                    Let (some (implode (lit "v25")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "type_of"))),
                                                              Ident («namespace».Short (implode (lit "get_type_arity")))],
                                                          Ident («namespace».Short (implode (lit "v33")))])
                                                      (Let (some (implode (lit "v24")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "type_of"))),
                                                                Ident
                                                                  («namespace».Short (implode (lit "get_const_type")))],
                                                            Ident («namespace».Short (implode (lit "v31")))])
                                                        (Let (some (implode (lit "v23")))
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "type_of"))),
                                                                  Ident
                                                                    («namespace».Short (implode (lit "get_const_type")))],
                                                              Ident («namespace».Short (implode (lit "v29")))])
                                                          (If (Ident («namespace».Short (implode (lit "v25"))))
                                                            (Raise
                                                              (Con (some («namespace».Short (implode (lit "Failure"))))
                                                                [Lit
                                                                    (StrLit
                                                                      (implode
                                                                        (lit
                                                                          "new_basic_type_definition: Type already defined")))]))
                                                            (If
                                                              (Log Orelse
                                                                (Ident («namespace».Short (implode (lit "v24"))))
                                                                (Ident («namespace».Short (implode (lit "v23")))))
                                                              (Raise
                                                                (Con (some («namespace».Short (implode (lit "Failure"))))
                                                                  [Lit
                                                                      (StrLit
                                                                        (implode
                                                                          (lit
                                                                            "new_basic_type_definition: Constant(s) already in use")))]))
                                                              (If
                                                                (App (Test ast.Equal StrT)
                                                                  [Ident («namespace».Short (implode (lit "v31"))),
                                                                    Ident («namespace».Short (implode (lit "v29")))])
                                                                (Raise
                                                                  (Con
                                                                    (some («namespace».Short (implode (lit "Failure"))))
                                                                    [Lit
                                                                        (StrLit
                                                                          (implode
                                                                            (lit
                                                                              "new_basic_type_definition: Constants must be distinct")))]))
                                                                (If
                                                                  (App (Arith ast.Not BoolT)
                                                                    [App Equality
                                                                        [Ident («namespace».Short (implode (lit "v27"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]])
                                                                  (Raise
                                                                    (Con
                                                                      (some («namespace».Short (implode (lit "Failure"))))
                                                                      [Lit
                                                                          (StrLit
                                                                            (implode
                                                                              (lit
                                                                                "new_basic_type_definition: Assumptions in theorem")))]))
                                                                  (Let (some (implode (lit "v22")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "try"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "dest_comb")))],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v26")))],
                                                                        Lit
                                                                          (StrLit
                                                                            (implode
                                                                              (lit
                                                                                "new_basic_type_definition: Not a combination")))])
                                                                    (Mat (Ident («namespace».Short (implode (lit "v22"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v21")),
                                                                              Pvar (implode (lit "v20"))],
                                                                          If
                                                                            (App (Arith ast.Not BoolT)
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "freesin_aux"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v21")))]])
                                                                            (Raise
                                                                              (Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Failure"))))
                                                                                [Lit
                                                                                    (StrLit
                                                                                      (implode
                                                                                        (lit
                                                                                          "new_basic_type_definition: Predicate is not closed")))]))
                                                                            (Let (some (implode (lit "v16")))
                                                                              (App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "List"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "map")))),
                                                                                      Fun (implode (lit "v17"))
                                                                                        (Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Tyvar"))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v17")))])],
                                                                                  App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode (lit "List"))
                                                                                              («namespace».Short
                                                                                                (implode (lit "map")))),
                                                                                          Fun (implode (lit "v18"))
                                                                                            (App Implode
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v18")))])],
                                                                                      App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Long
                                                                                                  (implode (lit "List"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "sort")))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "string_le")))],
                                                                                          App Opapp
                                                                                            [App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit "List"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "map")))),
                                                                                                  Fun
                                                                                                    (implode (lit "v19"))
                                                                                                    (App Explode
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v19")))])],
                                                                                              App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "type_vars_in_term_aux"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "v21")))]]]]])
                                                                              (Let (some (implode (lit "v15")))
                                                                                (App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "type_of_aux"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v20")))])
                                                                                (Let (some (implode (lit "v14")))
                                                                                  (App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "add_type"))),
                                                                                      Con none
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v33"))),
                                                                                          App Opapp
                                                                                            [Ident
                                                                                                («namespace».Long
                                                                                                  (implode (lit "List"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "length")))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v16")))]]])
                                                                                  (Let (some (implode (lit "v13")))
                                                                                    (App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "mk_type"))),
                                                                                        Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v33"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v16")))]])
                                                                                    (Let (some (implode (lit "v12")))
                                                                                      (App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "add_constants"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Con none
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v31"))),
                                                                                                  App Opapp
                                                                                                    [App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "mk_fun_ty"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v15")))],
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v13")))]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode (lit "::"))))
                                                                                                [Con none
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit "v29"))),
                                                                                                      App Opapp
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "mk_fun_ty"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v13")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v15")))]],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []]]])
                                                                                      (Let (some (implode (lit "v11")))
                                                                                        (App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "add_def"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Typedefn"))))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v33"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v21"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v31"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v29")))]])
                                                                                        (Let (some (implode (lit "v10")))
                                                                                          (App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "mk_const"))),
                                                                                              Con none
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v29"))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []]])
                                                                                          (Let (some (implode (lit "v9")))
                                                                                            (App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "mk_const"))),
                                                                                                Con none
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v31"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit "[]"))))
                                                                                                      []]])
                                                                                            (Let
                                                                                              (some (implode (lit "v8")))
                                                                                              (App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "mk_var"))),
                                                                                                  Con none
                                                                                                    [Lit
                                                                                                        (StrLit
                                                                                                          (implode
                                                                                                            (lit "a"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v13")))]])
                                                                                              (Let
                                                                                                (some
                                                                                                  (implode (lit "v7")))
                                                                                                (App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "mk_var"))),
                                                                                                    Con none
                                                                                                      [Lit
                                                                                                          (StrLit
                                                                                                            (implode
                                                                                                              (lit "r"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v15")))]])
                                                                                                (Let
                                                                                                  (some
                                                                                                    (implode (lit "v6")))
                                                                                                  (App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "mk_comb"))),
                                                                                                      Con none
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v10"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v8")))]])
                                                                                                  (Let
                                                                                                    (some
                                                                                                      (implode
                                                                                                        (lit "v5")))
                                                                                                    (App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "safe_mk_eq"))),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Comb"))))
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v9"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v6")))]],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v8")))])
                                                                                                    (Let
                                                                                                      (some
                                                                                                        (implode
                                                                                                          (lit "v4")))
                                                                                                      (App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "mk_comb"))),
                                                                                                          Con none
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v9"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v7")))]])
                                                                                                      (Let
                                                                                                        (some
                                                                                                          (implode
                                                                                                            (lit "v3")))
                                                                                                        (App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "mk_comb"))),
                                                                                                            Con none
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v10"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v4")))]])
                                                                                                        (Let
                                                                                                          (some
                                                                                                            (implode
                                                                                                              (lit "v2")))
                                                                                                          (App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "safe_mk_eq"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v3")))],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v7")))])
                                                                                                          (Let
                                                                                                            (some
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v1")))
                                                                                                            (App Opapp
                                                                                                              [App Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "safe_mk_eq"))),
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Comb"))))
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v21"))),
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v7")))]],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v2")))])
                                                                                                            (Con none
                                                                                                              [Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Sequent"))))
                                                                                                                  [Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "[]"))))
                                                                                                                      [],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v5")))],
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Sequent"))))
                                                                                                                  [Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "[]"))))
                                                                                                                      [],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v1")))]]))))))))))))))))))])))))))))]))))])])]) ∧
                  new_basic_definition_v =
                      Closure
                        (merge_env ml_hol_kernel_funsProg_env_110
                          (merge_env ml_hol_kernel_funsProg_env_103
                            (merge_env ml_hol_kernel_funsProg_env_100
                              (merge_env ml_hol_kernel_funsProg_env_99
                                (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                    (merge_env ml_hol_kernel_funsProg_env_91
                                      (merge_env ml_hol_kernel_funsProg_env_90
                                        (merge_env ml_hol_kernel_funsProg_env_87
                                          (merge_env ml_hol_kernel_funsProg_env_83
                                            (merge_env ml_hol_kernel_funsProg_env_76
                                              (merge_env ml_hol_kernel_funsProg_env_64
                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                  (merge_env ml_hol_kernel_funsProg_env_49
                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                      (merge_env ml_hol_kernel_funsProg_env_41
                                                        (merge_env ml_hol_kernel_funsProg_env_34
                                                          (merge_env ml_hol_kernel_funsProg_env_29
                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                              (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                  (merge_env ml_hol_kernel_funsProg_env_20
                                                                    (merge_env empty_env
                                                                      (merge_env ml_hol_kernel_funsProg_env_4
                                                                        init_env))))))))))))))))))))))))
                        (implode (lit "v2"))
                        (Let none
                          (Assert (Ident («namespace».Short (implode (lit "v2"))))
                            (ConsA («namespace».Short (implode (lit "Const")))))
                          (Let (some (implode (lit "v1")))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "ASSUME"))),
                                Ident («namespace».Short (implode (lit "v2")))])
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "new_specification"))),
                                Ident («namespace».Short (implode (lit "v1")))]))) ∧
                    new_axiom_v =
                        Closure
                          (merge_env ml_hol_kernel_funsProg_env_96
                            (merge_env ml_hol_kernel_funsProg_env_93
                              (merge_env ml_hol_kernel_funsProg_env_91
                                (merge_env ml_hol_kernel_funsProg_env_90
                                  (merge_env ml_hol_kernel_funsProg_env_87
                                    (merge_env ml_hol_kernel_funsProg_env_83
                                      (merge_env ml_hol_kernel_funsProg_env_76
                                        (merge_env ml_hol_kernel_funsProg_env_64
                                          (merge_env ml_hol_kernel_funsProg_env_52
                                            (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                  (merge_env ml_hol_kernel_funsProg_env_34
                                                    (merge_env ml_hol_kernel_funsProg_env_29
                                                      (merge_env ml_hol_kernel_funsProg_env_26
                                                        (merge_env ml_hol_kernel_funsProg_env_25
                                                          (merge_env ml_hol_kernel_funsProg_env_23
                                                            (merge_env ml_hol_kernel_funsProg_env_20
                                                              (merge_env empty_env
                                                                (merge_env ml_hol_kernel_funsProg_env_4
                                                                  init_env))))))))))))))))))))
                          (implode (lit "v6"))
                          (Let none
                            (Assert (Ident («namespace».Short (implode (lit "v6"))))
                              (ConsA («namespace».Short (implode (lit "Const")))))
                            (Let (some (implode (lit "v5")))
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "type_of_aux"))),
                                  Ident («namespace».Short (implode (lit "v6")))])
                              (If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Ident («namespace».Short (implode (lit "bool_ty")))])
                                (Let (some (implode (lit "v4")))
                                  (Con (some («namespace».Short (implode (lit "Sequent"))))
                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                      Ident («namespace».Short (implode (lit "v6")))])
                                  (Let (some (implode (lit "v3")))
                                    (App Opderef [Ident («namespace».Short (implode (lit "the_axioms")))])
                                    (Let (some (implode (lit "v2")))
                                      (App Opassign
                                        [Ident («namespace».Short (implode (lit "the_axioms"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Ident («namespace».Short (implode (lit "v3")))]])
                                      (Let (some (implode (lit "v1")))
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "add_def"))),
                                            Con (some («namespace».Short (implode (lit "Newaxiom"))))
                                              [Ident («namespace».Short (implode (lit "v6")))]])
                                        (Ident («namespace».Short (implode (lit "v4"))))))))
                                (Raise
                                  (Con (some («namespace».Short (implode (lit "Failure"))))
                                    [Lit (StrLit (implode (lit "new_axiom: Not a proposition")))]))))) ∧
                      axioms_v =
                          Closure
                            (merge_env empty_env
                              (merge_env ml_hol_kernel_funsProg_env_115
                                (merge_env ml_hol_kernel_funsProg_env_114
                                  (merge_env ml_hol_kernel_funsProg_env_103
                                    (merge_env ml_hol_kernel_funsProg_env_100
                                      (merge_env ml_hol_kernel_funsProg_env_99
                                        (merge_env ml_hol_kernel_funsProg_env_98
                                          (merge_env ml_hol_kernel_funsProg_env_93
                                            (merge_env ml_hol_kernel_funsProg_env_91
                                              (merge_env ml_hol_kernel_funsProg_env_90
                                                (merge_env ml_hol_kernel_funsProg_env_87
                                                  (merge_env ml_hol_kernel_funsProg_env_83
                                                    (merge_env ml_hol_kernel_funsProg_env_76
                                                      (merge_env ml_hol_kernel_funsProg_env_64
                                                        (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                            (merge_env ml_hol_kernel_funsProg_env_48
                                                              (merge_env ml_hol_kernel_funsProg_env_41
                                                                (merge_env ml_hol_kernel_funsProg_env_34
                                                                  (merge_env ml_hol_kernel_funsProg_env_29
                                                                    (merge_env ml_hol_kernel_funsProg_env_26
                                                                      (merge_env ml_hol_kernel_funsProg_env_25
                                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                                          (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                              (merge_env ml_hol_kernel_funsProg_env_4
                                                                                init_env))))))))))))))))))))))))))
                            (implode (lit "v1"))
                            (Mat (Ident («namespace».Short (implode (lit "v1"))))
                              [(Pcon none [], App Opderef [Ident («namespace».Short (implode (lit "the_axioms")))])]) ∧
                        inst_1_v =
                            Closure
                              (merge_env ml_hol_kernel_funsProg_env_112
                                (merge_env ml_hol_kernel_funsProg_env_103
                                  (merge_env ml_hol_kernel_funsProg_env_100
                                    (merge_env ml_hol_kernel_funsProg_env_99
                                      (merge_env ml_hol_kernel_funsProg_env_98
                                        (merge_env ml_hol_kernel_funsProg_env_93
                                          (merge_env ml_hol_kernel_funsProg_env_91
                                            (merge_env ml_hol_kernel_funsProg_env_90
                                              (merge_env ml_hol_kernel_funsProg_env_87
                                                (merge_env ml_hol_kernel_funsProg_env_83
                                                  (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                      (merge_env ml_hol_kernel_funsProg_env_52
                                                        (merge_env ml_hol_kernel_funsProg_env_49
                                                          (merge_env ml_hol_kernel_funsProg_env_48
                                                            (merge_env ml_hol_kernel_funsProg_env_41
                                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                                          (merge_env empty_env
                                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env))))))))))))))))))))))))
                              (implode (lit "v5"))
                              (Fun (implode (lit "v6"))
                                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                        (MAP Pvar [implode (lit "v4"), implode (lit "v3")]),
                                      Let none
                                        (Assert (Ident («namespace».Short (implode (lit "v5"))))
                                          (ListA
                                            (TupleA
                                              [ConsA («namespace».Short (implode (lit "Const"))),
                                                ConsA («namespace».Short (implode (lit "Const")))])))
                                        (Let (some (implode (lit "v2")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "image"))),
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "vsubst"))),
                                                      Ident («namespace».Short (implode (lit "v5")))]],
                                              Ident («namespace».Short (implode (lit "v4")))])
                                          (Let (some (implode (lit "v1")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "vsubst"))),
                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                Ident («namespace».Short (implode (lit "v3")))])
                                            (Con (some («namespace».Short (implode (lit "Sequent"))))
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Ident («namespace».Short (implode (lit "v1")))]))))])) ∧
                          inst_type_v =
                              Closure
                                (merge_env ml_hol_kernel_funsProg_env_111
                                  (merge_env ml_hol_kernel_funsProg_env_103
                                    (merge_env ml_hol_kernel_funsProg_env_100
                                      (merge_env ml_hol_kernel_funsProg_env_99
                                        (merge_env ml_hol_kernel_funsProg_env_98
                                          (merge_env ml_hol_kernel_funsProg_env_93
                                            (merge_env ml_hol_kernel_funsProg_env_91
                                              (merge_env ml_hol_kernel_funsProg_env_90
                                                (merge_env ml_hol_kernel_funsProg_env_87
                                                  (merge_env ml_hol_kernel_funsProg_env_83
                                                    (merge_env ml_hol_kernel_funsProg_env_76
                                                      (merge_env ml_hol_kernel_funsProg_env_64
                                                        (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                            (merge_env ml_hol_kernel_funsProg_env_48
                                                              (merge_env ml_hol_kernel_funsProg_env_41
                                                                (merge_env ml_hol_kernel_funsProg_env_34
                                                                  (merge_env ml_hol_kernel_funsProg_env_29
                                                                    (merge_env ml_hol_kernel_funsProg_env_26
                                                                      (merge_env ml_hol_kernel_funsProg_env_25
                                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                                          (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                              (merge_env ml_hol_kernel_funsProg_env_4
                                                                                init_env))))))))))))))))))))))))
                                (implode (lit "v5"))
                                (Fun (implode (lit "v6"))
                                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                          (MAP Pvar [implode (lit "v4"), implode (lit "v3")]),
                                        Let none
                                          (Assert (Ident («namespace».Short (implode (lit "v5"))))
                                            (ListA
                                              (TupleA
                                                [ConsA («namespace».Short (implode (lit "Tyvar"))),
                                                  ConsA («namespace».Short (implode (lit "Tyvar")))])))
                                          (Let (some (implode (lit "v2")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "image"))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "inst"))),
                                                        Ident («namespace».Short (implode (lit "v5")))]],
                                                Ident («namespace».Short (implode (lit "v4")))])
                                            (Let (some (implode (lit "v1")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "inst"))),
                                                      Ident («namespace».Short (implode (lit "v5")))],
                                                  Ident («namespace».Short (implode (lit "v3")))])
                                              (Con (some («namespace».Short (implode (lit "Sequent"))))
                                                [Ident («namespace».Short (implode (lit "v2"))),
                                                  Ident («namespace».Short (implode (lit "v1")))]))))])) ∧
                            deduct_antisym_rule_v =
                                Closure
                                  (merge_env ml_hol_kernel_funsProg_env_108
                                    (merge_env ml_hol_kernel_funsProg_env_103
                                      (merge_env ml_hol_kernel_funsProg_env_100
                                        (merge_env ml_hol_kernel_funsProg_env_99
                                          (merge_env ml_hol_kernel_funsProg_env_98
                                            (merge_env ml_hol_kernel_funsProg_env_93
                                              (merge_env ml_hol_kernel_funsProg_env_91
                                                (merge_env ml_hol_kernel_funsProg_env_90
                                                  (merge_env ml_hol_kernel_funsProg_env_87
                                                    (merge_env ml_hol_kernel_funsProg_env_83
                                                      (merge_env ml_hol_kernel_funsProg_env_76
                                                        (merge_env ml_hol_kernel_funsProg_env_64
                                                          (merge_env ml_hol_kernel_funsProg_env_52
                                                            (merge_env ml_hol_kernel_funsProg_env_49
                                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                  (merge_env ml_hol_kernel_funsProg_env_34
                                                                    (merge_env ml_hol_kernel_funsProg_env_29
                                                                      (merge_env ml_hol_kernel_funsProg_env_26
                                                                        (merge_env ml_hol_kernel_funsProg_env_25
                                                                          (merge_env ml_hol_kernel_funsProg_env_23
                                                                            (merge_env ml_hol_kernel_funsProg_env_20
                                                                              (merge_env empty_env
                                                                                (merge_env ml_hol_kernel_funsProg_env_4
                                                                                  init_env))))))))))))))))))))))))
                                  (implode (lit "v9"))
                                  (Fun (implode (lit "v8"))
                                    (Mat (Ident («namespace».Short (implode (lit "v9"))))
                                      [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                            (MAP Pvar [implode (lit "v7"), implode (lit "v6")]),
                                          Mat (Ident («namespace».Short (implode (lit "v8"))))
                                            [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                                  (MAP Pvar [implode (lit "v5"), implode (lit "v4")]),
                                                Let (some (implode (lit "v3")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "term_remove"))),
                                                          Ident («namespace».Short (implode (lit "v4")))],
                                                      Ident («namespace».Short (implode (lit "v7")))])
                                                  (Let (some (implode (lit "v2")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "term_remove"))),
                                                            Ident («namespace».Short (implode (lit "v6")))],
                                                        Ident («namespace».Short (implode (lit "v5")))])
                                                    (Let (some (implode (lit "v1")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "safe_mk_eq"))),
                                                              Ident («namespace».Short (implode (lit "v6")))],
                                                          Ident («namespace».Short (implode (lit "v4")))])
                                                      (Con (some («namespace».Short (implode (lit "Sequent"))))
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "term_union"))),
                                                                  Ident («namespace».Short (implode (lit "v3")))],
                                                              Ident («namespace».Short (implode (lit "v2")))],
                                                          Ident («namespace».Short (implode (lit "v1")))]))))])])) ∧
                              eq_mp_v =
                                  Closure
                                    (merge_env ml_hol_kernel_funsProg_env_94
                                      (merge_env ml_hol_kernel_funsProg_env_93
                                        (merge_env ml_hol_kernel_funsProg_env_91
                                          (merge_env ml_hol_kernel_funsProg_env_90
                                            (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                (merge_env ml_hol_kernel_funsProg_env_76
                                                  (merge_env ml_hol_kernel_funsProg_env_64
                                                    (merge_env ml_hol_kernel_funsProg_env_52
                                                      (merge_env ml_hol_kernel_funsProg_env_49
                                                        (merge_env ml_hol_kernel_funsProg_env_48
                                                          (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                              (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                  (merge_env ml_hol_kernel_funsProg_env_25
                                                                    (merge_env ml_hol_kernel_funsProg_env_23
                                                                      (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                          (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env))))))))))))))))))))
                                    (implode (lit "v24"))
                                    (Fun (implode (lit "v23"))
                                      (Mat (Ident («namespace».Short (implode (lit "v24"))))
                                        [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                              (MAP Pvar [implode (lit "v22"), implode (lit "v21")]),
                                            Mat (Ident («namespace».Short (implode (lit "v23"))))
                                              [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                                    (MAP Pvar [implode (lit "v20"), implode (lit "v19")]),
                                                  Mat (Ident («namespace».Short (implode (lit "v21"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "Comb"))))
                                                          [Pcon (some («namespace».Short (implode (lit "Comb"))))
                                                              [Pcon (some («namespace».Short (implode (lit "Const"))))
                                                                  [Plit (StrLit (implode (lit "="))),
                                                                    Pvar (implode (lit "v14"))],
                                                                Pvar (implode (lit "v12"))],
                                                            Pvar (implode (lit "v11"))],
                                                        If
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "aconv"))),
                                                                  Ident («namespace».Short (implode (lit "v12")))],
                                                              Ident («namespace».Short (implode (lit "v19")))])
                                                          (Con (some («namespace».Short (implode (lit "Sequent"))))
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "term_union"))),
                                                                      Ident («namespace».Short (implode (lit "v22")))],
                                                                  Ident («namespace».Short (implode (lit "v20")))],
                                                              Ident («namespace».Short (implode (lit "v11")))])
                                                          (Raise
                                                            (Con (some («namespace».Short (implode (lit "Failure"))))
                                                              [Lit (StrLit (implode (lit "EQ_MP")))]))),
                                                      (Pvar (implode (lit "v18")),
                                                        Raise
                                                          (Con (some («namespace».Short (implode (lit "Failure"))))
                                                            [Lit (StrLit (implode (lit "EQ_MP")))]))])])])) ∧
                                assume_v =
                                    Closure
                                      (merge_env ml_hol_kernel_funsProg_env_95
                                        (merge_env ml_hol_kernel_funsProg_env_93
                                          (merge_env ml_hol_kernel_funsProg_env_91
                                            (merge_env ml_hol_kernel_funsProg_env_90
                                              (merge_env ml_hol_kernel_funsProg_env_87
                                                (merge_env ml_hol_kernel_funsProg_env_83
                                                  (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                      (merge_env ml_hol_kernel_funsProg_env_52
                                                        (merge_env ml_hol_kernel_funsProg_env_49
                                                          (merge_env ml_hol_kernel_funsProg_env_48
                                                            (merge_env ml_hol_kernel_funsProg_env_41
                                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                                          (merge_env empty_env
                                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env))))))))))))))))))))
                                      (implode (lit "v2"))
                                      (Let none
                                        (Assert (Ident («namespace».Short (implode (lit "v2"))))
                                          (ConsA («namespace».Short (implode (lit "Const")))))
                                        (Let (some (implode (lit "v1")))
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "type_of_aux"))),
                                              Ident («namespace».Short (implode (lit "v2")))])
                                          (If
                                            (App Equality
                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                Ident («namespace».Short (implode (lit "bool_ty")))])
                                            (Con (some («namespace».Short (implode (lit "Sequent"))))
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Ident («namespace».Short (implode (lit "v2")))])
                                            (Raise
                                              (Con (some («namespace».Short (implode (lit "Failure"))))
                                                [Lit (StrLit (implode (lit "ASSUME: not a proposition")))]))))) ∧
                                  beta_v =
                                      Closure
                                        (merge_env ml_hol_kernel_funsProg_env_107
                                          (merge_env ml_hol_kernel_funsProg_env_103
                                            (merge_env ml_hol_kernel_funsProg_env_100
                                              (merge_env ml_hol_kernel_funsProg_env_99
                                                (merge_env ml_hol_kernel_funsProg_env_98
                                                  (merge_env ml_hol_kernel_funsProg_env_93
                                                    (merge_env ml_hol_kernel_funsProg_env_91
                                                      (merge_env ml_hol_kernel_funsProg_env_90
                                                        (merge_env ml_hol_kernel_funsProg_env_87
                                                          (merge_env ml_hol_kernel_funsProg_env_83
                                                            (merge_env ml_hol_kernel_funsProg_env_76
                                                              (merge_env ml_hol_kernel_funsProg_env_64
                                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                                  (merge_env ml_hol_kernel_funsProg_env_49
                                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                                      (merge_env ml_hol_kernel_funsProg_env_41
                                                                        (merge_env ml_hol_kernel_funsProg_env_34
                                                                          (merge_env ml_hol_kernel_funsProg_env_29
                                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                                              (merge_env ml_hol_kernel_funsProg_env_25
                                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env ml_hol_kernel_funsProg_env_20
                                                                                    (merge_env empty_env
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_4
                                                                                        init_env))))))))))))))))))))))))
                                        (implode (lit "v20"))
                                        (Let none
                                          (Assert (Ident («namespace».Short (implode (lit "v20"))))
                                            (ConsA («namespace».Short (implode (lit "Const")))))
                                          (Mat (Ident («namespace».Short (implode (lit "v20"))))
                                            [(Pcon (some («namespace».Short (implode (lit "Comb"))))
                                                  [Pcon (some («namespace».Short (implode (lit "Abs"))))
                                                      [Pvar (implode (lit "v15")), Pvar (implode (lit "v13"))],
                                                    Pvar (implode (lit "v12"))],
                                                If
                                                  (App Equality
                                                    [Ident («namespace».Short (implode (lit "v12"))),
                                                      Ident («namespace».Short (implode (lit "v15")))])
                                                  (Let (some (implode (lit "v11")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "safe_mk_eq"))),
                                                            Ident («namespace».Short (implode (lit "v20")))],
                                                        Ident («namespace».Short (implode (lit "v13")))])
                                                    (Con (some («namespace».Short (implode (lit "Sequent"))))
                                                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                        Ident («namespace».Short (implode (lit "v11")))]))
                                                  (Raise
                                                    (Con (some («namespace».Short (implode (lit "Failure"))))
                                                      [Lit (StrLit (implode (lit "BETA: not a trivial beta-redex")))]))),
                                              (Pvar (implode (lit "v19")),
                                                Raise
                                                  (Con (some («namespace».Short (implode (lit "Failure"))))
                                                    [Lit (StrLit (implode (lit "BETA: not a trivial beta-redex")))]))])) ∧
                                    abs_1_v =
                                        Closure
                                          (merge_env ml_hol_kernel_funsProg_env_106
                                            (merge_env ml_hol_kernel_funsProg_env_103
                                              (merge_env ml_hol_kernel_funsProg_env_100
                                                (merge_env ml_hol_kernel_funsProg_env_99
                                                  (merge_env ml_hol_kernel_funsProg_env_98
                                                    (merge_env ml_hol_kernel_funsProg_env_93
                                                      (merge_env ml_hol_kernel_funsProg_env_91
                                                        (merge_env ml_hol_kernel_funsProg_env_90
                                                          (merge_env ml_hol_kernel_funsProg_env_87
                                                            (merge_env ml_hol_kernel_funsProg_env_83
                                                              (merge_env ml_hol_kernel_funsProg_env_76
                                                                (merge_env ml_hol_kernel_funsProg_env_64
                                                                  (merge_env ml_hol_kernel_funsProg_env_52
                                                                    (merge_env ml_hol_kernel_funsProg_env_49
                                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                                        (merge_env ml_hol_kernel_funsProg_env_41
                                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                                            (merge_env ml_hol_kernel_funsProg_env_29
                                                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                                                (merge_env ml_hol_kernel_funsProg_env_25
                                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_20
                                                                                      (merge_env empty_env
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_4
                                                                                          init_env))))))))))))))))))))))))
                                          (implode (lit "v40"))
                                          (Fun (implode (lit "v41"))
                                            (Mat (Ident («namespace».Short (implode (lit "v41"))))
                                              [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                                    (MAP Pvar [implode (lit "v39"), implode (lit "v38")]),
                                                  Let none
                                                    (Assert (Ident («namespace».Short (implode (lit "v40"))))
                                                      (ConsA («namespace».Short (implode (lit "Const")))))
                                                    (Mat
                                                      (Con none
                                                        [Ident («namespace».Short (implode (lit "v40"))),
                                                          Ident («namespace».Short (implode (lit "v38")))])
                                                      [(Pcon none
                                                            [Pcon (some («namespace».Short (implode (lit "Var"))))
                                                                [Pvar (implode (lit "v27")), Pvar (implode (lit "v25"))],
                                                              Pcon (some («namespace».Short (implode (lit "Comb"))))
                                                                [Pcon (some («namespace».Short (implode (lit "Comb"))))
                                                                    [Pcon
                                                                        (some («namespace».Short (implode (lit "Const"))))
                                                                        [Plit (StrLit (implode (lit "="))),
                                                                          Pvar (implode (lit "v23"))],
                                                                      Pvar (implode (lit "v21"))],
                                                                  Pvar (implode (lit "v20"))]],
                                                          If
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "exists")))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "vfree_in_aux"))),
                                                                        Ident («namespace».Short (implode (lit "v40")))]],
                                                                Ident («namespace».Short (implode (lit "v39")))])
                                                            (Raise
                                                              (Con (some («namespace».Short (implode (lit "Failure"))))
                                                                [Lit
                                                                    (StrLit
                                                                      (implode
                                                                        (lit "ABS: variable is free in assumptions")))]))
                                                            (Let (some (implode (lit "v19")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "safe_mk_eq"))),
                                                                      Con (some («namespace».Short (implode (lit "Abs"))))
                                                                        [Ident («namespace».Short (implode (lit "v40"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v21")))]],
                                                                  Con (some («namespace».Short (implode (lit "Abs"))))
                                                                    [Ident («namespace».Short (implode (lit "v40"))),
                                                                      Ident («namespace».Short (implode (lit "v20")))]])
                                                              (Con (some («namespace».Short (implode (lit "Sequent"))))
                                                                [Ident («namespace».Short (implode (lit "v39"))),
                                                                  Ident («namespace».Short (implode (lit "v19")))]))),
                                                        (Pcon none
                                                            [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                                                          Raise
                                                            (Con (some («namespace».Short (implode (lit "Failure"))))
                                                              [Lit
                                                                  (StrLit
                                                                    (implode (lit "ABS: not an equation")))]))]))])) ∧
                                      mk_comb_1_v =
                                          Closure
                                            (merge_env ml_hol_kernel_funsProg_env_105
                                              (merge_env ml_hol_kernel_funsProg_env_103
                                                (merge_env ml_hol_kernel_funsProg_env_100
                                                  (merge_env ml_hol_kernel_funsProg_env_99
                                                    (merge_env ml_hol_kernel_funsProg_env_98
                                                      (merge_env ml_hol_kernel_funsProg_env_93
                                                        (merge_env ml_hol_kernel_funsProg_env_91
                                                          (merge_env ml_hol_kernel_funsProg_env_90
                                                            (merge_env ml_hol_kernel_funsProg_env_87
                                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                                (merge_env ml_hol_kernel_funsProg_env_76
                                                                  (merge_env ml_hol_kernel_funsProg_env_64
                                                                    (merge_env ml_hol_kernel_funsProg_env_52
                                                                      (merge_env ml_hol_kernel_funsProg_env_49
                                                                        (merge_env ml_hol_kernel_funsProg_env_48
                                                                          (merge_env ml_hol_kernel_funsProg_env_41
                                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                                              (merge_env ml_hol_kernel_funsProg_env_29
                                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                                  (merge_env ml_hol_kernel_funsProg_env_25
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_23
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_20
                                                                                        (merge_env empty_env
                                                                                          (merge_env
                                                                                            ml_hol_kernel_funsProg_env_4
                                                                                            init_env))))))))))))))))))))))))
                                            (implode (lit "v64"))
                                            (Mat (Ident («namespace».Short (implode (lit "v64"))))
                                              [(Pcon none [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v63"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                                          (MAP Pvar [implode (lit "v61"), implode (lit "v60")]),
                                                        Mat (Ident («namespace».Short (implode (lit "v62"))))
                                                          [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                                                (MAP Pvar [implode (lit "v59"), implode (lit "v58")]),
                                                              Mat
                                                                (Con none
                                                                  [Ident («namespace».Short (implode (lit "v60"))),
                                                                    Ident («namespace».Short (implode (lit "v58")))])
                                                                [(Pcon none
                                                                      [Pcon
                                                                          (some
                                                                            («namespace».Short (implode (lit "Comb"))))
                                                                          [Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Comb"))))
                                                                              [Pcon
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Const"))))
                                                                                  [Plit (StrLit (implode (lit "="))),
                                                                                    Pvar (implode (lit "v47"))],
                                                                                Pvar (implode (lit "v45"))],
                                                                            Pvar (implode (lit "v43"))],
                                                                        Pcon
                                                                          (some
                                                                            («namespace».Short (implode (lit "Comb"))))
                                                                          [Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Comb"))))
                                                                              [Pcon
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Const"))))
                                                                                  [Plit (StrLit (implode (lit "="))),
                                                                                    Pvar (implode (lit "v41"))],
                                                                                Pvar (implode (lit "v39"))],
                                                                            Pvar (implode (lit "v38"))]],
                                                                    Let (some (implode (lit "v37")))
                                                                      (App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "type_of_aux"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v43")))])
                                                                      (Mat
                                                                        (Ident («namespace».Short (implode (lit "v37"))))
                                                                        [(Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Tyapp"))))
                                                                              [Plit (StrLit (implode (lit "fun"))),
                                                                                Pcon
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Pvar (implode (lit "v32")),
                                                                                    Pcon
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Pvar (implode (lit "v31")),
                                                                                        Pcon
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]],
                                                                            Let (some (implode (lit "v30")))
                                                                              (App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "type_of_aux"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v38")))])
                                                                              (If
                                                                                (App Equality
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v30"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v32")))])
                                                                                (Let (some (implode (lit "v29")))
                                                                                  (App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "safe_mk_eq"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "Comb"))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v45"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v39")))]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Comb"))))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v43"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v38")))]])
                                                                                  (Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Sequent"))))
                                                                                    [App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "term_union"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v61")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v59")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v29")))]))
                                                                                (Raise
                                                                                  (Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Failure"))))
                                                                                    [Lit
                                                                                        (StrLit
                                                                                          (implode
                                                                                            (lit
                                                                                              "MK_COMB: types do not agree")))])))),
                                                                          (Pvar (implode (lit "v36")),
                                                                            Raise
                                                                              (Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Failure"))))
                                                                                [Lit
                                                                                    (StrLit
                                                                                      (implode
                                                                                        (lit
                                                                                          "MK_COMB: types do not agree")))]))])),
                                                                  (Pcon none
                                                                      [Pvar (implode (lit "v56")),
                                                                        Pvar (implode (lit "v55"))],
                                                                    Raise
                                                                      (Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Failure"))))
                                                                        [Lit
                                                                            (StrLit
                                                                              (implode
                                                                                (lit
                                                                                  "MK_COMB: not both equations")))]))])])])]) ∧
                                        trans_v =
                                            Closure
                                              (merge_env ml_hol_kernel_funsProg_env_104
                                                (merge_env ml_hol_kernel_funsProg_env_103
                                                  (merge_env ml_hol_kernel_funsProg_env_100
                                                    (merge_env ml_hol_kernel_funsProg_env_99
                                                      (merge_env ml_hol_kernel_funsProg_env_98
                                                        (merge_env ml_hol_kernel_funsProg_env_93
                                                          (merge_env ml_hol_kernel_funsProg_env_91
                                                            (merge_env ml_hol_kernel_funsProg_env_90
                                                              (merge_env ml_hol_kernel_funsProg_env_87
                                                                (merge_env ml_hol_kernel_funsProg_env_83
                                                                  (merge_env ml_hol_kernel_funsProg_env_76
                                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                                      (merge_env ml_hol_kernel_funsProg_env_52
                                                                        (merge_env ml_hol_kernel_funsProg_env_49
                                                                          (merge_env ml_hol_kernel_funsProg_env_48
                                                                            (merge_env ml_hol_kernel_funsProg_env_41
                                                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_25
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_23
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_20
                                                                                          (merge_env empty_env
                                                                                            (merge_env
                                                                                              ml_hol_kernel_funsProg_env_4
                                                                                              init_env))))))))))))))))))))))))
                                              (implode (lit "v48"))
                                              (Fun (implode (lit "v47"))
                                                (Mat (Ident («namespace».Short (implode (lit "v48"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                                        (MAP Pvar [implode (lit "v46"), implode (lit "v45")]),
                                                      Mat (Ident («namespace».Short (implode (lit "v47"))))
                                                        [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                                              (MAP Pvar [implode (lit "v44"), implode (lit "v43")]),
                                                            Mat
                                                              (Con none
                                                                [Ident («namespace».Short (implode (lit "v45"))),
                                                                  Ident («namespace».Short (implode (lit "v43")))])
                                                              [(Pcon none
                                                                    [Pcon
                                                                        (some («namespace».Short (implode (lit "Comb"))))
                                                                        [Pvar (implode (lit "v38")),
                                                                          Pvar (implode (lit "v36"))],
                                                                      Pcon
                                                                        (some («namespace».Short (implode (lit "Comb"))))
                                                                        [Pcon
                                                                            (some
                                                                              («namespace».Short (implode (lit "Comb"))))
                                                                            [Pcon
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Const"))))
                                                                                [Plit (StrLit (implode (lit "="))),
                                                                                  Pvar (implode (lit "v34"))],
                                                                              Pvar (implode (lit "v32"))],
                                                                          Pvar (implode (lit "v31"))]],
                                                                  Mat (Ident («namespace».Short (implode (lit "v38"))))
                                                                    [(Pcon
                                                                          (some
                                                                            («namespace».Short (implode (lit "Comb"))))
                                                                          [Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Const"))))
                                                                              [Plit (StrLit (implode (lit "="))),
                                                                                Pvar (implode (lit "v26"))],
                                                                            Pvar (implode (lit "v25"))],
                                                                        If
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "aconv"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v36")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v32")))])
                                                                          (Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Sequent"))))
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "term_union"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v46")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v44")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Comb"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v38"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v31")))]])
                                                                          (Raise
                                                                            (Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Failure"))))
                                                                              [Lit (StrLit (implode (lit "TRANS")))]))),
                                                                      (Pvar (implode (lit "v30")),
                                                                        Raise
                                                                          (Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Failure"))))
                                                                            [Lit (StrLit (implode (lit "TRANS")))]))]),
                                                                (Pvar (implode (lit "v42")),
                                                                  Raise
                                                                    (Con
                                                                      (some («namespace».Short (implode (lit "Failure"))))
                                                                      [Lit (StrLit (implode (lit "TRANS")))]))])])])) ∧
                                          refl_v =
                                              Closure
                                                (merge_env empty_env
                                                  (merge_env ml_hol_kernel_funsProg_env_103
                                                    (merge_env ml_hol_kernel_funsProg_env_100
                                                      (merge_env ml_hol_kernel_funsProg_env_99
                                                        (merge_env ml_hol_kernel_funsProg_env_98
                                                          (merge_env ml_hol_kernel_funsProg_env_93
                                                            (merge_env ml_hol_kernel_funsProg_env_91
                                                              (merge_env ml_hol_kernel_funsProg_env_90
                                                                (merge_env ml_hol_kernel_funsProg_env_87
                                                                  (merge_env ml_hol_kernel_funsProg_env_83
                                                                    (merge_env ml_hol_kernel_funsProg_env_76
                                                                      (merge_env ml_hol_kernel_funsProg_env_64
                                                                        (merge_env ml_hol_kernel_funsProg_env_52
                                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                                            (merge_env ml_hol_kernel_funsProg_env_48
                                                                              (merge_env ml_hol_kernel_funsProg_env_41
                                                                                (merge_env ml_hol_kernel_funsProg_env_34
                                                                                  (merge_env ml_hol_kernel_funsProg_env_29
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_26
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_25
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_23
                                                                                          (merge_env
                                                                                            ml_hol_kernel_funsProg_env_20
                                                                                            (merge_env empty_env
                                                                                              (merge_env
                                                                                                ml_hol_kernel_funsProg_env_4
                                                                                                init_env))))))))))))))))))))))))
                                                (implode (lit "v2"))
                                                (Let none
                                                  (Assert (Ident («namespace».Short (implode (lit "v2"))))
                                                    (ConsA («namespace».Short (implode (lit "Const")))))
                                                  (Let (some (implode (lit "v1")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "safe_mk_eq"))),
                                                            Ident («namespace».Short (implode (lit "v2")))],
                                                        Ident («namespace».Short (implode (lit "v2")))])
                                                    (Con (some («namespace».Short (implode (lit "Sequent"))))
                                                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                        Ident («namespace».Short (implode (lit "v1")))]))) ∧
                                            concl_v =
                                                Closure
                                                  (merge_env ml_hol_kernel_funsProg_env_51
                                                    (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                        (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                            (merge_env ml_hol_kernel_funsProg_env_29
                                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                                (merge_env ml_hol_kernel_funsProg_env_25
                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                    (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                        (merge_env ml_hol_kernel_funsProg_env_4
                                                                          init_env))))))))))))
                                                  (implode (lit "v3"))
                                                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                        Ident («namespace».Short (implode (lit "v1"))))]) ∧
                                              hyp_v =
                                                  Closure
                                                    (merge_env ml_hol_kernel_funsProg_env_50
                                                      (merge_env ml_hol_kernel_funsProg_env_49
                                                        (merge_env ml_hol_kernel_funsProg_env_48
                                                          (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                              (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                  (merge_env ml_hol_kernel_funsProg_env_25
                                                                    (merge_env ml_hol_kernel_funsProg_env_23
                                                                      (merge_env ml_hol_kernel_funsProg_env_20
                                                                        (merge_env empty_env
                                                                          (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env))))))))))))
                                                    (implode (lit "v3"))
                                                    (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                          Ident («namespace».Short (implode (lit "v2"))))]) ∧
                                                dest_thm_v =
                                                    Closure
                                                      (merge_env empty_env
                                                        (merge_env ml_hol_kernel_funsProg_env_49
                                                          (merge_env ml_hol_kernel_funsProg_env_48
                                                            (merge_env ml_hol_kernel_funsProg_env_41
                                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                                          (merge_env empty_env
                                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                                              init_env))))))))))))
                                                      (implode (lit "v3"))
                                                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                        [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                                                              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                                Ident («namespace».Short (implode (lit "v1")))])]) ∧
                                                  dest_eq_v =
                                                      Closure
                                                        (merge_env ml_hol_kernel_funsProg_env_72
                                                          (merge_env ml_hol_kernel_funsProg_env_64
                                                            (merge_env ml_hol_kernel_funsProg_env_52
                                                              (merge_env ml_hol_kernel_funsProg_env_49
                                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                                  (merge_env ml_hol_kernel_funsProg_env_41
                                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                        (merge_env ml_hol_kernel_funsProg_env_26
                                                                          (merge_env ml_hol_kernel_funsProg_env_25
                                                                            (merge_env ml_hol_kernel_funsProg_env_23
                                                                              (merge_env ml_hol_kernel_funsProg_env_20
                                                                                (merge_env empty_env
                                                                                  (merge_env ml_hol_kernel_funsProg_env_4
                                                                                    init_env))))))))))))))
                                                        (implode (lit "v19"))
                                                        (Let none
                                                          (Assert (Ident («namespace».Short (implode (lit "v19"))))
                                                            (ConsA («namespace».Short (implode (lit "Const")))))
                                                          (Mat (Ident («namespace».Short (implode (lit "v19"))))
                                                            [(Pcon (some («namespace».Short (implode (lit "Comb"))))
                                                                  [Pcon (some («namespace».Short (implode (lit "Comb"))))
                                                                      [Pcon
                                                                          (some
                                                                            («namespace».Short (implode (lit "Const"))))
                                                                          [Plit (StrLit (implode (lit "="))),
                                                                            Pvar (implode (lit "v14"))],
                                                                        Pvar (implode (lit "v12"))],
                                                                    Pvar (implode (lit "v11"))],
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v12"))),
                                                                    Ident («namespace».Short (implode (lit "v11")))]),
                                                              (Pvar (implode (lit "v18")),
                                                                Raise
                                                                  (Con
                                                                    (some («namespace».Short (implode (lit "Failure"))))
                                                                    [Lit (StrLit (implode (lit "dest_eq")))]))])) ∧
                                                    rator_v =
                                                        Closure
                                                          (merge_env ml_hol_kernel_funsProg_env_70
                                                            (merge_env ml_hol_kernel_funsProg_env_64
                                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                                (merge_env ml_hol_kernel_funsProg_env_49
                                                                  (merge_env ml_hol_kernel_funsProg_env_48
                                                                    (merge_env ml_hol_kernel_funsProg_env_41
                                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                                        (merge_env ml_hol_kernel_funsProg_env_29
                                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                              (merge_env ml_hol_kernel_funsProg_env_23
                                                                                (merge_env ml_hol_kernel_funsProg_env_20
                                                                                  (merge_env empty_env
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_4
                                                                                      init_env))))))))))))))
                                                          (implode (lit "v13"))
                                                          (Let none
                                                            (Assert (Ident («namespace».Short (implode (lit "v13"))))
                                                              (ConsA («namespace».Short (implode (lit "Const")))))
                                                            (Mat (Ident («namespace».Short (implode (lit "v13"))))
                                                              [(Pcon (some («namespace».Short (implode (lit "Comb"))))
                                                                    [Pvar (implode (lit "v8")),
                                                                      Pvar (implode (lit "v7"))],
                                                                  Ident («namespace».Short (implode (lit "v8")))),
                                                                (Pvar (implode (lit "v12")),
                                                                  Raise
                                                                    (Con
                                                                      (some («namespace».Short (implode (lit "Failure"))))
                                                                      [Lit
                                                                          (StrLit
                                                                            (implode
                                                                              (lit "rator: Not a combination")))]))])) ∧
                                                      rand_v =
                                                          Closure
                                                            (merge_env ml_hol_kernel_funsProg_env_71
                                                              (merge_env ml_hol_kernel_funsProg_env_64
                                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                                  (merge_env ml_hol_kernel_funsProg_env_49
                                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                                      (merge_env ml_hol_kernel_funsProg_env_41
                                                                        (merge_env ml_hol_kernel_funsProg_env_34
                                                                          (merge_env ml_hol_kernel_funsProg_env_29
                                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                                              (merge_env ml_hol_kernel_funsProg_env_25
                                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env ml_hol_kernel_funsProg_env_20
                                                                                    (merge_env empty_env
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_4
                                                                                        init_env))))))))))))))
                                                            (implode (lit "v13"))
                                                            (Let none
                                                              (Assert (Ident («namespace».Short (implode (lit "v13"))))
                                                                (ConsA («namespace».Short (implode (lit "Const")))))
                                                              (Mat (Ident («namespace».Short (implode (lit "v13"))))
                                                                [(Pcon (some («namespace».Short (implode (lit "Comb"))))
                                                                      [Pvar (implode (lit "v8")),
                                                                        Pvar (implode (lit "v7"))],
                                                                    Ident («namespace».Short (implode (lit "v7")))),
                                                                  (Pvar (implode (lit "v12")),
                                                                    Raise
                                                                      (Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Failure"))))
                                                                        [Lit
                                                                            (StrLit
                                                                              (implode
                                                                                (lit "rand: Not a combination")))]))])) ∧
                                                        inst_v =
                                                            Closure
                                                              (merge_env empty_env
                                                                (merge_env ml_hol_kernel_funsProg_env_99
                                                                  (merge_env ml_hol_kernel_funsProg_env_98
                                                                    (merge_env ml_hol_kernel_funsProg_env_93
                                                                      (merge_env ml_hol_kernel_funsProg_env_91
                                                                        (merge_env ml_hol_kernel_funsProg_env_90
                                                                          (merge_env ml_hol_kernel_funsProg_env_87
                                                                            (merge_env ml_hol_kernel_funsProg_env_83
                                                                              (merge_env ml_hol_kernel_funsProg_env_76
                                                                                (merge_env ml_hol_kernel_funsProg_env_64
                                                                                  (merge_env ml_hol_kernel_funsProg_env_52
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_49
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_48
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_41
                                                                                          (merge_env
                                                                                            ml_hol_kernel_funsProg_env_34
                                                                                            (merge_env
                                                                                              ml_hol_kernel_funsProg_env_29
                                                                                              (merge_env
                                                                                                ml_hol_kernel_funsProg_env_26
                                                                                                (merge_env
                                                                                                  ml_hol_kernel_funsProg_env_25
                                                                                                  (merge_env
                                                                                                    ml_hol_kernel_funsProg_env_23
                                                                                                    (merge_env
                                                                                                      ml_hol_kernel_funsProg_env_20
                                                                                                      (merge_env empty_env
                                                                                                        (merge_env
                                                                                                          ml_hol_kernel_funsProg_env_4
                                                                                                          init_env))))))))))))))))))))))
                                                              (implode (lit "v2"))
                                                              (Fun (implode (lit "v1"))
                                                                (Let none
                                                                  (Assert (Ident («namespace».Short (implode (lit "v2"))))
                                                                    (ListA
                                                                      (TupleA
                                                                        [ConsA
                                                                            («namespace».Short (implode (lit "Tyvar"))),
                                                                          ConsA
                                                                            («namespace».Short
                                                                              (implode (lit "Tyvar")))])))
                                                                  (Let none
                                                                    (Assert
                                                                      (Ident («namespace».Short (implode (lit "v1"))))
                                                                      (ConsA («namespace».Short (implode (lit "Const")))))
                                                                    (If
                                                                      (App Equality
                                                                        [Ident («namespace».Short (implode (lit "v2"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []])
                                                                      (Ident («namespace».Short (implode (lit "v1"))))
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "inst_aux"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []],
                                                                              Ident
                                                                                («namespace».Short (implode (lit "v2")))],
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v1")))]))))) ∧
                                                          vsubst_v =
                                                              Closure
                                                                (merge_env ml_hol_kernel_funsProg_env_97
                                                                  (merge_env ml_hol_kernel_funsProg_env_93
                                                                    (merge_env ml_hol_kernel_funsProg_env_91
                                                                      (merge_env ml_hol_kernel_funsProg_env_90
                                                                        (merge_env ml_hol_kernel_funsProg_env_87
                                                                          (merge_env ml_hol_kernel_funsProg_env_83
                                                                            (merge_env ml_hol_kernel_funsProg_env_76
                                                                              (merge_env ml_hol_kernel_funsProg_env_64
                                                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                                                  (merge_env ml_hol_kernel_funsProg_env_49
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_48
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_41
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_34
                                                                                          (merge_env
                                                                                            ml_hol_kernel_funsProg_env_29
                                                                                            (merge_env
                                                                                              ml_hol_kernel_funsProg_env_26
                                                                                              (merge_env
                                                                                                ml_hol_kernel_funsProg_env_25
                                                                                                (merge_env
                                                                                                  ml_hol_kernel_funsProg_env_23
                                                                                                  (merge_env
                                                                                                    ml_hol_kernel_funsProg_env_20
                                                                                                    (merge_env empty_env
                                                                                                      (merge_env
                                                                                                        ml_hol_kernel_funsProg_env_4
                                                                                                        init_env))))))))))))))))))))
                                                                (implode (lit "v7"))
                                                                (Fun (implode (lit "v8"))
                                                                  (Let none
                                                                    (Assert
                                                                      (Ident («namespace».Short (implode (lit "v7"))))
                                                                      (ListA
                                                                        (TupleA
                                                                          [ConsA
                                                                              («namespace».Short (implode (lit "Const"))),
                                                                            ConsA
                                                                              («namespace».Short
                                                                                (implode (lit "Const")))])))
                                                                    (Let none
                                                                      (Assert
                                                                        (Ident («namespace».Short (implode (lit "v8"))))
                                                                        (ConsA
                                                                          («namespace».Short (implode (lit "Const")))))
                                                                      (If
                                                                        (App Equality
                                                                          [Ident («namespace».Short (implode (lit "v7"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short (implode (lit "[]"))))
                                                                              []])
                                                                        (Ident («namespace».Short (implode (lit "v8"))))
                                                                        (Let (some (implode (lit "v6")))
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "forall"))),
                                                                                  Fun (implode (lit "v5"))
                                                                                    (Mat
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5"))))
                                                                                      [(Pcon none
                                                                                            [Pvar (implode (lit "v4")),
                                                                                              Pvar (implode (lit "v3"))],
                                                                                          Let (some (implode (lit "v2")))
                                                                                            (App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "type_of_aux"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v4")))])
                                                                                            (Let
                                                                                              (some (implode (lit "v1")))
                                                                                              (App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "dest_var"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v3")))])
                                                                                              (App Equality
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v2"))),
                                                                                                  App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit "snd"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v1")))]])))])],
                                                                              Ident
                                                                                («namespace».Short (implode (lit "v7")))])
                                                                          (If
                                                                            (Ident
                                                                              («namespace».Short (implode (lit "v6"))))
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "variant"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v7")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v8")))])
                                                                            (Raise
                                                                              (Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Failure"))))
                                                                                [Lit
                                                                                    (StrLit
                                                                                      (implode
                                                                                        (lit
                                                                                          "vsubst: Bad substitution list")))])))))))) ∧
                                                            call_variant_v =
                                                                Closure
                                                                  (merge_env ml_hol_kernel_funsProg_env_47
                                                                    (merge_env ml_hol_kernel_funsProg_env_41
                                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                                        (merge_env ml_hol_kernel_funsProg_env_29
                                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                              (merge_env ml_hol_kernel_funsProg_env_23
                                                                                (merge_env ml_hol_kernel_funsProg_env_20
                                                                                  (merge_env empty_env
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_4
                                                                                      init_env))))))))))
                                                                  (implode (lit "v1"))
                                                                  (Fun (implode (lit "v2"))
                                                                    (Let none
                                                                      (Assert
                                                                        (Ident («namespace».Short (implode (lit "v1"))))
                                                                        (ListA
                                                                          (ConsA
                                                                            («namespace».Short (implode (lit "Const"))))))
                                                                      (Let none
                                                                        (Assert
                                                                          (Ident («namespace».Short (implode (lit "v2"))))
                                                                          (ConsA
                                                                            («namespace».Short (implode (lit "Const")))))
                                                                        (App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "variant_aux"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v2")))])))) ∧
                                                              call_type_vars_in_term_v =
                                                                  Closure
                                                                    (merge_env ml_hol_kernel_funsProg_env_46
                                                                      (merge_env ml_hol_kernel_funsProg_env_41
                                                                        (merge_env ml_hol_kernel_funsProg_env_34
                                                                          (merge_env ml_hol_kernel_funsProg_env_29
                                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                                              (merge_env ml_hol_kernel_funsProg_env_25
                                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env ml_hol_kernel_funsProg_env_20
                                                                                    (merge_env empty_env
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_4
                                                                                        init_env))))))))))
                                                                    (implode (lit "v1"))
                                                                    (Let none
                                                                      (Assert
                                                                        (Ident («namespace».Short (implode (lit "v1"))))
                                                                        (ConsA
                                                                          («namespace».Short (implode (lit "Const")))))
                                                                      (App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "type_vars_in_term_aux"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v1")))])) ∧
                                                                call_vfree_in_v =
                                                                    Closure
                                                                      (merge_env empty_env
                                                                        (merge_env ml_hol_kernel_funsProg_env_41
                                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                                            (merge_env ml_hol_kernel_funsProg_env_29
                                                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                                                (merge_env ml_hol_kernel_funsProg_env_25
                                                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_20
                                                                                      (merge_env empty_env
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_4
                                                                                          init_env))))))))))
                                                                      (implode (lit "v2"))
                                                                      (Fun (implode (lit "v1"))
                                                                        (Let none
                                                                          (Assert
                                                                            (Ident
                                                                              («namespace».Short (implode (lit "v2"))))
                                                                            (ConsA
                                                                              («namespace».Short
                                                                                (implode (lit "Const")))))
                                                                          (Let none
                                                                            (Assert
                                                                              (Ident
                                                                                («namespace».Short (implode (lit "v1"))))
                                                                              (ConsA
                                                                                («namespace».Short
                                                                                  (implode (lit "Const")))))
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "vfree_in_aux"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))])))) ∧
                                                                  call_freesin_v =
                                                                      Closure
                                                                        (merge_env ml_hol_kernel_funsProg_env_42
                                                                          (merge_env ml_hol_kernel_funsProg_env_41
                                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                                              (merge_env ml_hol_kernel_funsProg_env_29
                                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                                  (merge_env ml_hol_kernel_funsProg_env_25
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_23
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_20
                                                                                        (merge_env empty_env
                                                                                          (merge_env
                                                                                            ml_hol_kernel_funsProg_env_4
                                                                                            init_env))))))))))
                                                                        (implode (lit "v1"))
                                                                        (Fun (implode (lit "v2"))
                                                                          (Let none
                                                                            (Assert
                                                                              (Ident
                                                                                («namespace».Short (implode (lit "v1"))))
                                                                              (ListA
                                                                                (ConsA
                                                                                  («namespace».Short
                                                                                    (implode (lit "Const"))))))
                                                                            (Let none
                                                                              (Assert
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v2"))))
                                                                                (ConsA
                                                                                  («namespace».Short
                                                                                    (implode (lit "Const")))))
                                                                              (App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "freesin_aux"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2")))])))) ∧
                                                                    freesl_v =
                                                                        Closure
                                                                          (merge_env ml_hol_kernel_funsProg_env_44
                                                                            (merge_env ml_hol_kernel_funsProg_env_41
                                                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_25
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_23
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_20
                                                                                          (merge_env empty_env
                                                                                            (merge_env
                                                                                              ml_hol_kernel_funsProg_env_4
                                                                                              init_env))))))))))
                                                                          (implode (lit "v1"))
                                                                          (Let none
                                                                            (Assert
                                                                              (Ident
                                                                                («namespace».Short (implode (lit "v1"))))
                                                                              (ListA
                                                                                (ConsA
                                                                                  («namespace».Short
                                                                                    (implode (lit "Const"))))))
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "itlist"))),
                                                                                        App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode (lit "o"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "union_1")))],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "frees_aux")))]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1")))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []])) ∧
                                                                      call_frees_v =
                                                                          Closure
                                                                            (merge_env ml_hol_kernel_funsProg_env_43
                                                                              (merge_env ml_hol_kernel_funsProg_env_41
                                                                                (merge_env ml_hol_kernel_funsProg_env_34
                                                                                  (merge_env ml_hol_kernel_funsProg_env_29
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_26
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_25
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_23
                                                                                          (merge_env
                                                                                            ml_hol_kernel_funsProg_env_20
                                                                                            (merge_env empty_env
                                                                                              (merge_env
                                                                                                ml_hol_kernel_funsProg_env_4
                                                                                                init_env))))))))))
                                                                            (implode (lit "v1"))
                                                                            (Let none
                                                                              (Assert
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1"))))
                                                                                (ConsA
                                                                                  («namespace».Short
                                                                                    (implode (lit "Const")))))
                                                                              (App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "frees_aux"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))])) ∧
                                                                        dest_abs_v =
                                                                            Closure
                                                                              (merge_env ml_hol_kernel_funsProg_env_69
                                                                                (merge_env ml_hol_kernel_funsProg_env_64
                                                                                  (merge_env ml_hol_kernel_funsProg_env_52
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_49
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_48
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_41
                                                                                          (merge_env
                                                                                            ml_hol_kernel_funsProg_env_34
                                                                                            (merge_env
                                                                                              ml_hol_kernel_funsProg_env_29
                                                                                              (merge_env
                                                                                                ml_hol_kernel_funsProg_env_26
                                                                                                (merge_env
                                                                                                  ml_hol_kernel_funsProg_env_25
                                                                                                  (merge_env
                                                                                                    ml_hol_kernel_funsProg_env_23
                                                                                                    (merge_env
                                                                                                      ml_hol_kernel_funsProg_env_20
                                                                                                      (merge_env empty_env
                                                                                                        (merge_env
                                                                                                          ml_hol_kernel_funsProg_env_4
                                                                                                          init_env))))))))))))))
                                                                              (implode (lit "v13"))
                                                                              (Let none
                                                                                (Assert
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v13"))))
                                                                                  (ConsA
                                                                                    («namespace».Short
                                                                                      (implode (lit "Const")))))
                                                                                (Mat
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v13"))))
                                                                                  [(Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Abs"))))
                                                                                        [Pvar (implode (lit "v8")),
                                                                                          Pvar (implode (lit "v7"))],
                                                                                      Con none
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v8"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v7")))]),
                                                                                    (Pvar (implode (lit "v12")),
                                                                                      Raise
                                                                                        (Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Failure"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "dest_abs: not an abstraction")))]))])) ∧
                                                                          dest_comb_v =
                                                                              Closure
                                                                                (merge_env ml_hol_kernel_funsProg_env_68
                                                                                  (merge_env ml_hol_kernel_funsProg_env_64
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_52
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_49
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_48
                                                                                          (merge_env
                                                                                            ml_hol_kernel_funsProg_env_41
                                                                                            (merge_env
                                                                                              ml_hol_kernel_funsProg_env_34
                                                                                              (merge_env
                                                                                                ml_hol_kernel_funsProg_env_29
                                                                                                (merge_env
                                                                                                  ml_hol_kernel_funsProg_env_26
                                                                                                  (merge_env
                                                                                                    ml_hol_kernel_funsProg_env_25
                                                                                                    (merge_env
                                                                                                      ml_hol_kernel_funsProg_env_23
                                                                                                      (merge_env
                                                                                                        ml_hol_kernel_funsProg_env_20
                                                                                                        (merge_env
                                                                                                          empty_env
                                                                                                          (merge_env
                                                                                                            ml_hol_kernel_funsProg_env_4
                                                                                                            init_env))))))))))))))
                                                                                (implode (lit "v13"))
                                                                                (Let none
                                                                                  (Assert
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v13"))))
                                                                                    (ConsA
                                                                                      («namespace».Short
                                                                                        (implode (lit "Const")))))
                                                                                  (Mat
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v13"))))
                                                                                    [(Pcon
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Comb"))))
                                                                                          [Pvar (implode (lit "v8")),
                                                                                            Pvar (implode (lit "v7"))],
                                                                                        Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v8"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v7")))]),
                                                                                      (Pvar (implode (lit "v12")),
                                                                                        Raise
                                                                                          (Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Failure"))))
                                                                                            [Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "dest_comb: not a combination")))]))])) ∧
                                                                            dest_const_v =
                                                                                Closure
                                                                                  (merge_env ml_hol_kernel_funsProg_env_67
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_64
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_52
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_49
                                                                                          (merge_env
                                                                                            ml_hol_kernel_funsProg_env_48
                                                                                            (merge_env
                                                                                              ml_hol_kernel_funsProg_env_41
                                                                                              (merge_env
                                                                                                ml_hol_kernel_funsProg_env_34
                                                                                                (merge_env
                                                                                                  ml_hol_kernel_funsProg_env_29
                                                                                                  (merge_env
                                                                                                    ml_hol_kernel_funsProg_env_26
                                                                                                    (merge_env
                                                                                                      ml_hol_kernel_funsProg_env_25
                                                                                                      (merge_env
                                                                                                        ml_hol_kernel_funsProg_env_23
                                                                                                        (merge_env
                                                                                                          ml_hol_kernel_funsProg_env_20
                                                                                                          (merge_env
                                                                                                            empty_env
                                                                                                            (merge_env
                                                                                                              ml_hol_kernel_funsProg_env_4
                                                                                                              init_env))))))))))))))
                                                                                  (implode (lit "v13"))
                                                                                  (Let none
                                                                                    (Assert
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v13"))))
                                                                                      (ConsA
                                                                                        («namespace».Short
                                                                                          (implode (lit "Const")))))
                                                                                    (Mat
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v13"))))
                                                                                      [(Pcon
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "Const"))))
                                                                                            [Pvar (implode (lit "v8")),
                                                                                              Pvar (implode (lit "v7"))],
                                                                                          Con none
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v8"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v7")))]),
                                                                                        (Pvar (implode (lit "v12")),
                                                                                          Raise
                                                                                            (Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Failure"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "dest_const: not a constant")))]))])) ∧
                                                                              dest_var_v =
                                                                                  Closure
                                                                                    (merge_env
                                                                                      ml_hol_kernel_funsProg_env_66
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_64
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_52
                                                                                          (merge_env
                                                                                            ml_hol_kernel_funsProg_env_49
                                                                                            (merge_env
                                                                                              ml_hol_kernel_funsProg_env_48
                                                                                              (merge_env
                                                                                                ml_hol_kernel_funsProg_env_41
                                                                                                (merge_env
                                                                                                  ml_hol_kernel_funsProg_env_34
                                                                                                  (merge_env
                                                                                                    ml_hol_kernel_funsProg_env_29
                                                                                                    (merge_env
                                                                                                      ml_hol_kernel_funsProg_env_26
                                                                                                      (merge_env
                                                                                                        ml_hol_kernel_funsProg_env_25
                                                                                                        (merge_env
                                                                                                          ml_hol_kernel_funsProg_env_23
                                                                                                          (merge_env
                                                                                                            ml_hol_kernel_funsProg_env_20
                                                                                                            (merge_env
                                                                                                              empty_env
                                                                                                              (merge_env
                                                                                                                ml_hol_kernel_funsProg_env_4
                                                                                                                init_env))))))))))))))
                                                                                    (implode (lit "v13"))
                                                                                    (Let none
                                                                                      (Assert
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v13"))))
                                                                                        (ConsA
                                                                                          («namespace».Short
                                                                                            (implode (lit "Const")))))
                                                                                      (Mat
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v13"))))
                                                                                        [(Pcon
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "Var"))))
                                                                                              [Pvar (implode (lit "v8")),
                                                                                                Pvar
                                                                                                  (implode (lit "v7"))],
                                                                                            Con none
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode (lit "v8"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v7")))]),
                                                                                          (Pvar (implode (lit "v12")),
                                                                                            Raise
                                                                                              (Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Failure"))))
                                                                                                [Lit
                                                                                                    (StrLit
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "dest_var: not a variable")))]))])) ∧
                                                                                mk_comb_v =
                                                                                    Closure
                                                                                      (merge_env
                                                                                        ml_hol_kernel_funsProg_env_85
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_83
                                                                                          (merge_env
                                                                                            ml_hol_kernel_funsProg_env_76
                                                                                            (merge_env
                                                                                              ml_hol_kernel_funsProg_env_64
                                                                                              (merge_env
                                                                                                ml_hol_kernel_funsProg_env_52
                                                                                                (merge_env
                                                                                                  ml_hol_kernel_funsProg_env_49
                                                                                                  (merge_env
                                                                                                    ml_hol_kernel_funsProg_env_48
                                                                                                    (merge_env
                                                                                                      ml_hol_kernel_funsProg_env_41
                                                                                                      (merge_env
                                                                                                        ml_hol_kernel_funsProg_env_34
                                                                                                        (merge_env
                                                                                                          ml_hol_kernel_funsProg_env_29
                                                                                                          (merge_env
                                                                                                            ml_hol_kernel_funsProg_env_26
                                                                                                            (merge_env
                                                                                                              ml_hol_kernel_funsProg_env_25
                                                                                                              (merge_env
                                                                                                                ml_hol_kernel_funsProg_env_23
                                                                                                                (merge_env
                                                                                                                  ml_hol_kernel_funsProg_env_20
                                                                                                                  (merge_env
                                                                                                                    empty_env
                                                                                                                    (merge_env
                                                                                                                      ml_hol_kernel_funsProg_env_4
                                                                                                                      init_env))))))))))))))))
                                                                                      (implode (lit "v17"))
                                                                                      (Mat
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v17"))))
                                                                                        [(Pcon none
                                                                                              [Pvar (implode (lit "v16")),
                                                                                                Pvar
                                                                                                  (implode (lit "v15"))],
                                                                                            Let none
                                                                                              (Assert
                                                                                                (Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v16"))))
                                                                                                (ConsA
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Const")))))
                                                                                              (Let none
                                                                                                (Assert
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v15"))))
                                                                                                  (ConsA
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Const")))))
                                                                                                (Let
                                                                                                  (some
                                                                                                    (implode (lit "v14")))
                                                                                                  (App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "type_of_aux"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v16")))])
                                                                                                  (Let
                                                                                                    (some
                                                                                                      (implode
                                                                                                        (lit "v13")))
                                                                                                    (App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "type_of_aux"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v15")))])
                                                                                                    (Mat
                                                                                                      (Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit "v14"))))
                                                                                                      [(Pcon
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Tyapp"))))
                                                                                                            [Plit
                                                                                                                (StrLit
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "fun"))),
                                                                                                              Pcon
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Pvar
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v8")),
                                                                                                                  Pcon
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [Pvar
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v7")),
                                                                                                                      Pcon
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "[]"))))
                                                                                                                        []]]],
                                                                                                          If
                                                                                                            (App Equality
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v13"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v8")))])
                                                                                                            (Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Comb"))))
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v16"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v15")))])
                                                                                                            (Raise
                                                                                                              (Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Failure"))))
                                                                                                                [Lit
                                                                                                                    (StrLit
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "mk_comb: types do not agree")))]))),
                                                                                                        (Pvar
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v12")),
                                                                                                          Raise
                                                                                                            (Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Failure"))))
                                                                                                              [Lit
                                                                                                                  (StrLit
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "mk_comb: types do not agree")))]))])))))]) ∧
                                                                                  mk_abs_v =
                                                                                      Closure
                                                                                        (merge_env
                                                                                          ml_hol_kernel_funsProg_env_73
                                                                                          (merge_env
                                                                                            ml_hol_kernel_funsProg_env_64
                                                                                            (merge_env
                                                                                              ml_hol_kernel_funsProg_env_52
                                                                                              (merge_env
                                                                                                ml_hol_kernel_funsProg_env_49
                                                                                                (merge_env
                                                                                                  ml_hol_kernel_funsProg_env_48
                                                                                                  (merge_env
                                                                                                    ml_hol_kernel_funsProg_env_41
                                                                                                    (merge_env
                                                                                                      ml_hol_kernel_funsProg_env_34
                                                                                                      (merge_env
                                                                                                        ml_hol_kernel_funsProg_env_29
                                                                                                        (merge_env
                                                                                                          ml_hol_kernel_funsProg_env_26
                                                                                                          (merge_env
                                                                                                            ml_hol_kernel_funsProg_env_25
                                                                                                            (merge_env
                                                                                                              ml_hol_kernel_funsProg_env_23
                                                                                                              (merge_env
                                                                                                                ml_hol_kernel_funsProg_env_20
                                                                                                                (merge_env
                                                                                                                  empty_env
                                                                                                                  (merge_env
                                                                                                                    ml_hol_kernel_funsProg_env_4
                                                                                                                    init_env))))))))))))))
                                                                                        (implode (lit "v15"))
                                                                                        (Mat
                                                                                          (Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v15"))))
                                                                                          [(Pcon none
                                                                                                [Pvar
                                                                                                    (implode (lit "v14")),
                                                                                                  Pvar
                                                                                                    (implode
                                                                                                      (lit "v13"))],
                                                                                              Let none
                                                                                                (Assert
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v14"))))
                                                                                                  (ConsA
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Const")))))
                                                                                                (Let none
                                                                                                  (Assert
                                                                                                    (Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v13"))))
                                                                                                    (ConsA
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Const")))))
                                                                                                  (Mat
                                                                                                    (Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v14"))))
                                                                                                    [(Pcon
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Var"))))
                                                                                                          [Pvar
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v8")),
                                                                                                            Pvar
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v7"))],
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Abs"))))
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v14"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v13")))]),
                                                                                                      (Pvar
                                                                                                          (implode
                                                                                                            (lit "v12")),
                                                                                                        Raise
                                                                                                          (Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Failure"))))
                                                                                                            [Lit
                                                                                                                (StrLit
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "mk_abs: not a variable")))]))])))]) ∧
                                                                                    mk_const_v =
                                                                                        Closure
                                                                                          (merge_env
                                                                                            ml_hol_kernel_funsProg_env_86
                                                                                            (merge_env
                                                                                              ml_hol_kernel_funsProg_env_83
                                                                                              (merge_env
                                                                                                ml_hol_kernel_funsProg_env_76
                                                                                                (merge_env
                                                                                                  ml_hol_kernel_funsProg_env_64
                                                                                                  (merge_env
                                                                                                    ml_hol_kernel_funsProg_env_52
                                                                                                    (merge_env
                                                                                                      ml_hol_kernel_funsProg_env_49
                                                                                                      (merge_env
                                                                                                        ml_hol_kernel_funsProg_env_48
                                                                                                        (merge_env
                                                                                                          ml_hol_kernel_funsProg_env_41
                                                                                                          (merge_env
                                                                                                            ml_hol_kernel_funsProg_env_34
                                                                                                            (merge_env
                                                                                                              ml_hol_kernel_funsProg_env_29
                                                                                                              (merge_env
                                                                                                                ml_hol_kernel_funsProg_env_26
                                                                                                                (merge_env
                                                                                                                  ml_hol_kernel_funsProg_env_25
                                                                                                                  (merge_env
                                                                                                                    ml_hol_kernel_funsProg_env_23
                                                                                                                    (merge_env
                                                                                                                      ml_hol_kernel_funsProg_env_20
                                                                                                                      (merge_env
                                                                                                                        empty_env
                                                                                                                        (merge_env
                                                                                                                          ml_hol_kernel_funsProg_env_4
                                                                                                                          init_env))))))))))))))))
                                                                                          (implode (lit "v4"))
                                                                                          (Mat
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v4"))))
                                                                                            [(Pcon none
                                                                                                  [Pvar
                                                                                                      (implode
                                                                                                        (lit "v3")),
                                                                                                    Pvar
                                                                                                      (implode
                                                                                                        (lit "v2"))],
                                                                                                Let none
                                                                                                  (Assert
                                                                                                    (Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v3"))))
                                                                                                    (PrimA StrT))
                                                                                                  (Let none
                                                                                                    (Assert
                                                                                                      (Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit "v2"))))
                                                                                                      (ListA
                                                                                                        (TupleA
                                                                                                          [ConsA
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Tyvar"))),
                                                                                                            ConsA
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Tyvar")))])))
                                                                                                    (Let
                                                                                                      (some
                                                                                                        (implode
                                                                                                          (lit "v1")))
                                                                                                      (App Opapp
                                                                                                        [App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "try"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "get_const_type")))],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v3")))],
                                                                                                          Lit
                                                                                                            (StrLit
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "mk_const: not a constant name")))])
                                                                                                      (Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Const"))))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v3"))),
                                                                                                          App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "type_subst_aux"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v2")))],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v1")))]]))))]) ∧
                                                                                      mk_var_v =
                                                                                          Closure
                                                                                            (merge_env
                                                                                              ml_hol_kernel_funsProg_env_33
                                                                                              (merge_env
                                                                                                ml_hol_kernel_funsProg_env_29
                                                                                                (merge_env
                                                                                                  ml_hol_kernel_funsProg_env_26
                                                                                                  (merge_env
                                                                                                    ml_hol_kernel_funsProg_env_25
                                                                                                    (merge_env
                                                                                                      ml_hol_kernel_funsProg_env_23
                                                                                                      (merge_env
                                                                                                        ml_hol_kernel_funsProg_env_20
                                                                                                        (merge_env
                                                                                                          empty_env
                                                                                                          (merge_env
                                                                                                            ml_hol_kernel_funsProg_env_4
                                                                                                            init_env))))))))
                                                                                            (implode (lit "v3"))
                                                                                            (Mat
                                                                                              (Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v3"))))
                                                                                              [(Pcon none
                                                                                                    [Pvar
                                                                                                        (implode
                                                                                                          (lit "v2")),
                                                                                                      Pvar
                                                                                                        (implode
                                                                                                          (lit "v1"))],
                                                                                                  Let none
                                                                                                    (Assert
                                                                                                      (Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit "v2"))))
                                                                                                      (PrimA StrT))
                                                                                                    (Let none
                                                                                                      (Assert
                                                                                                        (Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v1"))))
                                                                                                        (ConsA
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Tyvar")))))
                                                                                                      (Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Var"))))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v2"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v1")))])))]) ∧
                                                                                        is_comb_v =
                                                                                            Closure
                                                                                              (merge_env
                                                                                                ml_hol_kernel_funsProg_env_32
                                                                                                (merge_env
                                                                                                  ml_hol_kernel_funsProg_env_29
                                                                                                  (merge_env
                                                                                                    ml_hol_kernel_funsProg_env_26
                                                                                                    (merge_env
                                                                                                      ml_hol_kernel_funsProg_env_25
                                                                                                      (merge_env
                                                                                                        ml_hol_kernel_funsProg_env_23
                                                                                                        (merge_env
                                                                                                          ml_hol_kernel_funsProg_env_20
                                                                                                          (merge_env
                                                                                                            empty_env
                                                                                                            (merge_env
                                                                                                              ml_hol_kernel_funsProg_env_4
                                                                                                              init_env))))))))
                                                                                              (implode (lit "v13"))
                                                                                              (Let none
                                                                                                (Assert
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v13"))))
                                                                                                  (ConsA
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Const")))))
                                                                                                (Mat
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v13"))))
                                                                                                  [(Pcon
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Comb"))))
                                                                                                        [Pvar
                                                                                                            (implode
                                                                                                              (lit "v8")),
                                                                                                          Pvar
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v7"))],
                                                                                                      App
                                                                                                        (Test
                                                                                                          (Compare Leq)
                                                                                                          IntT)
                                                                                                        [Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                0)),
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                0))]),
                                                                                                    (Pvar
                                                                                                        (implode
                                                                                                          (lit "v12")),
                                                                                                      App
                                                                                                        (Test (Compare Lt)
                                                                                                          IntT)
                                                                                                        [Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                0)),
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                0))])])) ∧
                                                                                          is_abs_v =
                                                                                              Closure
                                                                                                (merge_env
                                                                                                  ml_hol_kernel_funsProg_env_31
                                                                                                  (merge_env
                                                                                                    ml_hol_kernel_funsProg_env_29
                                                                                                    (merge_env
                                                                                                      ml_hol_kernel_funsProg_env_26
                                                                                                      (merge_env
                                                                                                        ml_hol_kernel_funsProg_env_25
                                                                                                        (merge_env
                                                                                                          ml_hol_kernel_funsProg_env_23
                                                                                                          (merge_env
                                                                                                            ml_hol_kernel_funsProg_env_20
                                                                                                            (merge_env
                                                                                                              empty_env
                                                                                                              (merge_env
                                                                                                                ml_hol_kernel_funsProg_env_4
                                                                                                                init_env))))))))
                                                                                                (implode (lit "v13"))
                                                                                                (Let none
                                                                                                  (Assert
                                                                                                    (Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v13"))))
                                                                                                    (ConsA
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Const")))))
                                                                                                  (Mat
                                                                                                    (Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v13"))))
                                                                                                    [(Pcon
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Abs"))))
                                                                                                          [Pvar
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v8")),
                                                                                                            Pvar
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v7"))],
                                                                                                        App
                                                                                                          (Test
                                                                                                            (Compare Leq)
                                                                                                            IntT)
                                                                                                          [Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  0)),
                                                                                                            Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  0))]),
                                                                                                      (Pvar
                                                                                                          (implode
                                                                                                            (lit "v12")),
                                                                                                        App
                                                                                                          (Test
                                                                                                            (Compare Lt)
                                                                                                            IntT)
                                                                                                          [Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  0)),
                                                                                                            Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  0))])])) ∧
                                                                                            is_const_v =
                                                                                                Closure
                                                                                                  (merge_env
                                                                                                    ml_hol_kernel_funsProg_env_30
                                                                                                    (merge_env
                                                                                                      ml_hol_kernel_funsProg_env_29
                                                                                                      (merge_env
                                                                                                        ml_hol_kernel_funsProg_env_26
                                                                                                        (merge_env
                                                                                                          ml_hol_kernel_funsProg_env_25
                                                                                                          (merge_env
                                                                                                            ml_hol_kernel_funsProg_env_23
                                                                                                            (merge_env
                                                                                                              ml_hol_kernel_funsProg_env_20
                                                                                                              (merge_env
                                                                                                                empty_env
                                                                                                                (merge_env
                                                                                                                  ml_hol_kernel_funsProg_env_4
                                                                                                                  init_env))))))))
                                                                                                  (implode (lit "v13"))
                                                                                                  (Let none
                                                                                                    (Assert
                                                                                                      (Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit "v13"))))
                                                                                                      (ConsA
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Const")))))
                                                                                                    (Mat
                                                                                                      (Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit "v13"))))
                                                                                                      [(Pcon
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Const"))))
                                                                                                            [Pvar
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v8")),
                                                                                                              Pvar
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v7"))],
                                                                                                          App
                                                                                                            (Test
                                                                                                              (Compare
                                                                                                                Leq)
                                                                                                              IntT)
                                                                                                            [Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    0)),
                                                                                                              Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    0))]),
                                                                                                        (Pvar
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v12")),
                                                                                                          App
                                                                                                            (Test
                                                                                                              (Compare Lt)
                                                                                                              IntT)
                                                                                                            [Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    0)),
                                                                                                              Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    0))])])) ∧
                                                                                              is_var_v =
                                                                                                  Closure
                                                                                                    (merge_env empty_env
                                                                                                      (merge_env
                                                                                                        ml_hol_kernel_funsProg_env_29
                                                                                                        (merge_env
                                                                                                          ml_hol_kernel_funsProg_env_26
                                                                                                          (merge_env
                                                                                                            ml_hol_kernel_funsProg_env_25
                                                                                                            (merge_env
                                                                                                              ml_hol_kernel_funsProg_env_23
                                                                                                              (merge_env
                                                                                                                ml_hol_kernel_funsProg_env_20
                                                                                                                (merge_env
                                                                                                                  empty_env
                                                                                                                  (merge_env
                                                                                                                    ml_hol_kernel_funsProg_env_4
                                                                                                                    init_env))))))))
                                                                                                    (implode (lit "v13"))
                                                                                                    (Let none
                                                                                                      (Assert
                                                                                                        (Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v13"))))
                                                                                                        (ConsA
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Const")))))
                                                                                                      (Mat
                                                                                                        (Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v13"))))
                                                                                                        [(Pcon
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Var"))))
                                                                                                              [Pvar
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v8")),
                                                                                                                Pvar
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v7"))],
                                                                                                            App
                                                                                                              (Test
                                                                                                                (Compare
                                                                                                                  Leq)
                                                                                                                IntT)
                                                                                                              [Lit
                                                                                                                  (IntLit
                                                                                                                    (int_of_num
                                                                                                                      0)),
                                                                                                                Lit
                                                                                                                  (IntLit
                                                                                                                    (int_of_num
                                                                                                                      0))]),
                                                                                                          (Pvar
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v12")),
                                                                                                            App
                                                                                                              (Test
                                                                                                                (Compare
                                                                                                                  Lt)
                                                                                                                IntT)
                                                                                                              [Lit
                                                                                                                  (IntLit
                                                                                                                    (int_of_num
                                                                                                                      0)),
                                                                                                                Lit
                                                                                                                  (IntLit
                                                                                                                    (int_of_num
                                                                                                                      0))])])) ∧
                                                                                                call_type_of_v =
                                                                                                    Closure
                                                                                                      (merge_env empty_env
                                                                                                        (merge_env
                                                                                                          ml_hol_kernel_funsProg_env_83
                                                                                                          (merge_env
                                                                                                            ml_hol_kernel_funsProg_env_76
                                                                                                            (merge_env
                                                                                                              ml_hol_kernel_funsProg_env_64
                                                                                                              (merge_env
                                                                                                                ml_hol_kernel_funsProg_env_52
                                                                                                                (merge_env
                                                                                                                  ml_hol_kernel_funsProg_env_49
                                                                                                                  (merge_env
                                                                                                                    ml_hol_kernel_funsProg_env_48
                                                                                                                    (merge_env
                                                                                                                      ml_hol_kernel_funsProg_env_41
                                                                                                                      (merge_env
                                                                                                                        ml_hol_kernel_funsProg_env_34
                                                                                                                        (merge_env
                                                                                                                          ml_hol_kernel_funsProg_env_29
                                                                                                                          (merge_env
                                                                                                                            ml_hol_kernel_funsProg_env_26
                                                                                                                            (merge_env
                                                                                                                              ml_hol_kernel_funsProg_env_25
                                                                                                                              (merge_env
                                                                                                                                ml_hol_kernel_funsProg_env_23
                                                                                                                                (merge_env
                                                                                                                                  ml_hol_kernel_funsProg_env_20
                                                                                                                                  (merge_env
                                                                                                                                    empty_env
                                                                                                                                    (merge_env
                                                                                                                                      ml_hol_kernel_funsProg_env_4
                                                                                                                                      init_env))))))))))))))))
                                                                                                      (implode (lit "v1"))
                                                                                                      (Let none
                                                                                                        (Assert
                                                                                                          (Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v1"))))
                                                                                                          (ConsA
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Const")))))
                                                                                                        (App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "type_of_aux"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v1")))])) ∧
                                                                                                  new_constant_v =
                                                                                                      Closure
                                                                                                        (merge_env
                                                                                                          empty_env
                                                                                                          (merge_env
                                                                                                            ml_hol_kernel_funsProg_env_90
                                                                                                            (merge_env
                                                                                                              ml_hol_kernel_funsProg_env_87
                                                                                                              (merge_env
                                                                                                                ml_hol_kernel_funsProg_env_83
                                                                                                                (merge_env
                                                                                                                  ml_hol_kernel_funsProg_env_76
                                                                                                                  (merge_env
                                                                                                                    ml_hol_kernel_funsProg_env_64
                                                                                                                    (merge_env
                                                                                                                      ml_hol_kernel_funsProg_env_52
                                                                                                                      (merge_env
                                                                                                                        ml_hol_kernel_funsProg_env_49
                                                                                                                        (merge_env
                                                                                                                          ml_hol_kernel_funsProg_env_48
                                                                                                                          (merge_env
                                                                                                                            ml_hol_kernel_funsProg_env_41
                                                                                                                            (merge_env
                                                                                                                              ml_hol_kernel_funsProg_env_34
                                                                                                                              (merge_env
                                                                                                                                ml_hol_kernel_funsProg_env_29
                                                                                                                                (merge_env
                                                                                                                                  ml_hol_kernel_funsProg_env_26
                                                                                                                                  (merge_env
                                                                                                                                    ml_hol_kernel_funsProg_env_25
                                                                                                                                    (merge_env
                                                                                                                                      ml_hol_kernel_funsProg_env_23
                                                                                                                                      (merge_env
                                                                                                                                        ml_hol_kernel_funsProg_env_20
                                                                                                                                        (merge_env
                                                                                                                                          empty_env
                                                                                                                                          (merge_env
                                                                                                                                            ml_hol_kernel_funsProg_env_4
                                                                                                                                            init_env))))))))))))))))))
                                                                                                        (implode
                                                                                                          (lit "v4"))
                                                                                                        (Mat
                                                                                                          (Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v4"))))
                                                                                                          [(Pcon none
                                                                                                                [Pvar
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v3")),
                                                                                                                  Pvar
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v2"))],
                                                                                                              Let none
                                                                                                                (Assert
                                                                                                                  (Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v3"))))
                                                                                                                  (PrimA
                                                                                                                    StrT))
                                                                                                                (Let none
                                                                                                                  (Assert
                                                                                                                    (Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v2"))))
                                                                                                                    (ConsA
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Tyvar")))))
                                                                                                                  (Let
                                                                                                                    (some
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v1")))
                                                                                                                    (App
                                                                                                                      Opapp
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "add_constants"))),
                                                                                                                        Con
                                                                                                                          (some
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "::"))))
                                                                                                                          [Con
                                                                                                                              none
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v3"))),
                                                                                                                                Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v2")))],
                                                                                                                            Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "[]"))))
                                                                                                                              []]])
                                                                                                                    (App
                                                                                                                      Opapp
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "add_def"))),
                                                                                                                        Con
                                                                                                                          (some
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Newconst"))))
                                                                                                                          [Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v3"))),
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v2")))]]))))]) ∧
                                                                                                    get_const_type_v =
                                                                                                        Closure
                                                                                                          (merge_env
                                                                                                            ml_hol_kernel_funsProg_env_84
                                                                                                            (merge_env
                                                                                                              ml_hol_kernel_funsProg_env_83
                                                                                                              (merge_env
                                                                                                                ml_hol_kernel_funsProg_env_76
                                                                                                                (merge_env
                                                                                                                  ml_hol_kernel_funsProg_env_64
                                                                                                                  (merge_env
                                                                                                                    ml_hol_kernel_funsProg_env_52
                                                                                                                    (merge_env
                                                                                                                      ml_hol_kernel_funsProg_env_49
                                                                                                                      (merge_env
                                                                                                                        ml_hol_kernel_funsProg_env_48
                                                                                                                        (merge_env
                                                                                                                          ml_hol_kernel_funsProg_env_41
                                                                                                                          (merge_env
                                                                                                                            ml_hol_kernel_funsProg_env_34
                                                                                                                            (merge_env
                                                                                                                              ml_hol_kernel_funsProg_env_29
                                                                                                                              (merge_env
                                                                                                                                ml_hol_kernel_funsProg_env_26
                                                                                                                                (merge_env
                                                                                                                                  ml_hol_kernel_funsProg_env_25
                                                                                                                                  (merge_env
                                                                                                                                    ml_hol_kernel_funsProg_env_23
                                                                                                                                    (merge_env
                                                                                                                                      ml_hol_kernel_funsProg_env_20
                                                                                                                                      (merge_env
                                                                                                                                        empty_env
                                                                                                                                        (merge_env
                                                                                                                                          ml_hol_kernel_funsProg_env_4
                                                                                                                                          init_env))))))))))))))))
                                                                                                          (implode
                                                                                                            (lit "v2"))
                                                                                                          (Let none
                                                                                                            (Assert
                                                                                                              (Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v2"))))
                                                                                                              (PrimA
                                                                                                                StrT))
                                                                                                            (Let
                                                                                                              (some
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v1")))
                                                                                                              (App Opderef
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "the_term_constants")))])
                                                                                                              (App Opapp
                                                                                                                [App Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "assoc"))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v2")))],
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v1")))]))) ∧
                                                                                                      constants_v =
                                                                                                          Closure
                                                                                                            (merge_env
                                                                                                              ml_hol_kernel_funsProg_env_117
                                                                                                              (merge_env
                                                                                                                ml_hol_kernel_funsProg_env_115
                                                                                                                (merge_env
                                                                                                                  ml_hol_kernel_funsProg_env_114
                                                                                                                  (merge_env
                                                                                                                    ml_hol_kernel_funsProg_env_103
                                                                                                                    (merge_env
                                                                                                                      ml_hol_kernel_funsProg_env_100
                                                                                                                      (merge_env
                                                                                                                        ml_hol_kernel_funsProg_env_99
                                                                                                                        (merge_env
                                                                                                                          ml_hol_kernel_funsProg_env_98
                                                                                                                          (merge_env
                                                                                                                            ml_hol_kernel_funsProg_env_93
                                                                                                                            (merge_env
                                                                                                                              ml_hol_kernel_funsProg_env_91
                                                                                                                              (merge_env
                                                                                                                                ml_hol_kernel_funsProg_env_90
                                                                                                                                (merge_env
                                                                                                                                  ml_hol_kernel_funsProg_env_87
                                                                                                                                  (merge_env
                                                                                                                                    ml_hol_kernel_funsProg_env_83
                                                                                                                                    (merge_env
                                                                                                                                      ml_hol_kernel_funsProg_env_76
                                                                                                                                      (merge_env
                                                                                                                                        ml_hol_kernel_funsProg_env_64
                                                                                                                                        (merge_env
                                                                                                                                          ml_hol_kernel_funsProg_env_52
                                                                                                                                          (merge_env
                                                                                                                                            ml_hol_kernel_funsProg_env_49
                                                                                                                                            (merge_env
                                                                                                                                              ml_hol_kernel_funsProg_env_48
                                                                                                                                              (merge_env
                                                                                                                                                ml_hol_kernel_funsProg_env_41
                                                                                                                                                (merge_env
                                                                                                                                                  ml_hol_kernel_funsProg_env_34
                                                                                                                                                  (merge_env
                                                                                                                                                    ml_hol_kernel_funsProg_env_29
                                                                                                                                                    (merge_env
                                                                                                                                                      ml_hol_kernel_funsProg_env_26
                                                                                                                                                      (merge_env
                                                                                                                                                        ml_hol_kernel_funsProg_env_25
                                                                                                                                                        (merge_env
                                                                                                                                                          ml_hol_kernel_funsProg_env_23
                                                                                                                                                          (merge_env
                                                                                                                                                            ml_hol_kernel_funsProg_env_20
                                                                                                                                                            (merge_env
                                                                                                                                                              empty_env
                                                                                                                                                              (merge_env
                                                                                                                                                                ml_hol_kernel_funsProg_env_4
                                                                                                                                                                init_env))))))))))))))))))))))))))
                                                                                                            (implode
                                                                                                              (lit "v1"))
                                                                                                            (Mat
                                                                                                              (Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v1"))))
                                                                                                              [(Pcon none
                                                                                                                    [],
                                                                                                                  App
                                                                                                                    Opderef
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "the_term_constants")))])]) ∧
                                                                                                        call_type_subst_v =
                                                                                                            Closure
                                                                                                              (merge_env
                                                                                                                empty_env
                                                                                                                (merge_env
                                                                                                                  ml_hol_kernel_funsProg_env_25
                                                                                                                  (merge_env
                                                                                                                    ml_hol_kernel_funsProg_env_23
                                                                                                                    (merge_env
                                                                                                                      ml_hol_kernel_funsProg_env_20
                                                                                                                      (merge_env
                                                                                                                        empty_env
                                                                                                                        (merge_env
                                                                                                                          ml_hol_kernel_funsProg_env_4
                                                                                                                          init_env))))))
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v1"))
                                                                                                              (Fun
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v2"))
                                                                                                                (Let none
                                                                                                                  (Assert
                                                                                                                    (Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v1"))))
                                                                                                                    (ListA
                                                                                                                      (TupleA
                                                                                                                        [ConsA
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Tyvar"))),
                                                                                                                          ConsA
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Tyvar")))])))
                                                                                                                  (Let
                                                                                                                    none
                                                                                                                    (Assert
                                                                                                                      (Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v2"))))
                                                                                                                      (ConsA
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Tyvar")))))
                                                                                                                    (App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "type_subst_aux"))),
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v1")))],
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v2")))])))) ∧
                                                                                                          call_tyvars_v =
                                                                                                              Closure
                                                                                                                (merge_env
                                                                                                                  ml_hol_kernel_funsProg_env_45
                                                                                                                  (merge_env
                                                                                                                    ml_hol_kernel_funsProg_env_41
                                                                                                                    (merge_env
                                                                                                                      ml_hol_kernel_funsProg_env_34
                                                                                                                      (merge_env
                                                                                                                        ml_hol_kernel_funsProg_env_29
                                                                                                                        (merge_env
                                                                                                                          ml_hol_kernel_funsProg_env_26
                                                                                                                          (merge_env
                                                                                                                            ml_hol_kernel_funsProg_env_25
                                                                                                                            (merge_env
                                                                                                                              ml_hol_kernel_funsProg_env_23
                                                                                                                              (merge_env
                                                                                                                                ml_hol_kernel_funsProg_env_20
                                                                                                                                (merge_env
                                                                                                                                  empty_env
                                                                                                                                  (merge_env
                                                                                                                                    ml_hol_kernel_funsProg_env_4
                                                                                                                                    init_env))))))))))
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v1"))
                                                                                                                (Let none
                                                                                                                  (Assert
                                                                                                                    (Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v1"))))
                                                                                                                    (ConsA
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Tyvar")))))
                                                                                                                  (App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "tyvars_aux"))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v1")))])) ∧
                                                                                                            is_vartype_v =
                                                                                                                Closure
                                                                                                                  (merge_env
                                                                                                                    ml_hol_kernel_funsProg_env_22
                                                                                                                    (merge_env
                                                                                                                      ml_hol_kernel_funsProg_env_20
                                                                                                                      (merge_env
                                                                                                                        empty_env
                                                                                                                        (merge_env
                                                                                                                          ml_hol_kernel_funsProg_env_4
                                                                                                                          init_env))))
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v4"))
                                                                                                                  (Let
                                                                                                                    none
                                                                                                                    (Assert
                                                                                                                      (Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v4"))))
                                                                                                                      (ConsA
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Tyvar")))))
                                                                                                                    (Mat
                                                                                                                      (Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v4"))))
                                                                                                                      [(Pcon
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Tyvar"))))
                                                                                                                            [Pvar
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v1"))],
                                                                                                                          App
                                                                                                                            (Test
                                                                                                                              (Compare
                                                                                                                                Leq)
                                                                                                                              IntT)
                                                                                                                            [Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    0)),
                                                                                                                              Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    0))]),
                                                                                                                        (Pcon
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Tyapp"))))
                                                                                                                            [Pvar
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v3")),
                                                                                                                              Pvar
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v2"))],
                                                                                                                          App
                                                                                                                            (Test
                                                                                                                              (Compare
                                                                                                                                Lt)
                                                                                                                              IntT)
                                                                                                                            [Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    0)),
                                                                                                                              Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    0))])])) ∧
                                                                                                              is_type_v =
                                                                                                                  Closure
                                                                                                                    (merge_env
                                                                                                                      ml_hol_kernel_funsProg_env_21
                                                                                                                      (merge_env
                                                                                                                        ml_hol_kernel_funsProg_env_20
                                                                                                                        (merge_env
                                                                                                                          empty_env
                                                                                                                          (merge_env
                                                                                                                            ml_hol_kernel_funsProg_env_4
                                                                                                                            init_env))))
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v4"))
                                                                                                                    (Let
                                                                                                                      none
                                                                                                                      (Assert
                                                                                                                        (Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v4"))))
                                                                                                                        (ConsA
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Tyvar")))))
                                                                                                                      (Mat
                                                                                                                        (Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v4"))))
                                                                                                                        [(Pcon
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "Tyvar"))))
                                                                                                                              [Pvar
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v1"))],
                                                                                                                            App
                                                                                                                              (Test
                                                                                                                                (Compare
                                                                                                                                  Lt)
                                                                                                                                IntT)
                                                                                                                              [Lit
                                                                                                                                  (IntLit
                                                                                                                                    (int_of_num
                                                                                                                                      0)),
                                                                                                                                Lit
                                                                                                                                  (IntLit
                                                                                                                                    (int_of_num
                                                                                                                                      0))]),
                                                                                                                          (Pcon
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "Tyapp"))))
                                                                                                                              [Pvar
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v3")),
                                                                                                                                Pvar
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v2"))],
                                                                                                                            App
                                                                                                                              (Test
                                                                                                                                (Compare
                                                                                                                                  Leq)
                                                                                                                                IntT)
                                                                                                                              [Lit
                                                                                                                                  (IntLit
                                                                                                                                    (int_of_num
                                                                                                                                      0)),
                                                                                                                                Lit
                                                                                                                                  (IntLit
                                                                                                                                    (int_of_num
                                                                                                                                      0))])])) ∧
                                                                                                                dest_vartype_v =
                                                                                                                    Closure
                                                                                                                      (merge_env
                                                                                                                        ml_hol_kernel_funsProg_env_65
                                                                                                                        (merge_env
                                                                                                                          ml_hol_kernel_funsProg_env_64
                                                                                                                          (merge_env
                                                                                                                            ml_hol_kernel_funsProg_env_52
                                                                                                                            (merge_env
                                                                                                                              ml_hol_kernel_funsProg_env_49
                                                                                                                              (merge_env
                                                                                                                                ml_hol_kernel_funsProg_env_48
                                                                                                                                (merge_env
                                                                                                                                  ml_hol_kernel_funsProg_env_41
                                                                                                                                  (merge_env
                                                                                                                                    ml_hol_kernel_funsProg_env_34
                                                                                                                                    (merge_env
                                                                                                                                      ml_hol_kernel_funsProg_env_29
                                                                                                                                      (merge_env
                                                                                                                                        ml_hol_kernel_funsProg_env_26
                                                                                                                                        (merge_env
                                                                                                                                          ml_hol_kernel_funsProg_env_25
                                                                                                                                          (merge_env
                                                                                                                                            ml_hol_kernel_funsProg_env_23
                                                                                                                                            (merge_env
                                                                                                                                              ml_hol_kernel_funsProg_env_20
                                                                                                                                              (merge_env
                                                                                                                                                empty_env
                                                                                                                                                (merge_env
                                                                                                                                                  ml_hol_kernel_funsProg_env_4
                                                                                                                                                  init_env))))))))))))))
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v4"))
                                                                                                                      (Let
                                                                                                                        none
                                                                                                                        (Assert
                                                                                                                          (Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v4"))))
                                                                                                                          (ConsA
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Tyvar")))))
                                                                                                                        (Mat
                                                                                                                          (Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v4"))))
                                                                                                                          [(Pcon
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Tyvar"))))
                                                                                                                                (MAP
                                                                                                                                  Pvar
                                                                                                                                  [implode
                                                                                                                                      (lit
                                                                                                                                        "v1")]),
                                                                                                                              Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v1")))),
                                                                                                                            (Pcon
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Tyapp"))))
                                                                                                                                (MAP
                                                                                                                                  Pvar
                                                                                                                                  [implode
                                                                                                                                      (lit
                                                                                                                                        "v3"),
                                                                                                                                    implode
                                                                                                                                      (lit
                                                                                                                                        "v2")]),
                                                                                                                              Raise
                                                                                                                                (Con
                                                                                                                                  (some
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "Failure"))))
                                                                                                                                  [Lit
                                                                                                                                      (StrLit
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "dest_vartype: type constructor not a variable")))]))])) ∧
                                                                                                                  dest_type_v =
                                                                                                                      Closure
                                                                                                                        (merge_env
                                                                                                                          empty_env
                                                                                                                          (merge_env
                                                                                                                            ml_hol_kernel_funsProg_env_64
                                                                                                                            (merge_env
                                                                                                                              ml_hol_kernel_funsProg_env_52
                                                                                                                              (merge_env
                                                                                                                                ml_hol_kernel_funsProg_env_49
                                                                                                                                (merge_env
                                                                                                                                  ml_hol_kernel_funsProg_env_48
                                                                                                                                  (merge_env
                                                                                                                                    ml_hol_kernel_funsProg_env_41
                                                                                                                                    (merge_env
                                                                                                                                      ml_hol_kernel_funsProg_env_34
                                                                                                                                      (merge_env
                                                                                                                                        ml_hol_kernel_funsProg_env_29
                                                                                                                                        (merge_env
                                                                                                                                          ml_hol_kernel_funsProg_env_26
                                                                                                                                          (merge_env
                                                                                                                                            ml_hol_kernel_funsProg_env_25
                                                                                                                                            (merge_env
                                                                                                                                              ml_hol_kernel_funsProg_env_23
                                                                                                                                              (merge_env
                                                                                                                                                ml_hol_kernel_funsProg_env_20
                                                                                                                                                (merge_env
                                                                                                                                                  empty_env
                                                                                                                                                  (merge_env
                                                                                                                                                    ml_hol_kernel_funsProg_env_4
                                                                                                                                                    init_env))))))))))))))
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v4"))
                                                                                                                        (Let
                                                                                                                          none
                                                                                                                          (Assert
                                                                                                                            (Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v4"))))
                                                                                                                            (ConsA
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Tyvar")))))
                                                                                                                          (Mat
                                                                                                                            (Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v4"))))
                                                                                                                            [(Pcon
                                                                                                                                  (some
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "Tyvar"))))
                                                                                                                                  (MAP
                                                                                                                                    Pvar
                                                                                                                                    [implode
                                                                                                                                        (lit
                                                                                                                                          "v1")]),
                                                                                                                                Raise
                                                                                                                                  (Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Failure"))))
                                                                                                                                    [Lit
                                                                                                                                        (StrLit
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "dest_type: type variable not a constructor")))])),
                                                                                                                              (Pcon
                                                                                                                                  (some
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "Tyapp"))))
                                                                                                                                  (MAP
                                                                                                                                    Pvar
                                                                                                                                    [implode
                                                                                                                                        (lit
                                                                                                                                          "v3"),
                                                                                                                                      implode
                                                                                                                                        (lit
                                                                                                                                          "v2")]),
                                                                                                                                Con
                                                                                                                                  none
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v3"))),
                                                                                                                                    Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v2")))])])) ∧
                                                                                                                    mk_vartype_v =
                                                                                                                        Closure
                                                                                                                          (merge_env
                                                                                                                            empty_env
                                                                                                                            (merge_env
                                                                                                                              ml_hol_kernel_funsProg_env_20
                                                                                                                              (merge_env
                                                                                                                                empty_env
                                                                                                                                (merge_env
                                                                                                                                  ml_hol_kernel_funsProg_env_4
                                                                                                                                  init_env))))
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v1"))
                                                                                                                          (Let
                                                                                                                            none
                                                                                                                            (Assert
                                                                                                                              (Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v1"))))
                                                                                                                              (PrimA
                                                                                                                                StrT))
                                                                                                                            (Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "Tyvar"))))
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v1")))])) ∧
                                                                                                                      mk_type_v =
                                                                                                                          Closure
                                                                                                                            (merge_env
                                                                                                                              ml_hol_kernel_funsProg_env_75
                                                                                                                              (merge_env
                                                                                                                                ml_hol_kernel_funsProg_env_64
                                                                                                                                (merge_env
                                                                                                                                  ml_hol_kernel_funsProg_env_52
                                                                                                                                  (merge_env
                                                                                                                                    ml_hol_kernel_funsProg_env_49
                                                                                                                                    (merge_env
                                                                                                                                      ml_hol_kernel_funsProg_env_48
                                                                                                                                      (merge_env
                                                                                                                                        ml_hol_kernel_funsProg_env_41
                                                                                                                                        (merge_env
                                                                                                                                          ml_hol_kernel_funsProg_env_34
                                                                                                                                          (merge_env
                                                                                                                                            ml_hol_kernel_funsProg_env_29
                                                                                                                                            (merge_env
                                                                                                                                              ml_hol_kernel_funsProg_env_26
                                                                                                                                              (merge_env
                                                                                                                                                ml_hol_kernel_funsProg_env_25
                                                                                                                                                (merge_env
                                                                                                                                                  ml_hol_kernel_funsProg_env_23
                                                                                                                                                  (merge_env
                                                                                                                                                    ml_hol_kernel_funsProg_env_20
                                                                                                                                                    (merge_env
                                                                                                                                                      empty_env
                                                                                                                                                      (merge_env
                                                                                                                                                        ml_hol_kernel_funsProg_env_4
                                                                                                                                                        init_env))))))))))))))
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v4"))
                                                                                                                            (Mat
                                                                                                                              (Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v4"))))
                                                                                                                              [(Pcon
                                                                                                                                    none
                                                                                                                                    [Pvar
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v3")),
                                                                                                                                      Pvar
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v2"))],
                                                                                                                                  Let
                                                                                                                                    none
                                                                                                                                    (Assert
                                                                                                                                      (Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v3"))))
                                                                                                                                      (PrimA
                                                                                                                                        StrT))
                                                                                                                                    (Let
                                                                                                                                      none
                                                                                                                                      (Assert
                                                                                                                                        (Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "v2"))))
                                                                                                                                        (ListA
                                                                                                                                          (ConsA
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "Tyvar"))))))
                                                                                                                                      (Let
                                                                                                                                        (some
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v1")))
                                                                                                                                        (App
                                                                                                                                          Opapp
                                                                                                                                          [App
                                                                                                                                              Opapp
                                                                                                                                              [App
                                                                                                                                                  Opapp
                                                                                                                                                  [Ident
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "try"))),
                                                                                                                                                    Ident
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "get_type_arity")))],
                                                                                                                                                Ident
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "v3")))],
                                                                                                                                            App
                                                                                                                                              Opapp
                                                                                                                                              [App
                                                                                                                                                  Opapp
                                                                                                                                                  [Ident
                                                                                                                                                      («namespace».Long
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "String"))
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "strcat")))),
                                                                                                                                                    App
                                                                                                                                                      Opapp
                                                                                                                                                      [App
                                                                                                                                                          Opapp
                                                                                                                                                          [Ident
                                                                                                                                                              («namespace».Long
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "String"))
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "strcat")))),
                                                                                                                                                            Lit
                                                                                                                                                              (StrLit
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "mk_type: type ")))],
                                                                                                                                                        Ident
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "v3")))]],
                                                                                                                                                Lit
                                                                                                                                                  (StrLit
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        " has not been defined")))]])
                                                                                                                                        (If
                                                                                                                                          (App
                                                                                                                                            (Test
                                                                                                                                              ast.Equal
                                                                                                                                              IntT)
                                                                                                                                            [Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "v1"))),
                                                                                                                                              App
                                                                                                                                                Opapp
                                                                                                                                                [Ident
                                                                                                                                                    («namespace».Long
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "List"))
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "length")))),
                                                                                                                                                  Ident
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "v2")))]])
                                                                                                                                          (Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "Tyapp"))))
                                                                                                                                            [Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "v3"))),
                                                                                                                                              Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "v2")))])
                                                                                                                                          (Raise
                                                                                                                                            (Con
                                                                                                                                              (some
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "Failure"))))
                                                                                                                                              [App
                                                                                                                                                  Opapp
                                                                                                                                                  [App
                                                                                                                                                      Opapp
                                                                                                                                                      [Ident
                                                                                                                                                          («namespace».Long
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "String"))
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "strcat")))),
                                                                                                                                                        Lit
                                                                                                                                                          (StrLit
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "mk_type: wrong number of arguments to ")))],
                                                                                                                                                    Ident
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "v3")))]]))))))]) ∧
                                                                                                                        call_new_type_v =
                                                                                                                            Closure
                                                                                                                              (merge_env
                                                                                                                                empty_env
                                                                                                                                (merge_env
                                                                                                                                  ml_hol_kernel_funsProg_env_93
                                                                                                                                  (merge_env
                                                                                                                                    ml_hol_kernel_funsProg_env_91
                                                                                                                                    (merge_env
                                                                                                                                      ml_hol_kernel_funsProg_env_90
                                                                                                                                      (merge_env
                                                                                                                                        ml_hol_kernel_funsProg_env_87
                                                                                                                                        (merge_env
                                                                                                                                          ml_hol_kernel_funsProg_env_83
                                                                                                                                          (merge_env
                                                                                                                                            ml_hol_kernel_funsProg_env_76
                                                                                                                                            (merge_env
                                                                                                                                              ml_hol_kernel_funsProg_env_64
                                                                                                                                              (merge_env
                                                                                                                                                ml_hol_kernel_funsProg_env_52
                                                                                                                                                (merge_env
                                                                                                                                                  ml_hol_kernel_funsProg_env_49
                                                                                                                                                  (merge_env
                                                                                                                                                    ml_hol_kernel_funsProg_env_48
                                                                                                                                                    (merge_env
                                                                                                                                                      ml_hol_kernel_funsProg_env_41
                                                                                                                                                      (merge_env
                                                                                                                                                        ml_hol_kernel_funsProg_env_34
                                                                                                                                                        (merge_env
                                                                                                                                                          ml_hol_kernel_funsProg_env_29
                                                                                                                                                          (merge_env
                                                                                                                                                            ml_hol_kernel_funsProg_env_26
                                                                                                                                                            (merge_env
                                                                                                                                                              ml_hol_kernel_funsProg_env_25
                                                                                                                                                              (merge_env
                                                                                                                                                                ml_hol_kernel_funsProg_env_23
                                                                                                                                                                (merge_env
                                                                                                                                                                  ml_hol_kernel_funsProg_env_20
                                                                                                                                                                  (merge_env
                                                                                                                                                                    empty_env
                                                                                                                                                                    (merge_env
                                                                                                                                                                      ml_hol_kernel_funsProg_env_4
                                                                                                                                                                      init_env))))))))))))))))))))
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v3"))
                                                                                                                              (Mat
                                                                                                                                (Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v3"))))
                                                                                                                                [(Pcon
                                                                                                                                      none
                                                                                                                                      [Pvar
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v2")),
                                                                                                                                        Pvar
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v1"))],
                                                                                                                                    Let
                                                                                                                                      none
                                                                                                                                      (Assert
                                                                                                                                        (Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "v2"))))
                                                                                                                                        (PrimA
                                                                                                                                          StrT))
                                                                                                                                      (If
                                                                                                                                        (App
                                                                                                                                          (Test
                                                                                                                                            (Compare
                                                                                                                                              Leq)
                                                                                                                                            IntT)
                                                                                                                                          [Lit
                                                                                                                                              (IntLit
                                                                                                                                                (int_of_num
                                                                                                                                                  0)),
                                                                                                                                            Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "v1")))])
                                                                                                                                        (App
                                                                                                                                          Opapp
                                                                                                                                          [Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "new_type_num"))),
                                                                                                                                            Con
                                                                                                                                              none
                                                                                                                                              [Ident
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "v2"))),
                                                                                                                                                Let
                                                                                                                                                  (some
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "k")))
                                                                                                                                                  (Ident
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "v1"))))
                                                                                                                                                  (If
                                                                                                                                                    (App
                                                                                                                                                      (Test
                                                                                                                                                        (Compare
                                                                                                                                                          Lt)
                                                                                                                                                        IntT)
                                                                                                                                                      [Ident
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "k"))),
                                                                                                                                                        Lit
                                                                                                                                                          (IntLit
                                                                                                                                                            (int_of_num
                                                                                                                                                              0))])
                                                                                                                                                    (App
                                                                                                                                                      (Arith
                                                                                                                                                        ast.Sub
                                                                                                                                                        IntT)
                                                                                                                                                      [Lit
                                                                                                                                                          (IntLit
                                                                                                                                                            (int_of_num
                                                                                                                                                              0)),
                                                                                                                                                        Ident
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "k")))])
                                                                                                                                                    (Ident
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "k")))))]])
                                                                                                                                        (Raise
                                                                                                                                          (Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "Failure"))))
                                                                                                                                            [Lit
                                                                                                                                                (StrLit
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "negative arity")))]))))]) ∧
                                                                                                                          get_type_arity_v =
                                                                                                                              Closure
                                                                                                                                (merge_env
                                                                                                                                  ml_hol_kernel_funsProg_env_74
                                                                                                                                  (merge_env
                                                                                                                                    ml_hol_kernel_funsProg_env_64
                                                                                                                                    (merge_env
                                                                                                                                      ml_hol_kernel_funsProg_env_52
                                                                                                                                      (merge_env
                                                                                                                                        ml_hol_kernel_funsProg_env_49
                                                                                                                                        (merge_env
                                                                                                                                          ml_hol_kernel_funsProg_env_48
                                                                                                                                          (merge_env
                                                                                                                                            ml_hol_kernel_funsProg_env_41
                                                                                                                                            (merge_env
                                                                                                                                              ml_hol_kernel_funsProg_env_34
                                                                                                                                              (merge_env
                                                                                                                                                ml_hol_kernel_funsProg_env_29
                                                                                                                                                (merge_env
                                                                                                                                                  ml_hol_kernel_funsProg_env_26
                                                                                                                                                  (merge_env
                                                                                                                                                    ml_hol_kernel_funsProg_env_25
                                                                                                                                                    (merge_env
                                                                                                                                                      ml_hol_kernel_funsProg_env_23
                                                                                                                                                      (merge_env
                                                                                                                                                        ml_hol_kernel_funsProg_env_20
                                                                                                                                                        (merge_env
                                                                                                                                                          empty_env
                                                                                                                                                          (merge_env
                                                                                                                                                            ml_hol_kernel_funsProg_env_4
                                                                                                                                                            init_env))))))))))))))
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v2"))
                                                                                                                                (Let
                                                                                                                                  none
                                                                                                                                  (Assert
                                                                                                                                    (Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v2"))))
                                                                                                                                    (PrimA
                                                                                                                                      StrT))
                                                                                                                                  (Let
                                                                                                                                    (some
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v1")))
                                                                                                                                    (App
                                                                                                                                      Opderef
                                                                                                                                      [Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "the_type_constants")))])
                                                                                                                                    (App
                                                                                                                                      Opapp
                                                                                                                                      [App
                                                                                                                                          Opapp
                                                                                                                                          [Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "assoc"))),
                                                                                                                                            Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "v2")))],
                                                                                                                                        Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "v1")))]))) ∧
                                                                                                                            types_v =
                                                                                                                              Closure
                                                                                                                                (merge_env
                                                                                                                                  ml_hol_kernel_funsProg_env_116
                                                                                                                                  (merge_env
                                                                                                                                    ml_hol_kernel_funsProg_env_115
                                                                                                                                    (merge_env
                                                                                                                                      ml_hol_kernel_funsProg_env_114
                                                                                                                                      (merge_env
                                                                                                                                        ml_hol_kernel_funsProg_env_103
                                                                                                                                        (merge_env
                                                                                                                                          ml_hol_kernel_funsProg_env_100
                                                                                                                                          (merge_env
                                                                                                                                            ml_hol_kernel_funsProg_env_99
                                                                                                                                            (merge_env
                                                                                                                                              ml_hol_kernel_funsProg_env_98
                                                                                                                                              (merge_env
                                                                                                                                                ml_hol_kernel_funsProg_env_93
                                                                                                                                                (merge_env
                                                                                                                                                  ml_hol_kernel_funsProg_env_91
                                                                                                                                                  (merge_env
                                                                                                                                                    ml_hol_kernel_funsProg_env_90
                                                                                                                                                    (merge_env
                                                                                                                                                      ml_hol_kernel_funsProg_env_87
                                                                                                                                                      (merge_env
                                                                                                                                                        ml_hol_kernel_funsProg_env_83
                                                                                                                                                        (merge_env
                                                                                                                                                          ml_hol_kernel_funsProg_env_76
                                                                                                                                                          (merge_env
                                                                                                                                                            ml_hol_kernel_funsProg_env_64
                                                                                                                                                            (merge_env
                                                                                                                                                              ml_hol_kernel_funsProg_env_52
                                                                                                                                                              (merge_env
                                                                                                                                                                ml_hol_kernel_funsProg_env_49
                                                                                                                                                                (merge_env
                                                                                                                                                                  ml_hol_kernel_funsProg_env_48
                                                                                                                                                                  (merge_env
                                                                                                                                                                    ml_hol_kernel_funsProg_env_41
                                                                                                                                                                    (merge_env
                                                                                                                                                                      ml_hol_kernel_funsProg_env_34
                                                                                                                                                                      (merge_env
                                                                                                                                                                        ml_hol_kernel_funsProg_env_29
                                                                                                                                                                        (merge_env
                                                                                                                                                                          ml_hol_kernel_funsProg_env_26
                                                                                                                                                                          (merge_env
                                                                                                                                                                            ml_hol_kernel_funsProg_env_25
                                                                                                                                                                            (merge_env
                                                                                                                                                                              ml_hol_kernel_funsProg_env_23
                                                                                                                                                                              (merge_env
                                                                                                                                                                                ml_hol_kernel_funsProg_env_20
                                                                                                                                                                                (merge_env
                                                                                                                                                                                  empty_env
                                                                                                                                                                                  (merge_env
                                                                                                                                                                                    ml_hol_kernel_funsProg_env_4
                                                                                                                                                                                    init_env))))))))))))))))))))))))))
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v1"))
                                                                                                                                (Mat
                                                                                                                                  (Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v1"))))
                                                                                                                                  [(Pcon
                                                                                                                                        none
                                                                                                                                        [],
                                                                                                                                      App
                                                                                                                                        Opderef
                                                                                                                                        [Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "the_type_constants")))])]) := by
    repeat (apply And.intro; rfl)
    rfl
/- HOL4: abs_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_106
       (merge_env ml_hol_kernel_funsProg_env_103
          (merge_env ml_hol_kernel_funsProg_env_100
             (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                   (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                         (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                               (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                     (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                           (merge_env ml_hol_kernel_funsProg_env_49
                                              (merge_env ml_hol_kernel_funsProg_env_48
                                                 (merge_env ml_hol_kernel_funsProg_env_41
                                                    (merge_env ml_hol_kernel_funsProg_env_34
                                                       (merge_env ml_hol_kernel_funsProg_env_29
                                                          (merge_env ml_hol_kernel_funsProg_env_26
                                                             (merge_env ml_hol_kernel_funsProg_env_25
                                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                                   (merge_env ml_hol_kernel_funsProg_env_20
                                                                      (merge_env empty_env
                                                                         (merge_env ml_hol_kernel_funsProg_env_4
                                                                            init_env)))))))))))))))))))))))) «v40»
    (Fun «v41»
       (Mat (Var (Short «v41»))
          [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v39»; «v38»]),
            Let NONE (Assert (Var (Short «v40»)) (ConsA (Short «Const»)))
              (Mat (Con NONE [Var (Short «v40»); Var (Short «v38»)])
                 [(Pcon NONE
                     [Pcon (SOME (Short «Var»)) [Pvar «v27»; Pvar «v25»];
                      Pcon (SOME (Short «Comb»))
                        [Pcon (SOME (Short «Comb»))
                           [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v23»]; Pvar «v21»]; Pvar «v20»]],
                   If
                     (App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «exists»));
                            App Opapp [Var (Short «vfree_in_aux»); Var (Short «v40»)]]; Var (Short «v39»)])
                     (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «ABS: variable is free in assumptions»)]))
                     (Let (SOME «v19»)
                        (App Opapp
                           [App Opapp
                              [Var (Short «safe_mk_eq»);
                               Con (SOME (Short «Abs»)) [Var (Short «v40»); Var (Short «v21»)]];
                            Con (SOME (Short «Abs»)) [Var (Short «v40»); Var (Short «v20»)]])
                        (Con (SOME (Short «Sequent»)) [Var (Short «v39»); Var (Short «v19»)])));
                  (Pcon NONE [Pvar «v36»; Pvar «v35»],
                   Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «ABS: not an equation»)]))]))])) -/
theorem abs_v_def :
    abs_1_v =
      Closure
        (merge_env ml_hol_kernel_funsProg_env_106
          (merge_env ml_hol_kernel_funsProg_env_103
            (merge_env ml_hol_kernel_funsProg_env_100
              (merge_env ml_hol_kernel_funsProg_env_99
                (merge_env ml_hol_kernel_funsProg_env_98
                  (merge_env ml_hol_kernel_funsProg_env_93
                    (merge_env ml_hol_kernel_funsProg_env_91
                      (merge_env ml_hol_kernel_funsProg_env_90
                        (merge_env ml_hol_kernel_funsProg_env_87
                          (merge_env ml_hol_kernel_funsProg_env_83
                            (merge_env ml_hol_kernel_funsProg_env_76
                              (merge_env ml_hol_kernel_funsProg_env_64
                                (merge_env ml_hol_kernel_funsProg_env_52
                                  (merge_env ml_hol_kernel_funsProg_env_49
                                    (merge_env ml_hol_kernel_funsProg_env_48
                                      (merge_env ml_hol_kernel_funsProg_env_41
                                        (merge_env ml_hol_kernel_funsProg_env_34
                                          (merge_env ml_hol_kernel_funsProg_env_29
                                            (merge_env ml_hol_kernel_funsProg_env_26
                                              (merge_env ml_hol_kernel_funsProg_env_25
                                                (merge_env ml_hol_kernel_funsProg_env_23
                                                  (merge_env ml_hol_kernel_funsProg_env_20
                                                    (merge_env empty_env
                                                      (merge_env ml_hol_kernel_funsProg_env_4
                                                        init_env))))))))))))))))))))))))
        (implode (lit "v40"))
        (Fun (implode (lit "v41"))
          (Mat (Ident («namespace».Short (implode (lit "v41"))))
            [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
                  (MAP Pvar [implode (lit "v39"), implode (lit "v38")]),
                Let none
                  (Assert (Ident («namespace».Short (implode (lit "v40"))))
                    (ConsA («namespace».Short (implode (lit "Const")))))
                  (Mat
                    (Con none
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v38")))])
                    [(Pcon none
                          [Pcon (some («namespace».Short (implode (lit "Var"))))
                              [Pvar (implode (lit "v27")), Pvar (implode (lit "v25"))],
                            Pcon (some («namespace».Short (implode (lit "Comb"))))
                              [Pcon (some («namespace».Short (implode (lit "Comb"))))
                                  [Pcon (some («namespace».Short (implode (lit "Const"))))
                                      [Plit (StrLit (implode (lit "="))), Pvar (implode (lit "v23"))],
                                    Pvar (implode (lit "v21"))],
                                Pvar (implode (lit "v20"))]],
                        If
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "exists")))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "vfree_in_aux"))),
                                      Ident («namespace».Short (implode (lit "v40")))]],
                              Ident («namespace».Short (implode (lit "v39")))])
                          (Raise
                            (Con (some («namespace».Short (implode (lit "Failure"))))
                              [Lit (StrLit (implode (lit "ABS: variable is free in assumptions")))]))
                          (Let (some (implode (lit "v19")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "safe_mk_eq"))),
                                    Con (some («namespace».Short (implode (lit "Abs"))))
                                      [Ident («namespace».Short (implode (lit "v40"))),
                                        Ident («namespace».Short (implode (lit "v21")))]],
                                Con (some («namespace».Short (implode (lit "Abs"))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Ident («namespace».Short (implode (lit "v20")))]])
                            (Con (some («namespace».Short (implode (lit "Sequent"))))
                              [Ident («namespace».Short (implode (lit "v39"))),
                                Ident («namespace».Short (implode (lit "v19")))]))),
                      (Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                        Raise
                          (Con (some («namespace».Short (implode (lit "Failure"))))
                            [Lit (StrLit (implode (lit "ABS: not an equation")))]))]))])) := by
  rfl

/- HOL4: n ∈ kernel_locs ⇔
  Loc T n = the_type_constants ∨ Loc T n = the_term_constants ∨ Loc T n = the_axioms ∨ Loc T n = the_context -/
theorem IN_kernel_locs (n : Nat) :
    IN n kernel_locs =
      (Loc True n = the_type_constants ∨
        Loc True n = the_term_constants ∨ Loc True n = the_axioms ∨ Loc True n = the_context) := by
  simp [kernel_locs, HOL.IN, HOL.GSPEC, HOL.INSERT, HOL.EMPTY]

/- HOL4: (∀po. cv_t_refs po = []) ∧ ∀po. cv_f_refs po = [] -/
theorem refs_defs :
    (∀ (po : Nat → Nat → Prop), cv_t_refs po = []) ∧ ∀ (po : Nat → Nat → Prop), cv_f_refs po = [] := by
  simp [cv_t_refs, cv_f_refs]

/- HOL4: n ∈ kernel_locs ⇔ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 -/
theorem kernel_locs_thm (n : Nat) : IN n kernel_locs = (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) := by
  simp [kernel_locs, HOL.IN, HOL.GSPEC, HOL.INSERT, HOL.EMPTY,
    ml_hol_kernel_funsProg.the_type_constants, ml_hol_kernel_funsProg.the_term_constants,
    ml_hol_kernel_funsProg.the_axioms, ml_hol_kernel_funsProg.the_context]

/- HOL4: bytes2str (thm2bytes ctxt th) = thm_to_string ctxt th -/
theorem bytes2str_thm2bytes (ctxt : List update) (th : thm) :
    bytes2str (thm2bytes ctxt th) = thm_to_string ctxt th := by
  unfold bytes2str thm2bytes
  cases hh : thm_to_string ctxt th with
  | implode xs =>
    rw [mlstring.explode_thm]
    simp only [List.map_map, Function.comp_def]
    rw [show List.map (fun x => CHR (w2n (n2w (ORD x)))) xs = xs by
      simpa only [misc.CHR_w2n_n2w_ORD_simp] using List.map_id' xs]

/- HOL4: (∀ty. v ∈ kernel_funs ⇒ ¬TYPE_TYPE ty v) ∧ (∀tm. v ∈ kernel_funs ⇒ ¬TERM_TYPE tm v) ∧
  ∀th. v ∈ kernel_funs ⇒ ¬THM_TYPE th v -/
theorem kernel_funs_inferred (v : semanticPrimitives.v) :
    (∀ (ty : type), IN v kernel_funs → ¬TYPE_TYPE ty v) ∧
      (∀ (tm : term), IN v kernel_funs → ¬TERM_TYPE tm v) ∧ ∀ (th : thm), IN v kernel_funs → ¬THM_TYPE th v  := by
  have closure : ∀ v, IN v kernel_funs → ∃ env n e, v = Closure env n e := by
    intro v h
    simp only [HOL.IN, kernel_funs, HOL.INSERT, HOL.EMPTY] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals try contradiction
    all_goals subst v <;> exact ⟨_, _, _, rfl⟩
  constructor
  · intro ty hmem ht
    obtain ⟨env,n,e,rfl⟩ := closure v hmem
    change Closure env n e = _ at ht
    rw [ml_hol_kernel_funsProg.TYPE_v.eq_def] at ht
    cases ty <;> cases ht
  · constructor
    · intro tm hmem ht
      obtain ⟨env,n,e,rfl⟩ := closure v hmem
      cases tm <;> simp only [ml_hol_kernel_funsProg.TERM_TYPE] at ht
      all_goals rcases ht with ⟨_, _, heq, _⟩
      all_goals cases heq
    · intro th hmem ht
      obtain ⟨env,n,e,rfl⟩ := closure v hmem
      cases th <;> simp only [ml_hol_kernel_funsProg.THM_TYPE] at ht
      all_goals rcases ht with ⟨_, _, heq, _⟩
      all_goals cases heq

/- HOL4: inferred ctxt v ∧ TYPE_TYPE ty v ⇒ TYPE ctxt ty -/
theorem TYPE_from_TYPE_TYPE (ctxt : List update) (v : semanticPrimitives.v) (ty : type) :
    inferred ctxt v ∧ TYPE_TYPE ty v → TYPE ctxt ty := by
  intro h
  have disTM : ∀ ty tm v, TYPE_TYPE ty v → TERM_TYPE tm v → False := by
    intro ty tm v h1 h2
    cases ty <;> cases tm <;> simp only [TYPE_TYPE, TERM_TYPE] at h1 h2
    all_goals rcases h2 with ⟨x,y,hev,_,_⟩
    all_goals rw [h1] at hev
    all_goals simp [TYPE_v] at hev
  have disTH : ∀ ty th v, TYPE_TYPE ty v → THM_TYPE th v → False := by
    intro ty th v h1 h2
    cases ty <;> cases th <;> simp only [TYPE_TYPE, THM_TYPE] at h1 h2
    all_goals rcases h2 with ⟨x,y,hev,_,_⟩
    all_goals rw [h1] at hev
    all_goals simp [TYPE_v] at hev
  cases h.1
  case rule1 =>
    rename_i hm
    exact False.elim ((kernel_funs_inferred v).1 ty hm h.2)
  case rule2 =>
    rename_i ty' hp
    have he := (EqualityType_TYPE_TYPE).2.1 ty' _ ty _ ⟨hp.2, h.2⟩
    have heq : ty' = ty := he.mp rfl
    subst ty'
    exact hp.1
  case rule3 =>
    rename_i tm' hp
    exact False.elim (disTM ty tm' v h.2 hp.2)
  case rule4 =>
    rename_i th' hp
    exact False.elim (disTH ty th' v h.2 hp.2)
/- HOL4: inferred ctxt v ∧ TERM_TYPE tm v ⇒ TERM ctxt tm -/
theorem TERM_from_TERM_TYPE (ctxt : List update) (v : semanticPrimitives.v) (tm : term) :
    inferred ctxt v ∧ TERM_TYPE tm v → TERM ctxt tm := by
  intro h
  have disTY : ∀ ty tm v, TYPE_TYPE ty v → TERM_TYPE tm v → False := by
    intro ty tm v h1 h2
    cases ty <;> cases tm <;> simp only [TYPE_TYPE, TERM_TYPE] at h1 h2
    all_goals rcases h2 with ⟨x,y,hev,_,_⟩
    all_goals rw [h1] at hev
    all_goals simp [TYPE_v] at hev
  have disTH : ∀ tm th v, TERM_TYPE tm v → THM_TYPE th v → False := by
    intro tm th v h1 h2
    cases tm <;> cases th <;> simp only [TERM_TYPE, THM_TYPE] at h1 h2
    all_goals rcases h2 with ⟨x,y,hev,_,_⟩
    all_goals rcases h1 with ⟨x',y',hev',_,_⟩
    all_goals rw [hev'] at hev
    all_goals simp at hev
  cases h.1
  case rule1 =>
    rename_i hm
    exact False.elim ((kernel_funs_inferred v).2.1 tm hm h.2)
  case rule2 =>
    rename_i ty' hp
    exact False.elim (disTY ty' tm v hp.2 h.2)
  case rule3 =>
    rename_i tm' hp
    have he := (EqualityType_TERM_TYPE).2.1 tm' _ tm _ ⟨hp.2, h.2⟩
    have heq : tm' = tm := he.mp rfl
    subst tm'
    exact hp.1
  case rule4 =>
    rename_i th' hp
    exact False.elim (disTH tm th' v h.2 hp.2)
/- HOL4: inferred ctxt v ∧ THM_TYPE th v ⇒ THM ctxt th -/
theorem THM_from_THM_TYPE (ctxt : List update) (v : semanticPrimitives.v) (th : thm) :
    inferred ctxt v ∧ THM_TYPE th v → THM ctxt th := by
  intro h
  have disTY : ∀ ty th v, TYPE_TYPE ty v → THM_TYPE th v → False := by
    intro ty th v h1 h2
    cases ty <;> cases th <;> simp only [TYPE_TYPE, THM_TYPE] at h1 h2
    all_goals rcases h2 with ⟨x,y,hev,_,_⟩
    all_goals rw [h1] at hev
    all_goals simp [TYPE_v] at hev
  have disTM : ∀ tm th v, TERM_TYPE tm v → THM_TYPE th v → False := by
    intro tm th v h1 h2
    cases tm <;> cases th <;> simp only [TERM_TYPE, THM_TYPE] at h1 h2
    all_goals rcases h2 with ⟨x,y,hev,_,_⟩
    all_goals rcases h1 with ⟨x',y',hev',_,_⟩
    all_goals rw [hev'] at hev
    all_goals simp at hev
  cases h.1
  case rule1 =>
    rename_i hm
    exact False.elim ((kernel_funs_inferred v).2.2 th hm h.2)
  case rule2 =>
    rename_i ty' hp
    exact False.elim (disTY ty' th v hp.2 h.2)
  case rule3 =>
    rename_i tm' hp
    exact False.elim (disTM tm' th v hp.2 h.2)
  case rule4 =>
    rename_i th' hp
    have he := (EqualityType_THM_TYPE).2.1 th' _ th _ ⟨hp.2, h.2⟩
    have heq : th' = th := he.mp rfl
    subst th'
    exact hp.1
/- HOL4: do_opapp [Closure env v e; argv] = SOME (env1,e1) ⇔ env with v := nsBind v argv env.v = env1 ∧ e = e1 -/
theorem do_opapp_clos (env : sem_env v) (v : mlstring) (e : exp) (argv : semanticPrimitives.v) (env1 : sem_env semanticPrimitives.v) (e1 : exp) :
    (do_opapp [Closure env v e, argv] = some (env1, e1)) =
      ({ env with v := «namespace».nsBind v argv (sem_env.v env) } = env1 ∧ e = e1) := by
  simp [do_opapp]

/- HOL4: do_partial_app (Closure env v (Fun n e)) argv = SOME g ⇔ Closure (env with v := nsBind v argv env.v) n e = g -/
theorem do_partial_app_clos (env : sem_env v) (v : mlstring) (n : mlstring) (e : exp) (argv : semanticPrimitives.v) (g : semanticPrimitives.v) :
    (do_partial_app (Closure env v (Fun n e)) argv = some g) =
      (Closure { env with v := «namespace».nsBind v argv (sem_env.v env) } n e = g) := by
  simp [do_partial_app]

/- HOL4: ((∃k. s = s with clock := k) ⇔ T) ∧ ((∃k. s with clock := k' = s with clock := k) ⇔ T) -/
theorem same_clock_exists {α : Type} (s : state α) (k' : Nat) :
    (∃ k, s = { s with clock := k }) = True ∧ (∃ k, { s with clock := k' } = { s with clock := k }) = True := by
  constructor
  · apply propext
    constructor
    · intro _; trivial
    · intro _; exact ⟨s.clock, by cases s <;> rfl⟩
  · apply propext
    constructor
    · intro _; trivial
    · intro _; exact ⟨k', rfl⟩

/- HOL4: evaluate s (env with v := nsBind v w env1) [Mat (Var (Short v)) [(Pcon NONE [],ee)]] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  UNIT_TYPE () w -/
theorem evaluate_unit_check {α β : Type} (s : state α) (v : mlstring) (w : semanticPrimitives.v) (env1 : «namespace».namespace mlstring mlstring semanticPrimitives.v) (env : sem_env β) (ee : exp) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    evaluate s { env with v := «namespace».nsBind v w env1 } [Mat (Ident («namespace».Short v)) [(Pcon none [], ee)]] =
        (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        UNIT_TYPE () w := by
  intro he
  rcases Aux.M16PartK.matchIdent s _ v _ _ s' res w he
      (Aux.M16PartK.lookupBind v w env1) with herr | ⟨bs, hm, hb⟩
  · exact .inl herr
  right
  clear he hb
  cases w <;> try simp only [pmatch, reduceCtorEq] at hm
  case Conv tag vs =>
    cases tag <;> simp only [pmatch, reduceCtorEq] at hm
    cases vs with
    | nil => rfl
    | cons x xs => simp [LENGTH] at hm

/- HOL4: evaluate s env [Mat (Var (Short v)) [(Pcon NONE [Pvar a1; Pvar a2],ee)]] = (s',res) ∧
  nsLookup env.v (Short v) = SOME w ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  ∃v1 v2. w = Conv NONE [v1; v2] ∧ evaluate s (env with v := nsBind a2 v2 (nsBind a1 v1 env.v)) [ee] = (s',res) -/
theorem evaluate_mat_pair {α : Type} (s : state α) (env : sem_env v) (v : mlstring) (a1 : mlstring) (a2 : mlstring) (ee : exp) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) (w : semanticPrimitives.v) :
    evaluate s env [Mat (Ident («namespace».Short v)) [(Pcon none [Pvar a1, Pvar a2], ee)]] = (s', res) ∧
        «namespace».nsLookup (sem_env.v env) («namespace».Short v) = some w →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        ∃ v1 v2,
          w = Conv none [v1, v2] ∧
            evaluate s { env with v := «namespace».nsBind a2 v2 («namespace».nsBind a1 v1 (sem_env.v env)) } [ee] =
              (s', res) := by
  rintro ⟨he, hw⟩
  rcases Aux.M16PartK.matchIdent s env v _ ee s' res w he hw with herr | ⟨bs, hm, hb⟩
  · exact .inl herr
  right
  cases w <;> try simp only [pmatch, reduceCtorEq] at hm
  case Conv tag vs =>
    cases tag <;> simp only [pmatch, reduceCtorEq] at hm
    split at hm
    · obtain ⟨x, y, rfl, rfl⟩ := Aux.M16PartK.matchVars hm
      rw [Aux.M16PartK.appendVars] at hb
      exact ⟨x, y, rfl, hb⟩
    · contradiction

/- HOL4: evaluate s env [Mat (Var (Short v)) [(Pcon (SOME (Short «Sequent»)) [Pvar a1; Pvar a2],ee)]] = (s',res) ∧
  nsLookup env.c (Short «Sequent») = SOME (2,TypeStamp «Sequent» 43 0) ∧ nsLookup env.v (Short v) = SOME w ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  ∃v1 v2. THM_TYPE_HEAD w ∧ evaluate s (env with v := nsBind a2 v2 (nsBind a1 v1 env.v)) [ee] = (s',res) -/
theorem evaluate_mat_thm {α : Type} (s : state α) (env : sem_env v) (v : mlstring) (a1 : mlstring) (a2 : mlstring) (ee : exp) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) (w : semanticPrimitives.v) :
    evaluate s env
            [Mat (Ident («namespace».Short v))
                [(Pcon (some («namespace».Short (implode (lit "Sequent")))) [Pvar a1, Pvar a2], ee)]] =
          (s', res) ∧
        «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "Sequent"))) =
            some (2, TypeStamp (implode (lit "Sequent")) 43 0) ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short v) = some w →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        ∃ v1 v2,
          THM_TYPE_HEAD w ∧
            evaluate s { env with v := «namespace».nsBind a2 v2 («namespace».nsBind a1 v1 (sem_env.v env)) } [ee] =
              (s', res) := by
  rintro ⟨he, hc, hw⟩
  rcases Aux.M16PartK.matchIdent s env v _ ee s' res w he hw with herr | ⟨bs, hm, hb⟩
  · exact .inl herr
  right
  cases w <;> try simp only [pmatch, reduceCtorEq] at hm
  case Conv tag vs =>
    cases tag <;> simp only [pmatch, reduceCtorEq] at hm
    simp only [hc, same_ctor] at hm
    split at hm <;> try contradiction
    split at hm <;> try contradiction
    rename_i hstamp
    split at hm <;> try contradiction
    obtain ⟨x, y, rfl, rfl⟩ := Aux.M16PartK.matchVars hm
    rw [Aux.M16PartK.appendVars] at hb
    rw [← hstamp]
    exact ⟨x, y, ⟨_, _, _, rfl⟩, hb⟩

/- HOL4: evaluate s env [Let NONE (Assert (Var (Short v)) sa) ee] = (s',res) ∧ nsLookup env.v (Short v) = SOME w ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  check_shape env.c sa w ∧ evaluate s env [ee] = (s',res) -/
theorem evaluate_assert_check {α : Type} (s : state α) (env : sem_env v) (v : mlstring) (sa : shape_assert) (ee : exp) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) (w : semanticPrimitives.v) :
    evaluate s env [Let none (Assert (Ident («namespace».Short v)) sa) ee] = (s', res) ∧
        «namespace».nsLookup (sem_env.v env) («namespace».Short v) = some w →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        check_shape (sem_env.c env) sa w ∧ evaluate s env [ee] = (s', res) := by
  rintro ⟨he, hw⟩
  have hvar : evaluate s env [Ident («namespace».Short v)] = (s, semanticPrimitives.Rval [w]) := by
    rw [evaluate, hw]
  rw [evaluate, evaluate, hvar] at he
  simp only [HD] at he
  by_cases hs : check_shape env.c sa w
  · rw [if_pos hs, Aux.M16PartK.fixSelf] at he
    exact .inr ⟨hs, he⟩
  · rw [if_neg hs, Aux.M16PartK.fixSelf] at he
    simp only [Prod.mk.injEq] at he
    exact .inl ⟨s.clock, he.1.symm, .inl he.2.symm⟩

/- HOL4: nsLookup c n = SOME (l,TypeStamp cn tn p) ∧ check_shape c (ConsA n) w ⇒ ∃s q vs. w = Conv (SOME (TypeStamp s tn q)) vs -/
theorem check_shape_ConsA_HEAD (c : «namespace».namespace mlstring mlstring (Nat × stamp)) (n : «namespace».id mlstring mlstring) (l : Nat) (cn : mlstring) (tn : Nat) (p : Nat) (w : v) :
    «namespace».nsLookup c n = some (l, TypeStamp cn tn p) ∧ check_shape c (ConsA n) w →
      ∃ s q vs, w = Conv (some (TypeStamp s tn q)) vs := by
  rintro ⟨hc, hs⟩
  rw [check_shape] at hs
  cases w <;> try simp only [pmatch, ne_eq, not_true_eq_false] at hs
  case Conv tag vs =>
    cases tag <;> simp only [pmatch, not_true_eq_false] at hs
    simp only [hc] at hs
    split at hs
    · rename_i h
      have ht := h.1
      rename_i st
      cases st <;> simp only [same_type] at ht
      rw [ht]
      exact ⟨_, _, _, rfl⟩
    · exact (hs rfl).elim
/- HOL4: ∀w vs. v_to_list w = SOME vs ∧ EVERY h vs ⇒ LIST_TYPE_HEAD h w -/
theorem v_to_list_LIST_TYPE_HEAD (h : v → Prop) (w : v) (vs : List v) :
    v_to_list w = some vs ∧ EVERY h vs → LIST_TYPE_HEAD h w := by
  rintro ⟨hv, he⟩
  refine ⟨vs.map (fun _ => ()), ?_⟩
  induction vs generalizing w with
  | nil =>
    unfold v_to_list at hv
    simp only [List.map, LIST_TYPE]
    split at hv <;> simp_all [list_type_num]
    split at hv <;> simp at hv
  | cons x xs ih =>
    unfold v_to_list at hv
    simp only [EVERY] at he
    simp only [List.map, LIST_TYPE]
    split at hv <;> simp_all [list_type_num]
    rename_i st hd tl
    cases ht : v_to_list tl <;> simp [ht] at hv
    obtain ⟨_, rfl, rfl⟩ := hv
    exact ⟨_, _, ⟨rfl, rfl⟩, he.1, ih _ ht⟩
/- HOL4: (∀x. check_shape c sa x ⇒ h x) ∧ check_shape c (ListA sa) w ⇒ LIST_TYPE_HEAD h w -/
theorem check_shape_ListA_HEAD (c : «namespace».namespace mlstring mlstring (Nat × stamp)) (sa : shape_assert) (h : v → Prop) (w : v) :
    (∀ (x : v), check_shape c sa x → h x) ∧ check_shape c (ListA sa) w → LIST_TYPE_HEAD h w := by
  rintro ⟨ha, hs⟩
  unfold check_shape at hs
  cases hv : v_to_list w with
  | none => simp [hv] at hs
  | some vs =>
    apply v_to_list_LIST_TYPE_HEAD h w vs
    exact ⟨hv, by
      rw [hv] at hs
      have conv : ∀ xs, EVERY (check_shape c sa) xs → EVERY h xs := by
        intro xs hx
        induction xs with
        | nil => trivial
        | cons x xs ih =>
          simp only [EVERY] at hx ⊢
          exact ⟨ha x hx.1, ih hx.2⟩
      exact conv vs hs⟩
/- HOL4: (∀x. check_shape c a x ⇒ h1 x) ∧ (∀x. check_shape c b x ⇒ h2 x) ∧ check_shape c (TupleA [a; b]) w ⇒ PAIR_TYPE_HEAD h1 h2 w -/
theorem check_shape_TupleA_HEAD (c : «namespace».namespace mlstring mlstring (Nat × stamp)) (a : shape_assert) (h1 : v → Prop) (b : shape_assert) (h2 : v → Prop) (w : v) :
    (∀ (x : v), check_shape c a x → h1 x) ∧ (∀ (x : v), check_shape c b x → h2 x) ∧ check_shape c (TupleA [a, b]) w →
      PAIR_TYPE_HEAD h1 h2 w := by
  rintro ⟨ha, hb, hs⟩
  unfold PAIR_TYPE_HEAD ml_translator.PAIR_TYPE
  cases w <;> simp [check_shape] at hs
  case Conv ost vs =>
    cases ost <;> simp only at hs
    case none =>
      cases vs with
      | nil => simp [semanticPrimitives.check_shapes] at hs
      | cons x xs =>
        cases xs with
        | nil => simp [semanticPrimitives.check_shapes] at hs
        | cons y ys =>
          cases ys <;> simp [semanticPrimitives.check_shapes] at hs
          exact ⟨x, y, rfl, ha x hs.1, hb y hs.2⟩
/- HOL4: (check_shape c (PrimA StrT) w ⇒ STRING_TYPE_HEAD w) ∧
  (nsLookup c (Short «Tyvar») = SOME (1,TypeStamp «Tyvar» 41 0) ⇒ ∀w. check_shape c (ConsA (Short «Tyvar»)) w ⇒ TYPE_TYPE_HEAD w) ∧
  (nsLookup c (Short «Const») = SOME (2,... ... 42 1) ⇒ ∀w. check_shape c (ConsA (... ... )) w ⇒ TERM_TYPE_HEAD w) ∧
  (nsLookup c (Short «Sequent») = SOME (2,... ... 43 0) ⇒ ∀w. check_shape c (ConsA (... ... )) w ⇒ THM_TYPE_HEAD w) -/
theorem check_shape_heads (c : «namespace».namespace mlstring mlstring (Nat × stamp)) (w : v) :
    (check_shape c (PrimA StrT) w → STRING_TYPE_HEAD w) ∧
      («namespace».nsLookup c («namespace».Short (implode (lit "Tyvar"))) =
            some (1, TypeStamp (implode (lit "Tyvar")) 41 0) →
          ∀ (w : v), check_shape c (ConsA («namespace».Short (implode (lit "Tyvar")))) w → TYPE_TYPE_HEAD w) ∧
        («namespace».nsLookup c («namespace».Short (implode (lit "Const"))) =
              some (2, TypeStamp (implode (lit "Const")) 42 1) →
            ∀ (w : v), check_shape c (ConsA («namespace».Short (implode (lit "Const")))) w → TERM_TYPE_HEAD w) ∧
          («namespace».nsLookup c («namespace».Short (implode (lit "Sequent"))) =
              some (2, TypeStamp (implode (lit "Sequent")) 43 0) →
            ∀ (w : v), check_shape c (ConsA («namespace».Short (implode (lit "Sequent")))) w → THM_TYPE_HEAD w) := by
  constructor
  · intro hs
    unfold STRING_TYPE_HEAD
    cases w <;> simp [check_shape, check_type, STRING_TYPE, STRING_v] at hs ⊢
    case Litv l => cases l <;> simp_all [STRING_TYPE, STRING_v]
  constructor
  · intro hc w hs
    obtain ⟨s,q,vs,hw⟩ := check_shape_ConsA_HEAD c _ 1 _ 41 0 w ⟨hc,hs⟩
    exact ⟨s,q,vs,hw⟩
  constructor
  · intro hc w hs
    obtain ⟨s,q,vs,hw⟩ := check_shape_ConsA_HEAD c _ 2 _ 42 1 w ⟨hc,hs⟩
    exact ⟨s,q,vs,hw⟩
  · intro hc w hs
    obtain ⟨s,q,vs,hw⟩ := check_shape_ConsA_HEAD c _ 2 _ 43 0 w ⟨hc,hs⟩
    exact ⟨s,q,vs,hw⟩

/- HOL4: evaluate s env [Let NONE (Assert (Var (Short v)) (PrimA StrT)) ee] = (s',res) ∧ nsLookup env.v (Short v) = SOME w ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  STRING_TYPE_HEAD w ∧ evaluate s env [ee] = (s',res) -/
theorem evaluate_str_assert {α : Type} (s : state α) (env : sem_env v) (v : mlstring) (ee : exp) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) (w : semanticPrimitives.v) :
    evaluate s env [Let none (Assert (Ident («namespace».Short v)) (PrimA StrT)) ee] = (s', res) ∧
        «namespace».nsLookup (sem_env.v env) («namespace».Short v) = some w →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        STRING_TYPE_HEAD w ∧ evaluate s env [ee] = (s', res) := by
  intro h
  rcases evaluate_assert_check s env v (PrimA StrT) ee s' res w h with
    herr | ⟨hs, hb⟩
  · exact .inl herr
  · exact .inr ⟨(check_shape_heads env.c w).1 hs, hb⟩

/- HOL4: evaluate s env [Let NONE (Assert (Var (Short v)) (ConsA (Short «Tyvar»))) ee] = (s',res) ∧
  nsLookup env.c (Short «Tyvar») = SOME (1,TypeStamp «Tyvar» 41 0) ∧ nsLookup env.v (Short v) = SOME w ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TYPE_TYPE_HEAD w ∧ evaluate s env [ee] = (s',res) -/
theorem evaluate_ty_assert {α : Type} (s : state α) (env : sem_env v) (v : mlstring) (ee : exp) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) (w : semanticPrimitives.v) :
    evaluate s env
            [Let none (Assert (Ident («namespace».Short v)) (ConsA («namespace».Short (implode (lit "Tyvar"))))) ee] =
          (s', res) ∧
        «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "Tyvar"))) =
            some (1, TypeStamp (implode (lit "Tyvar")) 41 0) ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short v) = some w →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TYPE_TYPE_HEAD w ∧ evaluate s env [ee] = (s', res) := by
  rintro ⟨he, hc, hw⟩
  rcases evaluate_assert_check s env v (ConsA («namespace».Short (implode (lit "Tyvar")))) ee s' res w ⟨he, hw⟩ with
    herr | ⟨hs, hb⟩
  · exact .inl herr
  · exact .inr ⟨(check_shape_heads env.c w).2.1 hc w hs, hb⟩

/- HOL4: evaluate s env [Let NONE (Assert (Var (Short v)) (ConsA (Short «Const»))) ee] = (s',res) ∧
  nsLookup env.c (Short «Const») = SOME (2,TypeStamp «Const» 42 1) ∧ nsLookup env.v (Short v) = SOME w ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD w ∧ evaluate s env [ee] = (s',res) -/
theorem evaluate_tm_assert {α : Type} (s : state α) (env : sem_env v) (v : mlstring) (ee : exp) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) (w : semanticPrimitives.v) :
    evaluate s env
            [Let none (Assert (Ident («namespace».Short v)) (ConsA («namespace».Short (implode (lit "Const"))))) ee] =
          (s', res) ∧
        «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "Const"))) =
            some (2, TypeStamp (implode (lit "Const")) 42 1) ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short v) = some w →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD w ∧ evaluate s env [ee] = (s', res) := by
  rintro ⟨he, hc, hw⟩
  rcases evaluate_assert_check s env v (ConsA («namespace».Short (implode (lit "Const")))) ee s' res w ⟨he, hw⟩ with
    herr | ⟨hs, hb⟩
  · exact .inl herr
  · exact .inr ⟨(check_shape_heads env.c w).2.2.1 hc w hs, hb⟩

/- HOL4: evaluate s env [Let NONE (Assert (Var (Short v)) (ConsA (Short «Sequent»))) ee] = (s',res) ∧
  nsLookup env.c (Short «Sequent») = SOME (2,TypeStamp «Sequent» 43 0) ∧ nsLookup env.v (Short v) = SOME w ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  THM_TYPE_HEAD w ∧ evaluate s env [ee] = (s',res) -/
theorem evaluate_thm_assert {α : Type} (s : state α) (env : sem_env v) (v : mlstring) (ee : exp) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) (w : semanticPrimitives.v) :
    evaluate s env
            [Let none (Assert (Ident («namespace».Short v)) (ConsA («namespace».Short (implode (lit "Sequent"))))) ee] =
          (s', res) ∧
        «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "Sequent"))) =
            some (2, TypeStamp (implode (lit "Sequent")) 43 0) ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short v) = some w →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        THM_TYPE_HEAD w ∧ evaluate s env [ee] = (s', res) := by
  rintro ⟨he, hc, hw⟩
  rcases evaluate_assert_check s env v (ConsA («namespace».Short (implode (lit "Sequent")))) ee s' res w ⟨he, hw⟩ with
    herr | ⟨hs, hb⟩
  · exact .inl herr
  · exact .inr ⟨(check_shape_heads env.c w).2.2.2 hc w hs, hb⟩

/- HOL4: evaluate s env [Let NONE (Assert (Var (Short v)) (ListA (ConsA (Short «Tyvar»)))) ee] = (s',res) ∧
  nsLookup env.c (Short «Tyvar») = SOME (1,TypeStamp «Tyvar» 41 0) ∧ nsLookup env.v (Short v) = SOME w ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  LIST_TYPE_HEAD TYPE_TYPE_HEAD w ∧ evaluate s env [ee] = (s',res) -/
theorem evaluate_ty_list_assert {α : Type} (s : state α) (env : sem_env v) (v : mlstring) (ee : exp) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) (w : semanticPrimitives.v) :
    evaluate s env
            [Let none (Assert (Ident («namespace».Short v)) (ListA (ConsA («namespace».Short (implode (lit "Tyvar"))))))
                ee] =
          (s', res) ∧
        «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "Tyvar"))) =
            some (1, TypeStamp (implode (lit "Tyvar")) 41 0) ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short v) = some w →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        LIST_TYPE_HEAD TYPE_TYPE_HEAD w ∧ evaluate s env [ee] = (s', res) := by
  rintro ⟨he, hc, hv⟩
  rcases evaluate_assert_check s env v _ ee s' res w ⟨he, hv⟩ with herr | ⟨hs, hbody⟩
  · exact Or.inl herr
  have head := (check_shape_heads env.c w).2.1 hc
  exact Or.inr ⟨Aux.M16PartKA.listShape env.c _ TYPE_TYPE_HEAD w head hs, hbody⟩

/- HOL4: evaluate s env [Let NONE (Assert (Var (Short v)) (ListA (ConsA (Short «Const»)))) ee] = (s',res) ∧
  nsLookup env.c (Short «Const») = SOME (2,TypeStamp «Const» 42 1) ∧ nsLookup env.v (Short v) = SOME w ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  LIST_TYPE_HEAD TERM_TYPE_HEAD w ∧ evaluate s env [ee] = (s',res) -/
theorem evaluate_tm_list_assert {α : Type} (s : state α) (env : sem_env v) (v : mlstring) (ee : exp) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) (w : semanticPrimitives.v) :
    evaluate s env
            [Let none (Assert (Ident («namespace».Short v)) (ListA (ConsA («namespace».Short (implode (lit "Const"))))))
                ee] =
          (s', res) ∧
        «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "Const"))) =
            some (2, TypeStamp (implode (lit "Const")) 42 1) ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short v) = some w →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        LIST_TYPE_HEAD TERM_TYPE_HEAD w ∧ evaluate s env [ee] = (s', res) := by
  rintro ⟨he, hc, hv⟩
  rcases evaluate_assert_check s env v _ ee s' res w ⟨he, hv⟩ with herr | ⟨hs, hbody⟩
  · exact Or.inl herr
  have head := (check_shape_heads env.c w).2.2.1 hc
  exact Or.inr ⟨Aux.M16PartKA.listShape env.c _ TERM_TYPE_HEAD w head hs, hbody⟩

/- HOL4: evaluate s env [Let NONE (Assert (Var (Short v)) (ListA (ConsA (Short «Sequent»)))) ee] = (s',res) ∧
  nsLookup env.c (Short «Sequent») = SOME (2,TypeStamp «Sequent» 43 0) ∧ nsLookup env.v (Short v) = SOME w ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  LIST_TYPE_HEAD THM_TYPE_HEAD w ∧ evaluate s env [ee] = (s',res) -/
theorem evaluate_thm_list_assert {α : Type} (s : state α) (env : sem_env v) (v : mlstring) (ee : exp) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) (w : semanticPrimitives.v) :
    evaluate s env
            [Let none (Assert (Ident («namespace».Short v)) (ListA (ConsA («namespace».Short (implode (lit "Sequent"))))))
                ee] =
          (s', res) ∧
        «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "Sequent"))) =
            some (2, TypeStamp (implode (lit "Sequent")) 43 0) ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short v) = some w →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        LIST_TYPE_HEAD THM_TYPE_HEAD w ∧ evaluate s env [ee] = (s', res) := by
  rintro ⟨he, hc, hv⟩
  rcases evaluate_assert_check s env v _ ee s' res w ⟨he, hv⟩ with herr | ⟨hs, hbody⟩
  · exact Or.inl herr
  have head := (check_shape_heads env.c w).2.2.2 hc
  exact Or.inr ⟨Aux.M16PartKA.listShape env.c _ THM_TYPE_HEAD w head hs, hbody⟩

/- HOL4: evaluate s env [Let NONE (Assert (Var (Short v)) (ListA (TupleA [ConsA (Short «Tyvar»); ConsA (Short «Tyvar»)]))) ee] =
  (s',res) ∧ nsLookup env.c (Short «Tyvar») = SOME (1,TypeStamp «Tyvar» 41 0) ∧ nsLookup env.v (Short v) = SOME w ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD) w ∧ evaluate s env [ee] = (s',res) -/
theorem evaluate_ty_ty_list_assert {α : Type} (s : state α) (env : sem_env v) (v : mlstring) (ee : exp) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) (w : semanticPrimitives.v) :
    evaluate s env
            [Let none
                (Assert (Ident («namespace».Short v))
                  (ListA
                    (TupleA
                      [ConsA («namespace».Short (implode (lit "Tyvar"))),
                        ConsA («namespace».Short (implode (lit "Tyvar")))])))
                ee] =
          (s', res) ∧
        «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "Tyvar"))) =
            some (1, TypeStamp (implode (lit "Tyvar")) 41 0) ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short v) = some w →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD) w ∧ evaluate s env [ee] = (s', res) := by
  rintro ⟨he, hc, hv⟩
  rcases evaluate_assert_check s env v _ ee s' res w ⟨he, hv⟩ with herr | ⟨hs, hbody⟩
  · exact Or.inl herr
  have head := (check_shape_heads env.c w).2.1 hc
  refine Or.inr ⟨Aux.M16PartKA.listShape env.c _ (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD) w ?_ hs, hbody⟩
  intro x hx
  exact Aux.M16PartKA.pairShape env.c _ TYPE_TYPE_HEAD x head hx

/- HOL4: evaluate s env [Let NONE (Assert (Var (Short v)) (ListA (TupleA [ConsA (Short «Const»); ConsA (Short «Const»)]))) ee] =
  (s',res) ∧ nsLookup env.c (Short «Const») = SOME (2,TypeStamp «Const» 42 1) ∧ nsLookup env.v (Short v) = SOME w ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  LIST_TYPE_HEAD (PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD) w ∧ evaluate s env [ee] = (s',res) -/
theorem evaluate_tm_tm_list_assert {α : Type} (s : state α) (env : sem_env v) (v : mlstring) (ee : exp) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) (w : semanticPrimitives.v) :
    evaluate s env
            [Let none
                (Assert (Ident («namespace».Short v))
                  (ListA
                    (TupleA
                      [ConsA («namespace».Short (implode (lit "Const"))),
                        ConsA («namespace».Short (implode (lit "Const")))])))
                ee] =
          (s', res) ∧
        «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "Const"))) =
            some (2, TypeStamp (implode (lit "Const")) 42 1) ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short v) = some w →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        LIST_TYPE_HEAD (PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD) w ∧ evaluate s env [ee] = (s', res) := by
  rintro ⟨he, hc, hv⟩
  rcases evaluate_assert_check s env v _ ee s' res w ⟨he, hv⟩ with herr | ⟨hs, hbody⟩
  · exact Or.inl herr
  have head := (check_shape_heads env.c w).2.2.1 hc
  refine Or.inr ⟨Aux.M16PartKA.listShape env.c _ (PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD) w ?_ hs, hbody⟩
  intro x hx
  exact Aux.M16PartKA.pairShape env.c _ TERM_TYPE_HEAD x head hx

/- HOL4: do_opapp [types_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  UNIT_TYPE () v -/
theorem types_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [types_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        UNIT_TYPE () v := by
  rintro ⟨ha, he⟩
  simp only [types_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  exact evaluate_unit_check s _ v _ _ _ s' res he

/- HOL4: do_opapp [constants_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  UNIT_TYPE () v -/
theorem constants_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [constants_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        UNIT_TYPE () v := by
  rintro ⟨ha, he⟩
  simp only [constants_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  exact evaluate_unit_check s _ v _ _ _ s' res he

/- HOL4: do_opapp [axioms_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  UNIT_TYPE () v -/
theorem axioms_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [axioms_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        UNIT_TYPE () v := by
  rintro ⟨ha, he⟩
  simp only [axioms_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  exact evaluate_unit_check s _ v _ _ _ s' res he

/- HOL4: do_opapp [mk_vartype_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  ∃x. STRING_TYPE x v -/
theorem mk_vartype_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [mk_vartype_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        ∃ x, STRING_TYPE x v := by
  rintro ⟨ha, he⟩
  simp only [mk_vartype_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_str_assert s _ _ _ s' res v
      ⟨he, by
        dsimp only
        simp only [namespaceProps.Aux.nsLookup_nsBind_eq, ↓reduceIte]⟩ with herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [call_new_type_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  PAIR_TYPE_HEAD STRING_TYPE_HEAD INT_HEAD v -/
theorem call_new_type_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [call_new_type_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        PAIR_TYPE_HEAD STRING_TYPE_HEAD INT_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [call_new_type_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_pair s _ _ _ _ _ s' res v
      ⟨he, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨x, y, hxy, he₁⟩
  · exact Or.inl herr
  rcases evaluate_str_assert s _ _ _ s' res x
      ⟨he₁, by
        dsimp only
        apply Aux.M16PartL.skipBind
        · decide
        exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨hx, he₂⟩
  · exact Or.inl herr
  rcases Aux.M16PartL.compareIntHead s _ _ _ _ s' res y he₂
      (by dsimp only; exact Aux.M16PartL.lookupBind) with ⟨hs, hr⟩ | hy
  · exact Or.inl ⟨s.clock, hs, Or.inl hr⟩
  · exact Or.inr ⟨x, y, hxy, hx, hy⟩

/- HOL4: do_opapp [is_type_v; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TYPE_TYPE_HEAD w -/
theorem is_type_v_head {α : Type} (w : v) (env : sem_env v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List v) v) :
    do_opapp [is_type_v, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TYPE_TYPE_HEAD w := by
  rintro ⟨ha, he⟩
  simp only [is_type_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_ty_assert s _ _ _ s' res w
      ⟨he, Aux.M16PartL.kernelTyvar, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨hw, _⟩
  · exact Or.inl herr
  · exact Or.inr hw

/- HOL4: do_opapp [concl_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  THM_TYPE_HEAD v -/
theorem concl_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [concl_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        THM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [concl_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_thm s _ _ _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelSequent, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨_, _, hv, _⟩
  · exact Or.inl herr
  · exact Or.inr hv

/- HOL4: do_partial_app trans_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  THM_TYPE_HEAD v ∧ THM_TYPE_HEAD w -/
theorem trans_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app trans_v v = some g ∧ do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        THM_TYPE_HEAD v ∧ THM_TYPE_HEAD w := by
  rintro ⟨hp, ha, he⟩
  simp only [trans_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_thm s _ _ _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelSequent, by
        dsimp only
        repeat (apply Aux.M16PartL.skipBind; decide)
        exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨_, _, hv, he₁⟩
  · exact Or.inl herr
  rcases evaluate_mat_thm s _ _ _ _ _ s' res w
      ⟨he₁, Aux.M16PartL.kernelSequent, by
        dsimp only
        repeat (apply Aux.M16PartL.skipBind; decide)
        exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨_, _, hw, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨hv, hw⟩

/- HOL4: do_opapp [beta_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem beta_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [beta_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [beta_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelConst, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_partial_app call_variant_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  LIST_TYPE_HEAD TERM_TYPE_HEAD v ∧ TERM_TYPE_HEAD w -/
theorem call_variant_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app call_variant_v v = some g ∧ do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        LIST_TYPE_HEAD TERM_TYPE_HEAD v ∧ TERM_TYPE_HEAD w := by
  rintro ⟨hp, ha, he⟩
  simp only [call_variant_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_list_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelConst, by
        dsimp only
        repeat (apply Aux.M16PartL.skipBind; decide)
        exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨hv, he₁⟩
  · exact Or.inl herr
  rcases evaluate_tm_assert s _ _ _ s' res w
      ⟨he₁, Aux.M16PartL.kernelConst, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨hw, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨hv, hw⟩

/- HOL4: do_partial_app vsubst_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  LIST_TYPE_HEAD (PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD) v ∧ TERM_TYPE_HEAD w -/
theorem vsubst_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app vsubst_v v = some g ∧ do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        LIST_TYPE_HEAD (PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD) v ∧ TERM_TYPE_HEAD w := by
  rintro ⟨hp, ha, he⟩
  simp only [vsubst_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_tm_list_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelConst, by
        dsimp only
        repeat (apply Aux.M16PartL.skipBind; decide)
        exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨hv, he₁⟩
  · exact Or.inl herr
  rcases evaluate_tm_assert s _ _ _ s' res w
      ⟨he₁, Aux.M16PartL.kernelConst, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨hw, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨hv, hw⟩

/- HOL4: do_opapp [dest_type_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TYPE_TYPE_HEAD v -/
theorem dest_type_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [dest_type_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TYPE_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [dest_type_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_ty_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelTyvar, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [is_vartype_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TYPE_TYPE_HEAD v -/
theorem is_vartype_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [is_vartype_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TYPE_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [is_vartype_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_ty_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelTyvar, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [is_var_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem is_var_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [is_var_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [is_var_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelConst, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [is_const_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem is_const_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [is_const_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [is_const_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelConst, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [is_abs_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem is_abs_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [is_abs_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [is_abs_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelConst, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [is_comb_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem is_comb_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [is_comb_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [is_comb_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelConst, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [rand_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem rand_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [rand_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [rand_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelConst, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [rator_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem rator_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [rator_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [rator_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelConst, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [dest_var_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem dest_var_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [dest_var_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [dest_var_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelConst, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [dest_const_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem dest_const_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [dest_const_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [dest_const_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelConst, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [dest_comb_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem dest_comb_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [dest_comb_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [dest_comb_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartL.kernelConst, by dsimp only; exact Aux.M16PartL.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [dest_abs_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem dest_abs_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [dest_abs_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  intro h
  simp only [kernel_funs_v_def] at h
  simp [do_opapp] at h
  rcases h with ⟨⟨henv, hexp⟩, he⟩
  rw [← hexp] at he
  have hc : «namespace».nsLookup env.c («namespace».Short (implode (lit "Const"))) = some (2, TypeStamp (implode (lit "Const")) 42 1) := by
    rw [← henv]
    simpa using Aux.M16PartLA.const_69
  have hx := evaluate_tm_assert s env (implode (lit "v13")) _ s' res v ⟨he, hc, by
    rw [← henv]
    dsimp only
    change «namespace».nsLookup
      («namespace».nsBind (implode (lit "v13")) v _) («namespace».Short (implode (lit "v13"))) = some v
    exact Aux.M16PartLA.lookupBind⟩
  rcases hx with hx | ⟨hx, _⟩
  · exact Or.inl hx
  · exact Or.inr hx

/- HOL4: do_opapp [dest_vartype_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TYPE_TYPE_HEAD v -/
theorem dest_vartype_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [dest_vartype_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TYPE_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [dest_vartype_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_ty_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartLA.kernelTyvar, by dsimp only; exact Aux.M16PartLA.firstBind⟩ with
    herr | ⟨hv, _⟩
  · exact Or.inl herr
  · exact Or.inr hv

/- HOL4: do_opapp [dest_eq_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem dest_eq_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [dest_eq_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [dest_eq_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartLA.kernelConst, by dsimp only; exact Aux.M16PartLA.firstBind⟩ with
    herr | ⟨hv, _⟩
  · exact Or.inl herr
  · exact Or.inr hv

/- HOL4: do_opapp [call_tyvars_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TYPE_TYPE_HEAD v -/
theorem call_tyvars_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [call_tyvars_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TYPE_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [call_tyvars_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_ty_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartLA.kernelTyvar, by dsimp only; exact Aux.M16PartLA.firstBind⟩ with
    herr | ⟨hv, _⟩
  · exact Or.inl herr
  · exact Or.inr hv

/- HOL4: do_opapp [call_type_vars_in_term_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem call_type_vars_in_term_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [call_type_vars_in_term_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [call_type_vars_in_term_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartLA.kernelConst, by dsimp only; exact Aux.M16PartLA.firstBind⟩ with
    herr | ⟨hv, _⟩
  · exact Or.inl herr
  · exact Or.inr hv

/- HOL4: do_opapp [new_basic_definition_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem new_basic_definition_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [new_basic_definition_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [new_basic_definition_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartLA.kernelConst, by dsimp only; exact Aux.M16PartLA.firstBind⟩ with
    herr | ⟨hv, _⟩
  · exact Or.inl herr
  · exact Or.inr hv

/- HOL4: do_opapp [new_specification_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  THM_TYPE_HEAD v -/
theorem new_specification_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [new_specification_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        THM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [new_specification_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_thm s _ _ _ _ _ s' res v
      ⟨he, Aux.M16PartLA.kernelSequent, by dsimp only; exact Aux.M16PartLA.firstBind⟩ with
    herr | ⟨_, _, hv, _⟩
  · exact Or.inl herr
  · exact Or.inr hv

/- HOL4: do_opapp [get_const_type_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  STRING_TYPE_HEAD v -/
theorem get_const_type_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [get_const_type_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        STRING_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [get_const_type_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_str_assert s _ _ _ s' res v
      ⟨he, by dsimp only; exact Aux.M16PartLA.firstBind⟩ with
    herr | ⟨hv, _⟩
  · exact Or.inl herr
  · exact Or.inr hv

/- HOL4: do_opapp [new_constant_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  PAIR_TYPE_HEAD STRING_TYPE_HEAD TYPE_TYPE_HEAD v -/
theorem new_constant_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [new_constant_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        PAIR_TYPE_HEAD STRING_TYPE_HEAD TYPE_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [new_constant_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_pair s _ _ _ _ _ s' res v
      ⟨he, by dsimp only; exact Aux.M16PartLA.firstBind⟩ with
    herr | ⟨x, y, hxy, he₁⟩
  · exact Or.inl herr
  rcases evaluate_str_assert s _ _ _ s' res x
      ⟨he₁, by
        dsimp only
        apply Aux.M16PartLA.skipBind
        · decide
        exact Aux.M16PartLA.firstBind⟩ with
    herr | ⟨hx, he₂⟩
  · exact Or.inl herr
  rcases evaluate_ty_assert s _ _ _ s' res y
      ⟨he₂, Aux.M16PartLA.kernelTyvar, by dsimp only; exact Aux.M16PartLA.firstBind⟩ with
    herr | ⟨hy, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨x, y, hxy, hx, hy⟩

/- HOL4: do_opapp [mk_var_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  PAIR_TYPE_HEAD STRING_TYPE_HEAD TYPE_TYPE_HEAD v -/
theorem mk_var_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [mk_var_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        PAIR_TYPE_HEAD STRING_TYPE_HEAD TYPE_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [mk_var_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_pair s _ _ _ _ _ s' res v
      ⟨he, by dsimp only; exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨x, y, hxy, he₁⟩
  · exact Or.inl herr
  rcases evaluate_str_assert s _ _ _ s' res x
      ⟨he₁, by
        dsimp only
        apply Aux.M16PartLB.skipBind
        · decide
        exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨hx, he₂⟩
  · exact Or.inl herr
  rcases evaluate_ty_assert s _ _ _ s' res y
      ⟨he₂, Aux.M16PartLB.kernelTyvar, by dsimp only; exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨hy, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨x, y, hxy, hx, hy⟩

/- HOL4: do_opapp [mk_comb_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD v -/
theorem mk_comb_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [mk_comb_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [mk_comb_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_pair s _ _ _ _ _ s' res v
      ⟨he, by dsimp only; exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨x, y, hxy, he₁⟩
  · exact Or.inl herr
  rcases evaluate_tm_assert s _ _ _ s' res x
      ⟨he₁, Aux.M16PartLB.kernelConst, by
        dsimp only
        apply Aux.M16PartLB.skipBind
        · decide
        exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨hx, he₂⟩
  · exact Or.inl herr
  rcases evaluate_tm_assert s _ _ _ s' res y
      ⟨he₂, Aux.M16PartLB.kernelConst, by dsimp only; exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨hy, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨x, y, hxy, hx, hy⟩

/- HOL4: do_opapp [get_type_arity_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  STRING_TYPE_HEAD v -/
theorem get_type_arity_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [get_type_arity_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        STRING_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [get_type_arity_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_str_assert s _ _ _ s' res v
      ⟨he, by dsimp only; exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨hv, _⟩
  · exact Or.inl herr
  exact Or.inr hv

/- HOL4: do_opapp [mk_type_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  PAIR_TYPE_HEAD STRING_TYPE_HEAD (LIST_TYPE_HEAD TYPE_TYPE_HEAD) v -/
theorem mk_type_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [mk_type_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        PAIR_TYPE_HEAD STRING_TYPE_HEAD (LIST_TYPE_HEAD TYPE_TYPE_HEAD) v := by
  rintro ⟨ha, he⟩
  simp only [mk_type_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_pair s _ _ _ _ _ s' res v
      ⟨he, by dsimp only; exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨x, y, hxy, he₁⟩
  · exact Or.inl herr
  rcases evaluate_str_assert s _ _ _ s' res x
      ⟨he₁, by
        dsimp only
        apply Aux.M16PartLB.skipBind
        · decide
        exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨hx, he₂⟩
  · exact Or.inl herr
  rcases evaluate_ty_list_assert s _ _ _ s' res y
      ⟨he₂, Aux.M16PartLB.kernelTyvar, by dsimp only; exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨hy, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨x, y, hxy, hx, hy⟩

/- HOL4: do_opapp [refl_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem refl_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [refl_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [refl_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartLB.kernelConst, by dsimp only; exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨hv, _⟩
  · exact Or.inl herr
  exact Or.inr hv

/- HOL4: do_opapp [mk_const_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  PAIR_TYPE_HEAD STRING_TYPE_HEAD (LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD)) v -/
theorem mk_const_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [mk_const_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        PAIR_TYPE_HEAD STRING_TYPE_HEAD (LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD)) v := by
  rintro ⟨ha, he⟩
  simp only [mk_const_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_pair s _ _ _ _ _ s' res v
      ⟨he, by dsimp only; exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨x, y, hxy, he₁⟩
  · exact Or.inl herr
  rcases evaluate_str_assert s _ _ _ s' res x
      ⟨he₁, by
        dsimp only
        apply Aux.M16PartLB.skipBind
        · decide
        exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨hx, he₂⟩
  · exact Or.inl herr
  rcases evaluate_ty_ty_list_assert s _ _ _ s' res y
      ⟨he₂, Aux.M16PartLB.kernelTyvar, by dsimp only; exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨hy, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨x, y, hxy, hx, hy⟩

/- HOL4: do_opapp [freesl_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  LIST_TYPE_HEAD TERM_TYPE_HEAD v -/
theorem freesl_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [freesl_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        LIST_TYPE_HEAD TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [freesl_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_list_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartLB.kernelConst, by dsimp only; exact Aux.M16PartLB.lookupBind⟩ with
    herr | ⟨hv, _⟩
  · exact Or.inl herr
  exact Or.inr hv

/- HOL4: do_opapp [assume_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem assume_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [assume_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [assume_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartM.kernelConst, by dsimp only; exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [hyp_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  THM_TYPE_HEAD v -/
theorem hyp_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [hyp_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        THM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [hyp_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_thm s _ _ _ _ _ s' res v
      ⟨he, Aux.M16PartM.kernelSequent, by dsimp only; exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨_, _, h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [dest_thm_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  THM_TYPE_HEAD v -/
theorem dest_thm_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [dest_thm_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        THM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [dest_thm_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_thm s _ _ _ _ _ s' res v
      ⟨he, Aux.M16PartM.kernelSequent, by dsimp only; exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨_, _, h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [mk_comb_1_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  PAIR_TYPE_HEAD THM_TYPE_HEAD THM_TYPE_HEAD v -/
theorem mk_comb_1_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [mk_comb_1_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        PAIR_TYPE_HEAD THM_TYPE_HEAD THM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [mk_comb_1_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_pair s _ _ _ _ _ s' res v
      ⟨he, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨x, y, hxy, he₁⟩
  · exact Or.inl herr
  rcases evaluate_mat_thm s _ _ _ _ _ s' res x
      ⟨he₁, Aux.M16PartM.kernelSequent, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨_, _, hx, he₂⟩
  · exact Or.inl herr
  rcases evaluate_mat_thm s _ _ _ _ _ s' res y
      ⟨he₂, Aux.M16PartM.kernelSequent, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨_, _, hy, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨x, y, hxy, hx, hy⟩

/- HOL4: do_opapp [new_basic_type_definition_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  PAIR_TYPE_HEAD STRING_TYPE_HEAD (PAIR_TYPE_HEAD STRING_TYPE_HEAD (PAIR_TYPE_HEAD STRING_TYPE_HEAD THM_TYPE_HEAD)) v -/
theorem new_basic_type_definition_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [new_basic_type_definition_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        PAIR_TYPE_HEAD STRING_TYPE_HEAD (PAIR_TYPE_HEAD STRING_TYPE_HEAD (PAIR_TYPE_HEAD STRING_TYPE_HEAD THM_TYPE_HEAD))
          v := by
  rintro ⟨ha, he⟩
  simp only [new_basic_type_definition_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_pair s _ _ _ _ _ s' res v
      ⟨he, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨x, y, hxy, he₁⟩
  · exact Or.inl herr
  rcases evaluate_mat_pair s _ _ _ _ _ s' res y
      ⟨he₁, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨z, t, hzt, he₂⟩
  · exact Or.inl herr
  rcases evaluate_mat_pair s _ _ _ _ _ s' res t
      ⟨he₂, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨a, b, hab, he₃⟩
  · exact Or.inl herr
  rcases evaluate_str_assert s _ _ _ s' res x
      ⟨he₃, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨hx, he₄⟩
  · exact Or.inl herr
  rcases evaluate_str_assert s _ _ _ s' res z
      ⟨he₄, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨hz, he₅⟩
  · exact Or.inl herr
  rcases evaluate_str_assert s _ _ _ s' res a
      ⟨he₅, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨ha, he₆⟩
  · exact Or.inl herr
  rcases evaluate_mat_thm s _ _ _ _ _ s' res b
      ⟨he₆, Aux.M16PartM.kernelSequent, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨_, _, hb, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨x, y, hxy, hx, z, t, hzt, hz, a, b, hab, ha, hb⟩

/- HOL4: do_partial_app call_type_subst_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD) v ∧ TYPE_TYPE_HEAD w -/
theorem call_type_subst_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app call_type_subst_v v = some g ∧ do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD) v ∧ TYPE_TYPE_HEAD w := by
  rintro ⟨hp, ha, he⟩
  simp only [call_type_subst_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_ty_ty_list_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartM.kernelTyvar, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h₁, he₁⟩
  · exact Or.inl herr
  rcases evaluate_ty_assert s _ _ _ s' res w
      ⟨he₁, Aux.M16PartM.kernelTyvar, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h₂, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨h₁, h₂⟩

/- HOL4: do_partial_app inst_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD) v ∧ TERM_TYPE_HEAD w -/
theorem inst_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app inst_v v = some g ∧ do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD) v ∧ TERM_TYPE_HEAD w := by
  rintro ⟨hp, ha, he⟩
  simp only [inst_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_ty_ty_list_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartM.kernelTyvar, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h₁, he₁⟩
  · exact Or.inl herr
  rcases evaluate_tm_assert s _ _ _ s' res w
      ⟨he₁, Aux.M16PartM.kernelConst, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h₂, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨h₁, h₂⟩

/- HOL4: do_partial_app abs_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  THM_TYPE_HEAD w ∧ TERM_TYPE_HEAD v -/
theorem abs_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app abs_1_v v = some g ∧ do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        THM_TYPE_HEAD w ∧ TERM_TYPE_HEAD v := by
  rintro ⟨hp, ha, he⟩
  simp only [abs_1_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_thm s _ _ _ _ _ s' res w
      ⟨he, Aux.M16PartM.kernelSequent, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨_, _, h₁, he₁⟩
  · exact Or.inl herr
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he₁, Aux.M16PartM.kernelConst, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h₂, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨h₁, h₂⟩

/- HOL4: do_partial_app eq_mp_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  THM_TYPE_HEAD v ∧ THM_TYPE_HEAD w -/
theorem eq_mp_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app eq_mp_v v = some g ∧ do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        THM_TYPE_HEAD v ∧ THM_TYPE_HEAD w := by
  rintro ⟨hp, ha, he⟩
  simp only [eq_mp_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_thm s _ _ _ _ _ s' res v
      ⟨he, Aux.M16PartM.kernelSequent, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨_, _, h₁, he₁⟩
  · exact Or.inl herr
  rcases evaluate_mat_thm s _ _ _ _ _ s' res w
      ⟨he₁, Aux.M16PartM.kernelSequent, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨_, _, h₂, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨h₁, h₂⟩

/- HOL4: do_partial_app deduct_antisym_rule_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  THM_TYPE_HEAD v ∧ THM_TYPE_HEAD w -/
theorem deduct_antisym_rule_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app deduct_antisym_rule_v v = some g ∧
        do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        THM_TYPE_HEAD v ∧ THM_TYPE_HEAD w := by
  rintro ⟨hp, ha, he⟩
  simp only [deduct_antisym_rule_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_thm s _ _ _ _ _ s' res v
      ⟨he, Aux.M16PartM.kernelSequent, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨_, _, h₁, he₁⟩
  · exact Or.inl herr
  rcases evaluate_mat_thm s _ _ _ _ _ s' res w
      ⟨he₁, Aux.M16PartM.kernelSequent, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨_, _, h₂, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨h₁, h₂⟩

/- HOL4: do_partial_app inst_type_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  THM_TYPE_HEAD w ∧ LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD) v -/
theorem inst_type_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app inst_type_v v = some g ∧ do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        THM_TYPE_HEAD w ∧ LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD) v := by
  rintro ⟨hp, ha, he⟩
  simp only [inst_type_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_thm s _ _ _ _ _ s' res w
      ⟨he, Aux.M16PartM.kernelSequent, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨_, _, h₁, he₁⟩
  · exact Or.inl herr
  rcases evaluate_ty_ty_list_assert s _ _ _ s' res v
      ⟨he₁, Aux.M16PartM.kernelTyvar, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h₂, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨h₁, h₂⟩

/- HOL4: do_partial_app inst_1_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  THM_TYPE_HEAD w ∧ LIST_TYPE_HEAD (PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD) v -/
theorem inst_1_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app inst_1_v v = some g ∧ do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        THM_TYPE_HEAD w ∧ LIST_TYPE_HEAD (PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD) v := by
  rintro ⟨hp, ha, he⟩
  simp only [inst_1_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_thm s _ _ _ _ _ s' res w
      ⟨he, Aux.M16PartM.kernelSequent, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨_, _, h₁, he₁⟩
  · exact Or.inl herr
  rcases evaluate_tm_tm_list_assert s _ _ _ s' res v
      ⟨he₁, Aux.M16PartM.kernelConst, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h₂, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨h₁, h₂⟩

/- HOL4: do_opapp [new_axiom_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem new_axiom_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [new_axiom_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [new_axiom_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartM.kernelConst, by dsimp only; exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [call_type_of_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem call_type_of_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [call_type_of_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [call_type_of_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartM.kernelConst, by dsimp only; exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_partial_app call_vfree_in_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v ∧ TERM_TYPE_HEAD w -/
theorem call_vfree_in_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app call_vfree_in_v v = some g ∧ do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v ∧ TERM_TYPE_HEAD w := by
  rintro ⟨hp, ha, he⟩
  simp only [call_vfree_in_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartM.kernelConst, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h₁, he₁⟩
  · exact Or.inl herr
  rcases evaluate_tm_assert s _ _ _ s' res w
      ⟨he₁, Aux.M16PartM.kernelConst, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h₂, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨h₁, h₂⟩

/- HOL4: do_partial_app call_freesin_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  LIST_TYPE_HEAD TERM_TYPE_HEAD v ∧ TERM_TYPE_HEAD w -/
theorem call_freesin_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app call_freesin_v v = some g ∧ do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        LIST_TYPE_HEAD TERM_TYPE_HEAD v ∧ TERM_TYPE_HEAD w := by
  rintro ⟨hp, ha, he⟩
  simp only [call_freesin_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_list_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartM.kernelConst, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h₁, he₁⟩
  · exact Or.inl herr
  rcases evaluate_tm_assert s _ _ _ s' res w
      ⟨he₁, Aux.M16PartM.kernelConst, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h₂, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨h₁, h₂⟩

/- HOL4: do_opapp [mk_abs_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD v -/
theorem mk_abs_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [mk_abs_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [mk_abs_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_pair s _ _ _ _ _ s' res v
      ⟨he, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨x, y, hxy, he₁⟩
  · exact Or.inl herr
  rcases evaluate_tm_assert s _ _ _ s' res x
      ⟨he₁, Aux.M16PartM.kernelConst, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨hx, he₂⟩
  · exact Or.inl herr
  rcases evaluate_tm_assert s _ _ _ s' res y
      ⟨he₂, Aux.M16PartM.kernelConst, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨hy, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨x, y, hxy, hx, hy⟩

/- HOL4: do_opapp [call_frees_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  TERM_TYPE_HEAD v -/
theorem call_frees_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [call_frees_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        TERM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [call_frees_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_tm_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartM.kernelConst, by dsimp only; exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_opapp [Kernel_print_thm_v; v] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  THM_TYPE_HEAD v -/
theorem Kernel_print_thm_v_head {α : Type} (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_opapp [Kernel_print_thm_v, v] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        THM_TYPE_HEAD v := by
  rintro ⟨ha, he⟩
  simp only [Kernel_print_thm_v, do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_thm s _ _ _ _ _ s' res v
      ⟨he, Aux.M16PartM.kernelSequent, by dsimp only; exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨_, _, h, _⟩
  · exact Or.inl herr
  · exact Or.inr h

/- HOL4: do_partial_app compute_add_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  LIST_TYPE_HEAD THM_TYPE_HEAD v ∧ TERM_TYPE_HEAD w -/
theorem compute_add_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app compute_add_v v = some g ∧ do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        LIST_TYPE_HEAD THM_TYPE_HEAD v ∧ TERM_TYPE_HEAD w := by
  rintro ⟨hp, ha, he⟩
  simp only [compute_add_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_thm_list_assert s _ _ _ s' res v
      ⟨he, Aux.M16PartM.computeSequent, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h₁, he₁⟩
  · exact Or.inl herr
  rcases evaluate_tm_assert s _ _ _ s' res w
      ⟨he₁, Aux.M16PartM.computeConst, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨h₂, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨h₁, h₂⟩

/- HOL4: do_partial_app compute_v v = SOME g ∧ do_opapp [g; w] = SOME (env,exp) ∧ evaluate s env [exp] = (s',res) ⇒
  (∃k. s' = s with clock := k ∧
       (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
  PAIR_TYPE_HEAD (LIST_TYPE_HEAD THM_TYPE_HEAD) (LIST_TYPE_HEAD THM_TYPE_HEAD) v ∧ TERM_TYPE_HEAD w -/
theorem compute_v_head {α : Type} (v : semanticPrimitives.v) (g : semanticPrimitives.v) (w : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (exp : ast.exp) (s : state α) (s' : state α) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    do_partial_app compute_v v = some g ∧ do_opapp [g, w] = some (env, exp) ∧ evaluate s env [exp] = (s', res) →
      (∃ k,
          s' = { s with clock := k } ∧
            (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨ res = Rerr (Rabort Rtimeout_error))) ∨
        PAIR_TYPE_HEAD (LIST_TYPE_HEAD THM_TYPE_HEAD) (LIST_TYPE_HEAD THM_TYPE_HEAD) v ∧ TERM_TYPE_HEAD w := by
  rintro ⟨hp, ha, he⟩
  simp only [compute_v, do_partial_app, Option.some.injEq] at hp
  subst g
  simp only [do_opapp, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases evaluate_mat_pair s _ _ _ _ _ s' res v
      ⟨he, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨x, y, hxy, he₁⟩
  · exact Or.inl herr
  rcases evaluate_thm_list_assert s _ _ _ s' res x
      ⟨he₁, Aux.M16PartM.computeSequent, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨hx, he₂⟩
  · exact Or.inl herr
  rcases evaluate_thm_list_assert s _ _ _ s' res y
      ⟨he₂, Aux.M16PartM.computeSequent, by
        dsimp only
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨hy, he₃⟩
  · exact Or.inl herr
  rcases evaluate_tm_assert s _ _ _ s' res w
      ⟨he₃, Aux.M16PartM.computeConst, by
        dsimp only
        repeat (apply Aux.M16PartM.skipBind; decide)
        exact Aux.M16PartM.lookupBind⟩ with
    herr | ⟨hw, _⟩
  · exact Or.inl herr
  exact Or.inr ⟨⟨x, y, hxy, hx, hy⟩, hw⟩

/- HOL4: Conv opt vs ∉ kernel_funs -/
theorem Conv_NOT_IN_kernel_funs (opt : Option stamp) (vs : List v) : ¬IN (Conv opt vs) kernel_funs := by
  intro h
  have hf : Aux.M16PartM.functions kernel_funs := by
    unfold kernel_funs
    repeat (apply Aux.M16PartM.insertFun; exact True.intro)
    exact Aux.M16PartM.emptyFun
  exact hf _ h

/- HOL4: ¬TERM_TYPE tm (Conv (SOME (TypeStamp nm list_type_num pos)) vs) -/
theorem list_not_TERM_TYPE (tm : term) (nm : mlstring) (pos : Nat) (vs : List v) :
    ¬TERM_TYPE tm (Conv (some (TypeStamp nm list_type_num pos)) vs) := by
  cases tm <;> simp [TERM_TYPE, list_type_num]

/- HOL4: ¬THM_TYPE th (Conv (SOME (TypeStamp nm list_type_num pos)) vs) -/
theorem list_not_THM_TYPE (th : thm) (nm : mlstring) (pos : Nat) (vs : List v) :
    ¬THM_TYPE th (Conv (some (TypeStamp nm list_type_num pos)) vs) := by
  cases th <;> simp [THM_TYPE, list_type_num]

/- HOL4: list_type_num ∉ kernel_types -/
theorem list_type_NOTIN_kernel_types : ¬IN list_type_num kernel_types := by
  simp [IN, kernel_types, INSERT, EMPTY, list_type_num]

/- HOL4: bool_type_num ∉ kernel_types -/
theorem bool_type_NOTIN_kernel_types : ¬IN bool_type_num kernel_types := by
  simp [IN, kernel_types, INSERT, EMPTY, bool_type_num]

/- HOL4: ¬TYPE_TYPE ty (Vectorv vs) -/
theorem TYPE_TYPE_Vectorv (ty : type) (vs : List v) : ¬TYPE_TYPE ty (Vectorv vs) := by
  cases ty <;> simp [TYPE_TYPE, ml_hol_kernel_funsProg.TYPE_v]

/- HOL4: ¬TERM_TYPE tm (Vectorv vs) -/
theorem TERM_TYPE_Vectorv (tm : term) (vs : List v) : ¬TERM_TYPE tm (Vectorv vs) := by
  cases tm <;> simp [TERM_TYPE]

/- HOL4: ¬THM_TYPE th (Vectorv vs) -/
theorem THM_TYPE_Vectorv (th : thm) (vs : List v) : ¬THM_TYPE th (Vectorv vs) := by
  cases th <;> simp [THM_TYPE]

/- HOL4: ¬inferred ctxt (Vectorv vs) -/
theorem inferred_Vectorv (ctxt : List update) (vs : List v) : ¬inferred ctxt (Vectorv vs) := by
  intro h
  cases h with
  | rule1 _ hm =>
    have hf : Aux.M16PartM.functions kernel_funs := by
      unfold kernel_funs
      repeat (apply Aux.M16PartM.insertFun; exact True.intro)
      exact Aux.M16PartM.emptyFun
    exact hf _ hm
  | rule2 _ _ ht => obtain ⟨_, _, _, he⟩ := Aux.M16PartM.typeStamp ht.2; cases he
  | rule3 _ _ ht => obtain ⟨_, _, _, he⟩ := Aux.M16PartM.termStamp ht.2; cases he
  | rule4 _ _ ht => obtain ⟨_, _, _, he⟩ := Aux.M16PartM.thmStamp ht.2; cases he

/- HOL4: inferred ctxt (Conv (SOME stamp) vs) ⇒ ∃tag m pos. stamp = TypeStamp tag m pos ∧ m ∈ kernel_types -/
theorem inferred_Conv (ctxt : List update) (stamp : semanticPrimitives.stamp) (vs : List v) :
    inferred ctxt (Conv (some stamp) vs) → ∃ tag m pos, stamp = TypeStamp tag m pos ∧ IN m kernel_types := by
  intro h
  cases h with
  | rule1 _ hm => exact (Conv_NOT_IN_kernel_funs _ _ hm).elim
  | rule2 _ _ ht =>
    obtain ⟨tag, pos, _, he⟩ := Aux.M16PartM.typeStamp ht.2
    cases he
    exact ⟨tag, 41, pos, rfl, Or.inl rfl⟩
  | rule3 _ _ ht =>
    obtain ⟨tag, pos, _, he⟩ := Aux.M16PartM.termStamp ht.2
    cases he
    exact ⟨tag, 42, pos, rfl, Or.inr (Or.inl rfl)⟩
  | rule4 _ _ ht =>
    obtain ⟨tag, pos, _, he⟩ := Aux.M16PartM.thmStamp ht.2
    cases he
    exact ⟨tag, 43, pos, rfl, Or.inr (Or.inr (Or.inl rfl))⟩

/- HOL4: ¬inferred ctxt (Conv NONE vs) -/
theorem inferred_Conv_NONE (ctxt : List update) (vs : List v) : ¬inferred ctxt (Conv none vs) := by
  intro h
  cases h with
  | rule1 _ hm => exact Conv_NOT_IN_kernel_funs _ _ hm
  | rule2 _ _ ht => obtain ⟨_, _, _, he⟩ := Aux.M16PartM.typeStamp ht.2; cases he
  | rule3 _ _ ht => obtain ⟨_, _, _, he⟩ := Aux.M16PartM.termStamp ht.2; cases he
  | rule4 _ _ ht => obtain ⟨_, _, _, he⟩ := Aux.M16PartM.thmStamp ht.2; cases he

/- HOL4: ¬inferred ctxt (Loc b loc) -/
theorem inferred_Loc (ctxt : List update) (b : Prop) (loc : Nat) : ¬inferred ctxt (Loc b loc) := by
  intro h
  cases h with
  | rule1 _ hm =>
    have hf : Aux.M16PartM.functions kernel_funs := by
      unfold kernel_funs
      repeat (apply Aux.M16PartM.insertFun; exact True.intro)
      exact Aux.M16PartM.emptyFun
    exact hf _ hm
  | rule2 _ _ ht => obtain ⟨_, _, _, he⟩ := Aux.M16PartM.typeStamp ht.2; cases he
  | rule3 _ _ ht => obtain ⟨_, _, _, he⟩ := Aux.M16PartM.termStamp ht.2; cases he
  | rule4 _ _ ht => obtain ⟨_, _, _, he⟩ := Aux.M16PartM.thmStamp ht.2; cases he

/- HOL4: ¬inferred ctxt1 (Env env id) -/
theorem inferred_Env (ctxt1 : List update) (env : sem_env v) (id : Nat × Nat) : ¬inferred ctxt1 (Env env id) := by
  intro h
  cases h with
  | rule1 _ hm =>
    have hf : Aux.M16PartM.functions kernel_funs := by
      unfold kernel_funs
      repeat (apply Aux.M16PartM.insertFun; exact True.intro)
      exact Aux.M16PartM.emptyFun
    exact hf _ hm
  | rule2 _ _ ht => obtain ⟨_, _, _, he⟩ := Aux.M16PartM.typeStamp ht.2; cases he
  | rule3 _ _ ht => obtain ⟨_, _, _, he⟩ := Aux.M16PartM.termStamp ht.2; cases he
  | rule4 _ _ ht => obtain ⟨_, _, _, he⟩ := Aux.M16PartM.thmStamp ht.2; cases he

end candle_kernel_vals
