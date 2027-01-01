import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg3
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_cakeProg
open HOL
open AstProg (DEC_TYPE EXP_TYPE LIT_TYPE)
open MapProg (FMAP_TYPE)
open ast (Andalso App Arith BoolT CharT Compare Con Equality Explode FromTo Fun Ident Implode IntLit IntT Leq Let ListAppend Log Lt Mat Opapp Orelse Pcon Pvar StrLit StrT Strcat Strlen Strsub Test arith dec lop op opb prim_type test)
open backend_common (bind_tag orphan_trace tra)
open explorerProg (BACKEND_COMMON_TRA_TYPE FLATLANG_EXP_TYPE)
open flatLang (bool_id)
open from_flatProg (from_flatProg_env_54)
open from_labProg (NAMESPACE_NAMESPACE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open ml_hol_kernel_funsProg (init_axioms_v init_context_v init_term_constants_v init_type_constants_v)
open ml_prog (eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (BOOL LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE build_state no_change_refs)
open mlstring (fast_compare implode mlstring)
open pattern_common (EmptyPos Pos position)
open pattern_exh (RefC TagC TupC ctor)
open pattern_semantics (Any Conj Cons Disj Fail Leaf LitEq PosTest Ref TagLenEq TypeFail dGuard dTest dTree)
open repl_moduleProg (Repl_init_readNextString_v count_init_val errorMessage_init_val freq_init_val isEOF_init_val)
open semanticPrimitives (Closure Conv ExnStamp Litv Recclosure Refv TypeStamp W8array sem_env stamp state store_v v)
open source_dce (Names empty_names long_names)
open source_eval_init (eval_body eval_fail init_body prelude)
open source_lift_consts (KeepValue Lift LiftFunctions LiftValues lift_mode lift_tree str_empty)
open source_to_flat (alloc_env_ref environment environment_generation_store om_tra str_sep)
open std_prelude (OPTION_TYPE)

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
/- HOL4: source_lift_consts_annotate_exp_v =
  Recclosure (merge_env from_cakeProg_env_109 (merge_env from_flatProg_env_54 init_env))
    [(«source_lift_consts_annotate_exp»,«v142»,
      Fun «v143»
        (Mat (Var (Short «v143»))
           [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v6»],
             Let (SOME «v5»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v6»)])
               (Mat (Var (Short «v5»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «Raise»))) [Var (Short «v6»)]; Var (Short «v1»);
                              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                              Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]];
                           Con NONE [Var (Short «v2»); Var (Short «v1»)]])])]));
            (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v19»; Pvar «v18»],
             Let (SOME «v17»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v19»)])
               (Mat (Var (Short «v17»))
                  [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                    Mat (Var (Short «v15»))
                      [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                        Let (SOME «v12»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_pes»); Var (Short «v142»)];
                              Var (Short «v18»)])
                          (Mat (Var (Short «v12»))
                             [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                               Mat (Var (Short «v10»))
                                 [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                   Let (SOME «v7»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v13»)];
                                         Var (Short «v8»)])
                                     (Con NONE
                                        [Con (SOME (Short «Lift»))
                                           [Con (SOME (Long «Ast» (Short «Handle»)))
                                              [Var (Short «v19»); Var (Short «v18»)]; Var (Short «v7»);
                                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                            Con (SOME (Short «::»)) [Var (Short «v16»); Var (Short «v11»)]];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v14»)]; Var (Short «v9»)];
                                            Var (Short «v7»)]]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v20»],
             Con NONE
               [Con (SOME (Short «Lift»))
                  [Con (SOME (Long «Ast» (Short «Lit»))) [Var (Short «v20»)];
                   Var (Short «source_lift_consts_str_empty»);
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []];
                Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v27»; Pvar «v26»],
             Let (SOME «v25»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exps»); Var (Short «v142»)]; Var (Short «v26»)])
               (Mat (Var (Short «v25»))
                  [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                    Mat (Var (Short «v23»))
                      [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «Con»))) [Var (Short «v27»); Var (Short «v26»)];
                              Var (Short «v21»);
                              App Opapp
                                [App Opapp
                                   [Var (Long «List» (Short «all»)); Var (Short «source_lift_consts_tree_value»)];
                                 Var (Short «v24»)]; Var (Short «v24»)];
                           Con NONE [Var (Short «v22»); Var (Short «v21»)]])])]));
            (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v36»],
             Let (SOME «v32»)
               (Mat (Var (Short «v36»))
                  [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v33»],
                    App Opapp
                      [App Opapp [Var (Short «fupdate»); Var (Short «source_lift_consts_str_empty»)];
                       Con NONE [Var (Short «v33»); Con NONE []]]);
                   (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v35»; Pvar «v34»],
                    Var (Short «source_lift_consts_str_empty»))])
               (Let (SOME «v28»)
                  (Mat (Var (Short «v36»))
                     [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v29»],
                       App Opapp [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v29»)]; Lit (IntLit 0)]);
                      (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v31»; Pvar «v30»],Lit (IntLit 0))])
                  (Con NONE
                     [Con (SOME (Short «Lift»))
                        [Con (SOME (Long «Ast» (Short «Ident»))) [Var (Short «v36»)]; Var (Short «v32»);
                         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []];
                      Con NONE [Var (Short «v28»); Var (Short «v32»)]])));
            (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v44»; Pvar «v43»],
             Let (SOME «v42»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v43»)])
               (Mat (Var (Short «v42»))
                  [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                    Mat (Var (Short «v40»))
                      [(Pcon NONE [Pvar «v39»; Pvar «v38»],
                        Let (SOME «v37»)
                          (App Opapp
                             [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v38»)]; Var (Short «v44»)])
                          (Con NONE
                             [Con (SOME (Short «Lift»))
                                [Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v44»); Var (Short «v43»)];
                                 Var (Short «v37»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                 Con (SOME (Short «::»)) [Var (Short «v41»); Con (SOME (Short «[]»)) []]];
                              Con NONE
                                [App Opapp
                                   [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v44»)];
                                    Var (Short «v39»)]; Var (Short «v37»)]]))])]));
            (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v51»; Pvar «v50»],
             Let (SOME «v49»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exps»); Var (Short «v142»)]; Var (Short «v50»)])
               (Mat (Var (Short «v49»))
                  [(Pcon NONE [Pvar «v48»; Pvar «v47»],
                    Mat (Var (Short «v47»))
                      [(Pcon NONE [Pvar «v46»; Pvar «v45»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «App»))) [Var (Short «v51»); Var (Short «v50»)];
                              Var (Short «v45»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                              Var (Short «v48»)]; Con NONE [Var (Short «v46»); Var (Short «v45»)]])])]));
            (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v65»; Pvar «v64»; Pvar «v63»],
             Let (SOME «v62»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v64»)])
               (Mat (Var (Short «v62»))
                  [(Pcon NONE [Pvar «v61»; Pvar «v60»],
                    Mat (Var (Short «v60»))
                      [(Pcon NONE [Pvar «v59»; Pvar «v58»],
                        Let (SOME «v57»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                              Var (Short «v63»)])
                          (Mat (Var (Short «v57»))
                             [(Pcon NONE [Pvar «v56»; Pvar «v55»],
                               Mat (Var (Short «v55»))
                                 [(Pcon NONE [Pvar «v54»; Pvar «v53»],
                                   Let (SOME «v52»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v58»)];
                                         Var (Short «v53»)])
                                     (Con NONE
                                        [Con (SOME (Short «Lift»))
                                           [Con (SOME (Long «Ast» (Short «Log»)))
                                              [Var (Short «v65»); Var (Short «v64»); Var (Short «v63»)];
                                            Var (Short «v52»);
                                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                            Con (SOME (Short «::»))
                                              [Var (Short «v61»);
                                               Con (SOME (Short «::»)) [Var (Short «v56»); Con (SOME (Short «[]»)) []]]];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v59»)]; Var (Short «v54»)];
                                            Var (Short «v52»)]]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v84»; Pvar «v83»; Pvar «v82»],
             Let (SOME «v81»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v84»)])
               (Mat (Var (Short «v81»))
                  [(Pcon NONE [Pvar «v80»; Pvar «v79»],
                    Mat (Var (Short «v79»))
                      [(Pcon NONE [Pvar «v78»; Pvar «v77»],
                        Let (SOME «v76»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                              Var (Short «v83»)])
                          (Mat (Var (Short «v76»))
                             [(Pcon NONE [Pvar «v75»; Pvar «v74»],
                               Mat (Var (Short «v74»))
                                 [(Pcon NONE [Pvar «v73»; Pvar «v72»],
                                   Let (SOME «v71»)
                                     (App Opapp
                                        [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                                         Var (Short «v82»)])
                                     (Mat (Var (Short «v71»))
                                        [(Pcon NONE [Pvar «v70»; Pvar «v69»],
                                          Mat (Var (Short «v69»))
                                            [(Pcon NONE [Pvar «v68»; Pvar «v67»],
                                              Let (SOME «v66»)
                                                (App Opapp
                                                   [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v77»)];
                                                    App Opapp
                                                      [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v72»)];
                                                       Var (Short «v67»)]])
                                                (Con NONE
                                                   [Con (SOME (Short «Lift»))
                                                      [Con (SOME (Long «Ast» (Short «If»)))
                                                         [Var (Short «v84»); Var (Short «v83»); Var (Short «v82»)];
                                                       Var (Short «v66»);
                                                       App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                       Con (SOME (Short «::»))
                                                         [Var (Short «v80»);
                                                          Con (SOME (Short «::»))
                                                            [Var (Short «v75»);
                                                             Con (SOME (Short «::»))
                                                               [Var (Short «v70»); Con (SOME (Short «[]»)) []]]]];
                                                    Con NONE
                                                      [App Opapp
                                                         [App Opapp [Var (Short «max»); Var (Short «v78»)];
                                                          App Opapp
                                                            [App Opapp [Var (Short «max»); Var (Short «v73»)];
                                                             Var (Short «v68»)]]; Var (Short «v66»)]]))])]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v97»; Pvar «v96»],
             Let (SOME «v95»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v97»)])
               (Mat (Var (Short «v95»))
                  [(Pcon NONE [Pvar «v94»; Pvar «v93»],
                    Mat (Var (Short «v93»))
                      [(Pcon NONE [Pvar «v92»; Pvar «v91»],
                        Let (SOME «v90»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_pes»); Var (Short «v142»)];
                              Var (Short «v96»)])
                          (Mat (Var (Short «v90»))
                             [(Pcon NONE [Pvar «v89»; Pvar «v88»],
                               Mat (Var (Short «v88»))
                                 [(Pcon NONE [Pvar «v87»; Pvar «v86»],
                                   Let (SOME «v85»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v91»)];
                                         Var (Short «v86»)])
                                     (Con NONE
                                        [Con (SOME (Short «Lift»))
                                           [Con (SOME (Long «Ast» (Short «Mat»))) [Var (Short «v97»); Var (Short «v96»)];
                                            Var (Short «v85»);
                                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                            Con (SOME (Short «::»)) [Var (Short «v94»); Var (Short «v89»)]];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v92»)]; Var (Short «v87»)];
                                            Var (Short «v85»)]]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v114»; Pvar «v113»; Pvar «v112»],
             Let (SOME «v111»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v113»)])
               (Mat (Var (Short «v111»))
                  [(Pcon NONE [Pvar «v110»; Pvar «v109»],
                    Mat (Var (Short «v109»))
                      [(Pcon NONE [Pvar «v108»; Pvar «v107»],
                        Let (SOME «v106»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                              Var (Short «v112»)])
                          (Mat (Var (Short «v106»))
                             [(Pcon NONE [Pvar «v105»; Pvar «v104»],
                               Mat (Var (Short «v104»))
                                 [(Pcon NONE [Pvar «v103»; Pvar «v102»],
                                   Let (SOME «v100»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v107»)];
                                         Mat (Var (Short «v114»))
                                           [(Pcon (SOME (Short «None»)) [],Var (Short «v102»));
                                            (Pcon (SOME (Short «Some»)) [Pvar «v101»],
                                             App Opapp
                                               [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v102»)];
                                                Var (Short «v101»)])]])
                                     (Let (SOME «v98»)
                                        (Mat (Var (Short «v114»))
                                           [(Pcon (SOME (Short «None»)) [],
                                             App Opapp
                                               [App Opapp [Var (Short «max»); Var (Short «v108»)]; Var (Short «v103»)]);
                                            (Pcon (SOME (Short «Some»)) [Pvar «v99»],
                                             App Opapp
                                               [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v99»)];
                                                App Opapp
                                                  [App Opapp [Var (Short «max»); Var (Short «v108»)];
                                                   Var (Short «v103»)]])])
                                        (Con NONE
                                           [Con (SOME (Short «Lift»))
                                              [Con (SOME (Long «Ast» (Short «Let»)))
                                                 [Var (Short «v114»); Var (Short «v113»); Var (Short «v112»)];
                                               Var (Short «v100»);
                                               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                               Con (SOME (Short «::»))
                                                 [Var (Short «v110»);
                                                  Con (SOME (Short «::»))
                                                    [Var (Short «v105»); Con (SOME (Short «[]»)) []]]];
                                            Con NONE [Var (Short «v98»); Var (Short «v100»)]])))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v128»; Pvar «v127»],
             Let (SOME «v126»)
               (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v128»)])
               (Let (SOME «v125»)
                  (App Opapp
                     [App Opapp [Var (Short «source_lift_consts_annotate_funs»); Var (Short «v142»)];
                      Var (Short «v128»)])
                  (Mat (Var (Short «v125»))
                     [(Pcon NONE [Pvar «v124»; Pvar «v123»],
                       Mat (Var (Short «v123»))
                         [(Pcon NONE [Pvar «v122»; Pvar «v121»],
                           Let (SOME «v120»)
                             (App Opapp
                                [App Opapp [Var (Short «source_lift_consts_delete_all»); Var (Short «v126»)];
                                 Var (Short «v121»)])
                             (Let (SOME «v119»)
                                (App Opapp
                                   [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                                    Var (Short «v127»)])
                                (Mat (Var (Short «v119»))
                                   [(Pcon NONE [Pvar «v118»; Pvar «v117»],
                                     Mat (Var (Short «v117»))
                                       [(Pcon NONE [Pvar «v116»; Pvar «v115»],
                                         Con NONE
                                           [Con (SOME (Short «Lift»))
                                              [Con (SOME (Long «Ast» (Short «Letrec»)))
                                                 [Var (Short «v128»); Var (Short «v127»)]; Var (Short «v120»);
                                               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                               Con (SOME (Short «::»)) [Var (Short «v118»); Var (Short «v124»)]];
                                            Con NONE
                                              [App Opapp
                                                 [App Opapp
                                                    [Var (Short «source_lift_consts_bump_all»); Var (Short «v126»)];
                                                  App Opapp
                                                    [App Opapp [Var (Short «max»); Var (Short «v122»)];
                                                     Var (Short «v116»)]];
                                               App Opapp
                                                 [App Opapp
                                                    [Var (Short «source_lift_consts_delete_all»); Var (Short «v126»)];
                                                  App Opapp
                                                    [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v115»)];
                                                     Var (Short «v121»)]]]])])])))])])));
            (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v130»; Pvar «v129»],
             App Opapp
               [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v130»)]);
            (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v132»; Pvar «v131»],
             App Opapp
               [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v132»)]);
            (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v134»; Pvar «v133»],
             Con NONE
               [Con (SOME (Short «Lift»))
                  [Con (SOME (Long «Ast» (Short «Open»))) [Var (Short «v134»); Var (Short «v133»)];
                   Var (Short «source_lift_consts_str_empty»);
                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []];
                Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v141»; Pvar «v140»],
             Let (SOME «v139»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v141»)])
               (Mat (Var (Short «v139»))
                  [(Pcon NONE [Pvar «v138»; Pvar «v137»],
                    Mat (Var (Short «v137»))
                      [(Pcon NONE [Pvar «v136»; Pvar «v135»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «Assert»))) [Var (Short «v141»); Var (Short «v140»)];
                              Var (Short «v135»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                              Con (SOME (Short «::»)) [Var (Short «v138»); Con (SOME (Short «[]»)) []]];
                           Con NONE [Var (Short «v136»); Var (Short «v135»)]])])]))]));
     («source_lift_consts_annotate_exps»,«v13»,
      Fun «v14»
        (Mat (Var (Short «v14»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Con (SOME (Short «[]»)) []; Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
             Let (SOME «v10»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v13»)]; Var (Short «v12»)])
               (Mat (Var (Short «v10»))
                  [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                    Mat (Var (Short «v8»))
                      [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                        If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v11»)])
                          (Con NONE
                             [Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []];
                              Con NONE [Var (Short «v7»); Var (Short «v6»)]])
                          (Let (SOME «v5»)
                             (App Opapp
                                [App Opapp [Var (Short «source_lift_consts_annotate_exps»); Var (Short «v13»)];
                                 Var (Short «v11»)])
                             (Mat (Var (Short «v5»))
                                [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                  Mat (Var (Short «v3»))
                                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                      Con NONE
                                        [Con (SOME (Short «::»)) [Var (Short «v9»); Var (Short «v4»)];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v7»)]; Var (Short «v2»)];
                                            App Opapp
                                              [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v6»)];
                                               Var (Short «v1»)]]])])])))])]))]));
     («source_lift_consts_annotate_pes»,«v16»,
      Fun «v17»
        (Mat (Var (Short «v17»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Con (SOME (Short «[]»)) []; Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
             Mat (Var (Short «v15»))
               [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                 Let (SOME «v11»)
                   (App Opapp
                      [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v16»)]; Var (Short «v12»)])
                   (Mat (Var (Short «v11»))
                      [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                        Mat (Var (Short «v9»))
                          [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                            Let (SOME «v6»)
                              (App Opapp
                                 [App Opapp
                                    [Var (Short «source_lift_consts_delete_all»);
                                     App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v13»)]]; Var (Short «v7»)])
                              (Let (SOME «v5»)
                                 (App Opapp
                                    [App Opapp [Var (Short «source_lift_consts_annotate_pes»); Var (Short «v16»)];
                                     Var (Short «v14»)])
                                 (Mat (Var (Short «v5»))
                                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                      Mat (Var (Short «v3»))
                                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                          Con NONE
                                            [Con (SOME (Short «::»)) [Var (Short «v10»); Var (Short «v4»)];
                                             Con NONE
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Short «max»);
                                                      App Opapp
                                                        [App Opapp
                                                           [Var (Short «source_lift_consts_bump_pat»); Var (Short «v8»)];
                                                         Var (Short «v13»)]]; Var (Short «v2»)];
                                                App Opapp
                                                  [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v6»)];
                                                   Var (Short «v1»)]]])])])))])]))])]));
     («source_lift_consts_annotate_funs»,«v18»,
      Fun «v19»
        (Mat (Var (Short «v19»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Con (SOME (Short «[]»)) []; Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],
             Mat (Var (Short «v17»))
               [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                 Mat (Var (Short «v14»))
                   [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                     Let (SOME «v11»)
                       (App Opapp
                          [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v18»)];
                           Var (Short «v12»)])
                       (Mat (Var (Short «v11»))
                          [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                            Mat (Var (Short «v9»))
                              [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                Let (SOME «v6»)
                                  (App Opapp
                                     [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v7»)];
                                      Var (Short «v13»)])
                                  (Let (SOME «v5»)
                                     (App Opapp
                                        [App Opapp [Var (Short «source_lift_consts_annotate_funs»); Var (Short «v18»)];
                                         Var (Short «v16»)])
                                     (Mat (Var (Short «v5»))
                                        [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                          Mat (Var (Short «v3»))
                                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                              Con NONE
                                                [Con (SOME (Short «::»)) [Var (Short «v10»); Var (Short «v4»)];
                                                 Con NONE
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Short «max»);
                                                          App Opapp
                                                            [App Opapp
                                                               [Var (Short «source_lift_consts_bump»);
                                                                Var (Short «v15»)];
                                                             App Opapp
                                                               [App Opapp
                                                                  [Var (Short «source_lift_consts_bump»);
                                                                   Var (Short «v13»)]; Var (Short «v8»)]]];
                                                       Var (Short «v2»)];
                                                    App Opapp
                                                      [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v6»)];
                                                       Var (Short «v1»)]]])])])))])]))])])]))]
    «source_lift_consts_annotate_exp» -/
def source_lift_consts_annotate_exp_v : v :=
  Recclosure (merge_env from_cakeProg_env_109 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_annotate_exp"), implode (lit "v142"),
        Fun (implode (lit "v143"))
          (Mat (Ident («namespace».Short (implode (lit "v143"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                  [Pvar (implode (lit "v6"))],
                Let (some (implode (lit "v5")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Raise")))))
                                        [Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v1"))),
                                      App (Test (Compare Lt) IntT)
                                        [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]])])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                  [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                Let (some (implode (lit "v17")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v19")))])
                  (Mat (Ident («namespace».Short (implode (lit "v17"))))
                    [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                        Mat (Ident («namespace».Short (implode (lit "v15"))))
                          [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                              Let (some (implode (lit "v12")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_pes"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v18")))])
                                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                                  [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                      Mat (Ident («namespace».Short (implode (lit "v10"))))
                                        [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                            Let (some (implode (lit "v7")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                  Ident («namespace».Short (implode (lit "v8")))])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Handle")))))
                                                        [Ident («namespace».Short (implode (lit "v19"))),
                                                          Ident («namespace».Short (implode (lit "v18")))],
                                                      Ident («namespace».Short (implode (lit "v7"))),
                                                      App (Test (Compare Lt) IntT)
                                                        [ast.Lit (IntLit (int_of_num 0)),
                                                          ast.Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v16"))),
                                                          Ident («namespace».Short (implode (lit "v11")))]],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v14")))],
                                                          Ident («namespace».Short (implode (lit "v9")))],
                                                      Ident («namespace».Short (implode (lit "v7")))]]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                  [Pvar (implode (lit "v20"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Lift"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                          [Ident («namespace».Short (implode (lit "v20")))],
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty"))),
                        App (Test (Compare Leq) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                Let (some (implode (lit "v25")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exps"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v26")))])
                  (Mat (Ident («namespace».Short (implode (lit "v25"))))
                    [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                        Mat (Ident («namespace».Short (implode (lit "v23"))))
                          [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Con")))))
                                        [Ident («namespace».Short (implode (lit "v27"))),
                                          Ident («namespace».Short (implode (lit "v26")))],
                                      Ident («namespace».Short (implode (lit "v21"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "all")))),
                                              Ident
                                                («namespace».Short (implode (lit "source_lift_consts_tree_value")))],
                                          Ident («namespace».Short (implode (lit "v24")))],
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v22"))),
                                      Ident («namespace».Short (implode (lit "v21")))]])])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [Pvar (implode (lit "v36"))],
                Let (some (implode (lit "v32")))
                  (Mat (Ident («namespace».Short (implode (lit "v36"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Pvar (implode (lit "v33"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "fupdate"))),
                                Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))],
                            Con none [Ident («namespace».Short (implode (lit "v33"))), Con none []]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                          [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty"))))])
                  (Let (some (implode (lit "v28")))
                    (Mat (Ident («namespace».Short (implode (lit "v36"))))
                      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                            [Pvar (implode (lit "v29"))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_lift_consts_bump"))),
                                  Ident («namespace».Short (implode (lit "v29")))],
                              ast.Lit (IntLit (int_of_num 0))]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                            [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                          ast.Lit (IntLit (int_of_num 0)))])
                    (Con none
                      [Con (some («namespace».Short (implode (lit "Lift"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Ident («namespace».Short (implode (lit "v36")))],
                            Ident («namespace».Short (implode (lit "v32"))),
                            App (Test (Compare Lt) IntT)
                              [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con none
                          [Ident («namespace».Short (implode (lit "v28"))),
                            Ident («namespace».Short (implode (lit "v32")))]]))),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                Let (some (implode (lit "v42")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v43")))])
                  (Mat (Ident («namespace».Short (implode (lit "v42"))))
                    [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                        Mat (Ident («namespace».Short (implode (lit "v40"))))
                          [(Pcon none [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                              Let (some (implode (lit "v37")))
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Map"))
                                            («namespace».Short (implode (lit "delete")))),
                                        Ident («namespace».Short (implode (lit "v38")))],
                                    Ident («namespace».Short (implode (lit "v44")))])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "Lift"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Fun")))))
                                          [Ident («namespace».Short (implode (lit "v44"))),
                                            Ident («namespace».Short (implode (lit "v43")))],
                                        Ident («namespace».Short (implode (lit "v37"))),
                                        App (Test (Compare Leq) IntT)
                                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v41"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con none
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_lift_consts_bump"))),
                                                Ident («namespace».Short (implode (lit "v44")))],
                                            Ident («namespace».Short (implode (lit "v39")))],
                                        Ident («namespace».Short (implode (lit "v37")))]]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                Let (some (implode (lit "v49")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exps"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v50")))])
                  (Mat (Ident («namespace».Short (implode (lit "v49"))))
                    [(Pcon none [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                        Mat (Ident («namespace».Short (implode (lit "v47"))))
                          [(Pcon none [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "App")))))
                                        [Ident («namespace».Short (implode (lit "v51"))),
                                          Ident («namespace».Short (implode (lit "v50")))],
                                      Ident («namespace».Short (implode (lit "v45"))),
                                      App (Test (Compare Lt) IntT)
                                        [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "v48")))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v46"))),
                                      Ident («namespace».Short (implode (lit "v45")))]])])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                  [Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                Let (some (implode (lit "v62")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v64")))])
                  (Mat (Ident («namespace».Short (implode (lit "v62"))))
                    [(Pcon none [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                        Mat (Ident («namespace».Short (implode (lit "v60"))))
                          [(Pcon none [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                              Let (some (implode (lit "v57")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v63")))])
                                (Mat (Ident («namespace».Short (implode (lit "v57"))))
                                  [(Pcon none [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                                      Mat (Ident («namespace».Short (implode (lit "v55"))))
                                        [(Pcon none [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                            Let (some (implode (lit "v52")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v58")))],
                                                  Ident («namespace».Short (implode (lit "v53")))])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Log")))))
                                                        [Ident («namespace».Short (implode (lit "v65"))),
                                                          Ident («namespace».Short (implode (lit "v64"))),
                                                          Ident («namespace».Short (implode (lit "v63")))],
                                                      Ident («namespace».Short (implode (lit "v52"))),
                                                      App (Test (Compare Lt) IntT)
                                                        [ast.Lit (IntLit (int_of_num 0)),
                                                          ast.Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v61"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v56"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v59")))],
                                                          Ident («namespace».Short (implode (lit "v54")))],
                                                      Ident («namespace».Short (implode (lit "v52")))]]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                  [Pvar (implode (lit "v84")), Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                Let (some (implode (lit "v81")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v84")))])
                  (Mat (Ident («namespace».Short (implode (lit "v81"))))
                    [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                        Mat (Ident («namespace».Short (implode (lit "v79"))))
                          [(Pcon none [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                              Let (some (implode (lit "v76")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v83")))])
                                (Mat (Ident («namespace».Short (implode (lit "v76"))))
                                  [(Pcon none [Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                                      Mat (Ident («namespace».Short (implode (lit "v74"))))
                                        [(Pcon none [Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                                            Let (some (implode (lit "v71")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_annotate_exp"))),
                                                      Ident («namespace».Short (implode (lit "v142")))],
                                                  Ident («namespace».Short (implode (lit "v82")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v71"))))
                                                [(Pcon none [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v69"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                                                          Let (some (implode (lit "v66")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "Map"))
                                                                        («namespace».Short (implode (lit "union")))),
                                                                    Ident («namespace».Short (implode (lit "v77")))],
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "Map"))
                                                                            («namespace».Short
                                                                              (implode (lit "union")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v72")))],
                                                                    Ident («namespace».Short (implode (lit "v67")))]])
                                                            (Con none
                                                              [Con (some («namespace».Short (implode (lit "Lift"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "If")))))
                                                                      [Ident («namespace».Short (implode (lit "v84"))),
                                                                        Ident («namespace».Short (implode (lit "v83"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v82")))],
                                                                    Ident («namespace».Short (implode (lit "v66"))),
                                                                    App (Test (Compare Lt) IntT)
                                                                      [ast.Lit (IntLit (int_of_num 0)),
                                                                        ast.Lit (IntLit (int_of_num 0))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v80"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v75"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v70"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]]],
                                                                Con none
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "max"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v78")))],
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "max"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v73")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v68")))]],
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "v66")))]]))])]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Pvar (implode (lit "v97")), Pvar (implode (lit "v96"))],
                Let (some (implode (lit "v95")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v97")))])
                  (Mat (Ident («namespace».Short (implode (lit "v95"))))
                    [(Pcon none [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                        Mat (Ident («namespace».Short (implode (lit "v93"))))
                          [(Pcon none [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                              Let (some (implode (lit "v90")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_pes"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v96")))])
                                (Mat (Ident («namespace».Short (implode (lit "v90"))))
                                  [(Pcon none [Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                                      Mat (Ident («namespace».Short (implode (lit "v88"))))
                                        [(Pcon none [Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                                            Let (some (implode (lit "v85")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v91")))],
                                                  Ident («namespace».Short (implode (lit "v86")))])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Mat")))))
                                                        [Ident («namespace».Short (implode (lit "v97"))),
                                                          Ident («namespace».Short (implode (lit "v96")))],
                                                      Ident («namespace».Short (implode (lit "v85"))),
                                                      App (Test (Compare Lt) IntT)
                                                        [ast.Lit (IntLit (int_of_num 0)),
                                                          ast.Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v94"))),
                                                          Ident («namespace».Short (implode (lit "v89")))]],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v92")))],
                                                          Ident («namespace».Short (implode (lit "v87")))],
                                                      Ident («namespace».Short (implode (lit "v85")))]]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Pvar (implode (lit "v114")), Pvar (implode (lit "v113")), Pvar (implode (lit "v112"))],
                Let (some (implode (lit "v111")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v113")))])
                  (Mat (Ident («namespace».Short (implode (lit "v111"))))
                    [(Pcon none [Pvar (implode (lit "v110")), Pvar (implode (lit "v109"))],
                        Mat (Ident («namespace».Short (implode (lit "v109"))))
                          [(Pcon none [Pvar (implode (lit "v108")), Pvar (implode (lit "v107"))],
                              Let (some (implode (lit "v106")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v112")))])
                                (Mat (Ident («namespace».Short (implode (lit "v106"))))
                                  [(Pcon none [Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
                                      Mat (Ident («namespace».Short (implode (lit "v104"))))
                                        [(Pcon none [Pvar (implode (lit "v103")), Pvar (implode (lit "v102"))],
                                            Let (some (implode (lit "v100")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v107")))],
                                                  Mat (Ident («namespace».Short (implode (lit "v114"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                        Ident («namespace».Short (implode (lit "v102")))),
                                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                          [Pvar (implode (lit "v101"))],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "Map"))
                                                                    («namespace».Short (implode (lit "delete")))),
                                                                Ident («namespace».Short (implode (lit "v102")))],
                                                            Ident («namespace».Short (implode (lit "v101")))])]])
                                              (Let (some (implode (lit "v98")))
                                                (Mat (Ident («namespace».Short (implode (lit "v114"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v108")))],
                                                          Ident («namespace».Short (implode (lit "v103")))]),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v99"))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_bump"))),
                                                              Ident («namespace».Short (implode (lit "v99")))],
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "max"))),
                                                                  Ident («namespace».Short (implode (lit "v108")))],
                                                              Ident («namespace».Short (implode (lit "v103")))]])])
                                                (Con none
                                                  [Con (some («namespace».Short (implode (lit "Lift"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Ident («namespace».Short (implode (lit "v114"))),
                                                            Ident («namespace».Short (implode (lit "v113"))),
                                                            Ident («namespace».Short (implode (lit "v112")))],
                                                        Ident («namespace».Short (implode (lit "v100"))),
                                                        App (Test (Compare Lt) IntT)
                                                          [ast.Lit (IntLit (int_of_num 0)),
                                                            ast.Lit (IntLit (int_of_num 0))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v110"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v105"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]],
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v98"))),
                                                        Ident («namespace».Short (implode (lit "v100")))]])))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                  [Pvar (implode (lit "v128")), Pvar (implode (lit "v127"))],
                Let (some (implode (lit "v126")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Ident («namespace».Short (implode (lit "fst")))],
                      Ident («namespace».Short (implode (lit "v128")))])
                  (Let (some (implode (lit "v125")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_funs"))),
                            Ident («namespace».Short (implode (lit "v142")))],
                        Ident («namespace».Short (implode (lit "v128")))])
                    (Mat (Ident («namespace».Short (implode (lit "v125"))))
                      [(Pcon none [Pvar (implode (lit "v124")), Pvar (implode (lit "v123"))],
                          Mat (Ident («namespace».Short (implode (lit "v123"))))
                            [(Pcon none [Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))],
                                Let (some (implode (lit "v120")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                          Ident («namespace».Short (implode (lit "v126")))],
                                      Ident («namespace».Short (implode (lit "v121")))])
                                  (Let (some (implode (lit "v119")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                            Ident («namespace».Short (implode (lit "v142")))],
                                        Ident («namespace».Short (implode (lit "v127")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v119"))))
                                      [(Pcon none [Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                                          Mat (Ident («namespace».Short (implode (lit "v117"))))
                                            [(Pcon none [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "Lift"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Letrec")))))
                                                          [Ident («namespace».Short (implode (lit "v128"))),
                                                            Ident («namespace».Short (implode (lit "v127")))],
                                                        Ident («namespace».Short (implode (lit "v120"))),
                                                        App (Test (Compare Lt) IntT)
                                                          [ast.Lit (IntLit (int_of_num 0)),
                                                            ast.Lit (IntLit (int_of_num 0))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v124")))]],
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_bump_all"))),
                                                                Ident («namespace».Short (implode (lit "v126")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "max"))),
                                                                    Ident («namespace».Short (implode (lit "v122")))],
                                                                Ident («namespace».Short (implode (lit "v116")))]],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_delete_all"))),
                                                                Ident («namespace».Short (implode (lit "v126")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "Map"))
                                                                        («namespace».Short (implode (lit "union")))),
                                                                    Ident («namespace».Short (implode (lit "v115")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v121")))]]]])])])))])]))),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                  [Pvar (implode (lit "v130")), Pvar (implode (lit "v129"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                        Ident («namespace».Short (implode (lit "v142")))],
                    Ident («namespace».Short (implode (lit "v130")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                  [Pvar (implode (lit "v132")), Pvar (implode (lit "v131"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                        Ident («namespace».Short (implode (lit "v142")))],
                    Ident («namespace».Short (implode (lit "v132")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                  [Pvar (implode (lit "v134")), Pvar (implode (lit "v133"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Lift"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                          [Ident («namespace».Short (implode (lit "v134"))),
                            Ident («namespace».Short (implode (lit "v133")))],
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty"))),
                        App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                  [Pvar (implode (lit "v141")), Pvar (implode (lit "v140"))],
                Let (some (implode (lit "v139")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v141")))])
                  (Mat (Ident («namespace».Short (implode (lit "v139"))))
                    [(Pcon none [Pvar (implode (lit "v138")), Pvar (implode (lit "v137"))],
                        Mat (Ident («namespace».Short (implode (lit "v137"))))
                          [(Pcon none [Pvar (implode (lit "v136")), Pvar (implode (lit "v135"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Assert")))))
                                        [Ident («namespace».Short (implode (lit "v141"))),
                                          Ident («namespace».Short (implode (lit "v140")))],
                                      Ident («namespace».Short (implode (lit "v135"))),
                                      App (Test (Compare Lt) IntT)
                                        [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v138"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v136"))),
                                      Ident («namespace».Short (implode (lit "v135")))]])])]))])),
      (implode (lit "source_lift_consts_annotate_exps"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Mat (Ident («namespace».Short (implode (lit "v14"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                Let (some (implode (lit "v10")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v13")))],
                      Ident («namespace».Short (implode (lit "v12")))])
                  (Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        Mat (Ident («namespace».Short (implode (lit "v8"))))
                          [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                              ast.If
                                (App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "null")))),
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v9"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v7"))),
                                        Ident («namespace».Short (implode (lit "v6")))]])
                                (Let (some (implode (lit "v5")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exps"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v11")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v7")))],
                                                          Ident («namespace».Short (implode (lit "v2")))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "Map"))
                                                                  («namespace».Short (implode (lit "union")))),
                                                              Ident («namespace».Short (implode (lit "v6")))],
                                                          Ident
                                                            («namespace».Short (implode (lit "v1")))]]])])])))])]))])),
      (implode (lit "source_lift_consts_annotate_pes"), implode (lit "v16"),
        Fun (implode (lit "v17"))
          (Mat (Ident («namespace».Short (implode (lit "v17"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Mat (Ident («namespace».Short (implode (lit "v15"))))
                  [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Let (some (implode (lit "v11")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                Ident («namespace».Short (implode (lit "v16")))],
                            Ident («namespace».Short (implode (lit "v12")))])
                        (Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                    Let (some (implode (lit "v6")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                                  Ident («namespace».Short (implode (lit "v13")))]],
                                          Ident («namespace».Short (implode (lit "v7")))])
                                      (Let (some (implode (lit "v5")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "source_lift_consts_annotate_pes"))),
                                                Ident («namespace».Short (implode (lit "v16")))],
                                            Ident («namespace».Short (implode (lit "v14")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v10"))),
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        Con none
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "max"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "source_lift_consts_bump_pat"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v8")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v13")))]],
                                                                Ident («namespace».Short (implode (lit "v2")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "Map"))
                                                                        («namespace».Short (implode (lit "union")))),
                                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v1")))]]])])])))])]))])])),
      (implode (lit "source_lift_consts_annotate_funs"), implode (lit "v18"),
        Fun (implode (lit "v19"))
          (Mat (Ident («namespace».Short (implode (lit "v19"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Mat (Ident («namespace».Short (implode (lit "v17"))))
                  [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                      Mat (Ident («namespace».Short (implode (lit "v14"))))
                        [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                            Let (some (implode (lit "v11")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v12")))])
                              (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                    Mat (Ident («namespace».Short (implode (lit "v9"))))
                                      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                          Let (some (implode (lit "v6")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Map"))
                                                        («namespace».Short (implode (lit "delete")))),
                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                Ident («namespace».Short (implode (lit "v13")))])
                                            (Let (some (implode (lit "v5")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_annotate_funs"))),
                                                      Ident («namespace».Short (implode (lit "v18")))],
                                                  Ident («namespace».Short (implode (lit "v16")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                                  Ident («namespace».Short (implode (lit "v4")))],
                                                              Con none
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "max"))),
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_bump"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v15")))],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "source_lift_consts_bump"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v13")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v8")))]]],
                                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "Map"))
                                                                              («namespace».Short
                                                                                (implode (lit "union")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v6")))],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v1")))]]])])])))])]))])])]))]
    (implode (lit "source_lift_consts_annotate_exp"))

/- HOL4: source_lift_consts_annotate_exps_v =
  Recclosure (merge_env from_cakeProg_env_109 (merge_env from_flatProg_env_54 init_env))
    [(«source_lift_consts_annotate_exp»,«v142»,
      Fun «v143»
        (Mat (Var (Short «v143»))
           [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v6»],
             Let (SOME «v5»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v6»)])
               (Mat (Var (Short «v5»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «Raise»))) [Var (Short «v6»)]; Var (Short «v1»);
                              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                              Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]];
                           Con NONE [Var (Short «v2»); Var (Short «v1»)]])])]));
            (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v19»; Pvar «v18»],
             Let (SOME «v17»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v19»)])
               (Mat (Var (Short «v17»))
                  [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                    Mat (Var (Short «v15»))
                      [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                        Let (SOME «v12»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_pes»); Var (Short «v142»)];
                              Var (Short «v18»)])
                          (Mat (Var (Short «v12»))
                             [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                               Mat (Var (Short «v10»))
                                 [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                   Let (SOME «v7»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v13»)];
                                         Var (Short «v8»)])
                                     (Con NONE
                                        [Con (SOME (Short «Lift»))
                                           [Con (SOME (Long «Ast» (Short «Handle»)))
                                              [Var (Short «v19»); Var (Short «v18»)]; Var (Short «v7»);
                                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                            Con (SOME (Short «::»)) [Var (Short «v16»); Var (Short «v11»)]];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v14»)]; Var (Short «v9»)];
                                            Var (Short «v7»)]]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v20»],
             Con NONE
               [Con (SOME (Short «Lift»))
                  [Con (SOME (Long «Ast» (Short «Lit»))) [Var (Short «v20»)];
                   Var (Short «source_lift_consts_str_empty»);
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []];
                Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v27»; Pvar «v26»],
             Let (SOME «v25»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exps»); Var (Short «v142»)]; Var (Short «v26»)])
               (Mat (Var (Short «v25»))
                  [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                    Mat (Var (Short «v23»))
                      [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «Con»))) [Var (Short «v27»); Var (Short «v26»)];
                              Var (Short «v21»);
                              App Opapp
                                [App Opapp
                                   [Var (Long «List» (Short «all»)); Var (Short «source_lift_consts_tree_value»)];
                                 Var (Short «v24»)]; Var (Short «v24»)];
                           Con NONE [Var (Short «v22»); Var (Short «v21»)]])])]));
            (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v36»],
             Let (SOME «v32»)
               (Mat (Var (Short «v36»))
                  [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v33»],
                    App Opapp
                      [App Opapp [Var (Short «fupdate»); Var (Short «source_lift_consts_str_empty»)];
                       Con NONE [Var (Short «v33»); Con NONE []]]);
                   (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v35»; Pvar «v34»],
                    Var (Short «source_lift_consts_str_empty»))])
               (Let (SOME «v28»)
                  (Mat (Var (Short «v36»))
                     [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v29»],
                       App Opapp [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v29»)]; Lit (IntLit 0)]);
                      (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v31»; Pvar «v30»],Lit (IntLit 0))])
                  (Con NONE
                     [Con (SOME (Short «Lift»))
                        [Con (SOME (Long «Ast» (Short «Ident»))) [Var (Short «v36»)]; Var (Short «v32»);
                         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []];
                      Con NONE [Var (Short «v28»); Var (Short «v32»)]])));
            (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v44»; Pvar «v43»],
             Let (SOME «v42»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v43»)])
               (Mat (Var (Short «v42»))
                  [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                    Mat (Var (Short «v40»))
                      [(Pcon NONE [Pvar «v39»; Pvar «v38»],
                        Let (SOME «v37»)
                          (App Opapp
                             [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v38»)]; Var (Short «v44»)])
                          (Con NONE
                             [Con (SOME (Short «Lift»))
                                [Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v44»); Var (Short «v43»)];
                                 Var (Short «v37»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                 Con (SOME (Short «::»)) [Var (Short «v41»); Con (SOME (Short «[]»)) []]];
                              Con NONE
                                [App Opapp
                                   [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v44»)];
                                    Var (Short «v39»)]; Var (Short «v37»)]]))])]));
            (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v51»; Pvar «v50»],
             Let (SOME «v49»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exps»); Var (Short «v142»)]; Var (Short «v50»)])
               (Mat (Var (Short «v49»))
                  [(Pcon NONE [Pvar «v48»; Pvar «v47»],
                    Mat (Var (Short «v47»))
                      [(Pcon NONE [Pvar «v46»; Pvar «v45»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «App»))) [Var (Short «v51»); Var (Short «v50»)];
                              Var (Short «v45»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                              Var (Short «v48»)]; Con NONE [Var (Short «v46»); Var (Short «v45»)]])])]));
            (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v65»; Pvar «v64»; Pvar «v63»],
             Let (SOME «v62»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v64»)])
               (Mat (Var (Short «v62»))
                  [(Pcon NONE [Pvar «v61»; Pvar «v60»],
                    Mat (Var (Short «v60»))
                      [(Pcon NONE [Pvar «v59»; Pvar «v58»],
                        Let (SOME «v57»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                              Var (Short «v63»)])
                          (Mat (Var (Short «v57»))
                             [(Pcon NONE [Pvar «v56»; Pvar «v55»],
                               Mat (Var (Short «v55»))
                                 [(Pcon NONE [Pvar «v54»; Pvar «v53»],
                                   Let (SOME «v52»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v58»)];
                                         Var (Short «v53»)])
                                     (Con NONE
                                        [Con (SOME (Short «Lift»))
                                           [Con (SOME (Long «Ast» (Short «Log»)))
                                              [Var (Short «v65»); Var (Short «v64»); Var (Short «v63»)];
                                            Var (Short «v52»);
                                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                            Con (SOME (Short «::»))
                                              [Var (Short «v61»);
                                               Con (SOME (Short «::»)) [Var (Short «v56»); Con (SOME (Short «[]»)) []]]];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v59»)]; Var (Short «v54»)];
                                            Var (Short «v52»)]]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v84»; Pvar «v83»; Pvar «v82»],
             Let (SOME «v81»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v84»)])
               (Mat (Var (Short «v81»))
                  [(Pcon NONE [Pvar «v80»; Pvar «v79»],
                    Mat (Var (Short «v79»))
                      [(Pcon NONE [Pvar «v78»; Pvar «v77»],
                        Let (SOME «v76»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                              Var (Short «v83»)])
                          (Mat (Var (Short «v76»))
                             [(Pcon NONE [Pvar «v75»; Pvar «v74»],
                               Mat (Var (Short «v74»))
                                 [(Pcon NONE [Pvar «v73»; Pvar «v72»],
                                   Let (SOME «v71»)
                                     (App Opapp
                                        [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                                         Var (Short «v82»)])
                                     (Mat (Var (Short «v71»))
                                        [(Pcon NONE [Pvar «v70»; Pvar «v69»],
                                          Mat (Var (Short «v69»))
                                            [(Pcon NONE [Pvar «v68»; Pvar «v67»],
                                              Let (SOME «v66»)
                                                (App Opapp
                                                   [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v77»)];
                                                    App Opapp
                                                      [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v72»)];
                                                       Var (Short «v67»)]])
                                                (Con NONE
                                                   [Con (SOME (Short «Lift»))
                                                      [Con (SOME (Long «Ast» (Short «If»)))
                                                         [Var (Short «v84»); Var (Short «v83»); Var (Short «v82»)];
                                                       Var (Short «v66»);
                                                       App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                       Con (SOME (Short «::»))
                                                         [Var (Short «v80»);
                                                          Con (SOME (Short «::»))
                                                            [Var (Short «v75»);
                                                             Con (SOME (Short «::»))
                                                               [Var (Short «v70»); Con (SOME (Short «[]»)) []]]]];
                                                    Con NONE
                                                      [App Opapp
                                                         [App Opapp [Var (Short «max»); Var (Short «v78»)];
                                                          App Opapp
                                                            [App Opapp [Var (Short «max»); Var (Short «v73»)];
                                                             Var (Short «v68»)]]; Var (Short «v66»)]]))])]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v97»; Pvar «v96»],
             Let (SOME «v95»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v97»)])
               (Mat (Var (Short «v95»))
                  [(Pcon NONE [Pvar «v94»; Pvar «v93»],
                    Mat (Var (Short «v93»))
                      [(Pcon NONE [Pvar «v92»; Pvar «v91»],
                        Let (SOME «v90»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_pes»); Var (Short «v142»)];
                              Var (Short «v96»)])
                          (Mat (Var (Short «v90»))
                             [(Pcon NONE [Pvar «v89»; Pvar «v88»],
                               Mat (Var (Short «v88»))
                                 [(Pcon NONE [Pvar «v87»; Pvar «v86»],
                                   Let (SOME «v85»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v91»)];
                                         Var (Short «v86»)])
                                     (Con NONE
                                        [Con (SOME (Short «Lift»))
                                           [Con (SOME (Long «Ast» (Short «Mat»))) [Var (Short «v97»); Var (Short «v96»)];
                                            Var (Short «v85»);
                                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                            Con (SOME (Short «::»)) [Var (Short «v94»); Var (Short «v89»)]];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v92»)]; Var (Short «v87»)];
                                            Var (Short «v85»)]]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v114»; Pvar «v113»; Pvar «v112»],
             Let (SOME «v111»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v113»)])
               (Mat (Var (Short «v111»))
                  [(Pcon NONE [Pvar «v110»; Pvar «v109»],
                    Mat (Var (Short «v109»))
                      [(Pcon NONE [Pvar «v108»; Pvar «v107»],
                        Let (SOME «v106»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                              Var (Short «v112»)])
                          (Mat (Var (Short «v106»))
                             [(Pcon NONE [Pvar «v105»; Pvar «v104»],
                               Mat (Var (Short «v104»))
                                 [(Pcon NONE [Pvar «v103»; Pvar «v102»],
                                   Let (SOME «v100»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v107»)];
                                         Mat (Var (Short «v114»))
                                           [(Pcon (SOME (Short «None»)) [],Var (Short «v102»));
                                            (Pcon (SOME (Short «Some»)) [Pvar «v101»],
                                             App Opapp
                                               [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v102»)];
                                                Var (Short «v101»)])]])
                                     (Let (SOME «v98»)
                                        (Mat (Var (Short «v114»))
                                           [(Pcon (SOME (Short «None»)) [],
                                             App Opapp
                                               [App Opapp [Var (Short «max»); Var (Short «v108»)]; Var (Short «v103»)]);
                                            (Pcon (SOME (Short «Some»)) [Pvar «v99»],
                                             App Opapp
                                               [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v99»)];
                                                App Opapp
                                                  [App Opapp [Var (Short «max»); Var (Short «v108»)];
                                                   Var (Short «v103»)]])])
                                        (Con NONE
                                           [Con (SOME (Short «Lift»))
                                              [Con (SOME (Long «Ast» (Short «Let»)))
                                                 [Var (Short «v114»); Var (Short «v113»); Var (Short «v112»)];
                                               Var (Short «v100»);
                                               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                               Con (SOME (Short «::»))
                                                 [Var (Short «v110»);
                                                  Con (SOME (Short «::»))
                                                    [Var (Short «v105»); Con (SOME (Short «[]»)) []]]];
                                            Con NONE [Var (Short «v98»); Var (Short «v100»)]])))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v128»; Pvar «v127»],
             Let (SOME «v126»)
               (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v128»)])
               (Let (SOME «v125»)
                  (App Opapp
                     [App Opapp [Var (Short «source_lift_consts_annotate_funs»); Var (Short «v142»)];
                      Var (Short «v128»)])
                  (Mat (Var (Short «v125»))
                     [(Pcon NONE [Pvar «v124»; Pvar «v123»],
                       Mat (Var (Short «v123»))
                         [(Pcon NONE [Pvar «v122»; Pvar «v121»],
                           Let (SOME «v120»)
                             (App Opapp
                                [App Opapp [Var (Short «source_lift_consts_delete_all»); Var (Short «v126»)];
                                 Var (Short «v121»)])
                             (Let (SOME «v119»)
                                (App Opapp
                                   [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                                    Var (Short «v127»)])
                                (Mat (Var (Short «v119»))
                                   [(Pcon NONE [Pvar «v118»; Pvar «v117»],
                                     Mat (Var (Short «v117»))
                                       [(Pcon NONE [Pvar «v116»; Pvar «v115»],
                                         Con NONE
                                           [Con (SOME (Short «Lift»))
                                              [Con (SOME (Long «Ast» (Short «Letrec»)))
                                                 [Var (Short «v128»); Var (Short «v127»)]; Var (Short «v120»);
                                               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                               Con (SOME (Short «::»)) [Var (Short «v118»); Var (Short «v124»)]];
                                            Con NONE
                                              [App Opapp
                                                 [App Opapp
                                                    [Var (Short «source_lift_consts_bump_all»); Var (Short «v126»)];
                                                  App Opapp
                                                    [App Opapp [Var (Short «max»); Var (Short «v122»)];
                                                     Var (Short «v116»)]];
                                               App Opapp
                                                 [App Opapp
                                                    [Var (Short «source_lift_consts_delete_all»); Var (Short «v126»)];
                                                  App Opapp
                                                    [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v115»)];
                                                     Var (Short «v121»)]]]])])])))])])));
            (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v130»; Pvar «v129»],
             App Opapp
               [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v130»)]);
            (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v132»; Pvar «v131»],
             App Opapp
               [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v132»)]);
            (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v134»; Pvar «v133»],
             Con NONE
               [Con (SOME (Short «Lift»))
                  [Con (SOME (Long «Ast» (Short «Open»))) [Var (Short «v134»); Var (Short «v133»)];
                   Var (Short «source_lift_consts_str_empty»);
                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []];
                Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v141»; Pvar «v140»],
             Let (SOME «v139»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v141»)])
               (Mat (Var (Short «v139»))
                  [(Pcon NONE [Pvar «v138»; Pvar «v137»],
                    Mat (Var (Short «v137»))
                      [(Pcon NONE [Pvar «v136»; Pvar «v135»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «Assert»))) [Var (Short «v141»); Var (Short «v140»)];
                              Var (Short «v135»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                              Con (SOME (Short «::»)) [Var (Short «v138»); Con (SOME (Short «[]»)) []]];
                           Con NONE [Var (Short «v136»); Var (Short «v135»)]])])]))]));
     («source_lift_consts_annotate_exps»,«v13»,
      Fun «v14»
        (Mat (Var (Short «v14»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Con (SOME (Short «[]»)) []; Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
             Let (SOME «v10»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v13»)]; Var (Short «v12»)])
               (Mat (Var (Short «v10»))
                  [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                    Mat (Var (Short «v8»))
                      [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                        If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v11»)])
                          (Con NONE
                             [Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []];
                              Con NONE [Var (Short «v7»); Var (Short «v6»)]])
                          (Let (SOME «v5»)
                             (App Opapp
                                [App Opapp [Var (Short «source_lift_consts_annotate_exps»); Var (Short «v13»)];
                                 Var (Short «v11»)])
                             (Mat (Var (Short «v5»))
                                [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                  Mat (Var (Short «v3»))
                                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                      Con NONE
                                        [Con (SOME (Short «::»)) [Var (Short «v9»); Var (Short «v4»)];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v7»)]; Var (Short «v2»)];
                                            App Opapp
                                              [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v6»)];
                                               Var (Short «v1»)]]])])])))])]))]));
     («source_lift_consts_annotate_pes»,«v16»,
      Fun «v17»
        (Mat (Var (Short «v17»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Con (SOME (Short «[]»)) []; Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
             Mat (Var (Short «v15»))
               [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                 Let (SOME «v11»)
                   (App Opapp
                      [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v16»)]; Var (Short «v12»)])
                   (Mat (Var (Short «v11»))
                      [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                        Mat (Var (Short «v9»))
                          [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                            Let (SOME «v6»)
                              (App Opapp
                                 [App Opapp
                                    [Var (Short «source_lift_consts_delete_all»);
                                     App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v13»)]]; Var (Short «v7»)])
                              (Let (SOME «v5»)
                                 (App Opapp
                                    [App Opapp [Var (Short «source_lift_consts_annotate_pes»); Var (Short «v16»)];
                                     Var (Short «v14»)])
                                 (Mat (Var (Short «v5»))
                                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                      Mat (Var (Short «v3»))
                                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                          Con NONE
                                            [Con (SOME (Short «::»)) [Var (Short «v10»); Var (Short «v4»)];
                                             Con NONE
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Short «max»);
                                                      App Opapp
                                                        [App Opapp
                                                           [Var (Short «source_lift_consts_bump_pat»); Var (Short «v8»)];
                                                         Var (Short «v13»)]]; Var (Short «v2»)];
                                                App Opapp
                                                  [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v6»)];
                                                   Var (Short «v1»)]]])])])))])]))])]));
     («source_lift_consts_annotate_funs»,«v18»,
      Fun «v19»
        (Mat (Var (Short «v19»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Con (SOME (Short «[]»)) []; Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],
             Mat (Var (Short «v17»))
               [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                 Mat (Var (Short «v14»))
                   [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                     Let (SOME «v11»)
                       (App Opapp
                          [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v18»)];
                           Var (Short «v12»)])
                       (Mat (Var (Short «v11»))
                          [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                            Mat (Var (Short «v9»))
                              [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                Let (SOME «v6»)
                                  (App Opapp
                                     [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v7»)];
                                      Var (Short «v13»)])
                                  (Let (SOME «v5»)
                                     (App Opapp
                                        [App Opapp [Var (Short «source_lift_consts_annotate_funs»); Var (Short «v18»)];
                                         Var (Short «v16»)])
                                     (Mat (Var (Short «v5»))
                                        [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                          Mat (Var (Short «v3»))
                                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                              Con NONE
                                                [Con (SOME (Short «::»)) [Var (Short «v10»); Var (Short «v4»)];
                                                 Con NONE
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Short «max»);
                                                          App Opapp
                                                            [App Opapp
                                                               [Var (Short «source_lift_consts_bump»);
                                                                Var (Short «v15»)];
                                                             App Opapp
                                                               [App Opapp
                                                                  [Var (Short «source_lift_consts_bump»);
                                                                   Var (Short «v13»)]; Var (Short «v8»)]]];
                                                       Var (Short «v2»)];
                                                    App Opapp
                                                      [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v6»)];
                                                       Var (Short «v1»)]]])])])))])]))])])]))]
    «source_lift_consts_annotate_exps» -/
def source_lift_consts_annotate_exps_v : v :=
  Recclosure (merge_env from_cakeProg_env_109 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_annotate_exp"), implode (lit "v142"),
        Fun (implode (lit "v143"))
          (Mat (Ident («namespace».Short (implode (lit "v143"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                  [Pvar (implode (lit "v6"))],
                Let (some (implode (lit "v5")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Raise")))))
                                        [Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v1"))),
                                      App (Test (Compare Lt) IntT)
                                        [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]])])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                  [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                Let (some (implode (lit "v17")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v19")))])
                  (Mat (Ident («namespace».Short (implode (lit "v17"))))
                    [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                        Mat (Ident («namespace».Short (implode (lit "v15"))))
                          [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                              Let (some (implode (lit "v12")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_pes"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v18")))])
                                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                                  [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                      Mat (Ident («namespace».Short (implode (lit "v10"))))
                                        [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                            Let (some (implode (lit "v7")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                  Ident («namespace».Short (implode (lit "v8")))])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Handle")))))
                                                        [Ident («namespace».Short (implode (lit "v19"))),
                                                          Ident («namespace».Short (implode (lit "v18")))],
                                                      Ident («namespace».Short (implode (lit "v7"))),
                                                      App (Test (Compare Lt) IntT)
                                                        [ast.Lit (IntLit (int_of_num 0)),
                                                          ast.Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v16"))),
                                                          Ident («namespace».Short (implode (lit "v11")))]],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v14")))],
                                                          Ident («namespace».Short (implode (lit "v9")))],
                                                      Ident («namespace».Short (implode (lit "v7")))]]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                  [Pvar (implode (lit "v20"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Lift"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                          [Ident («namespace».Short (implode (lit "v20")))],
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty"))),
                        App (Test (Compare Leq) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                Let (some (implode (lit "v25")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exps"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v26")))])
                  (Mat (Ident («namespace».Short (implode (lit "v25"))))
                    [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                        Mat (Ident («namespace».Short (implode (lit "v23"))))
                          [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Con")))))
                                        [Ident («namespace».Short (implode (lit "v27"))),
                                          Ident («namespace».Short (implode (lit "v26")))],
                                      Ident («namespace».Short (implode (lit "v21"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "all")))),
                                              Ident
                                                («namespace».Short (implode (lit "source_lift_consts_tree_value")))],
                                          Ident («namespace».Short (implode (lit "v24")))],
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v22"))),
                                      Ident («namespace».Short (implode (lit "v21")))]])])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [Pvar (implode (lit "v36"))],
                Let (some (implode (lit "v32")))
                  (Mat (Ident («namespace».Short (implode (lit "v36"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Pvar (implode (lit "v33"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "fupdate"))),
                                Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))],
                            Con none [Ident («namespace».Short (implode (lit "v33"))), Con none []]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                          [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty"))))])
                  (Let (some (implode (lit "v28")))
                    (Mat (Ident («namespace».Short (implode (lit "v36"))))
                      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                            [Pvar (implode (lit "v29"))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_lift_consts_bump"))),
                                  Ident («namespace».Short (implode (lit "v29")))],
                              ast.Lit (IntLit (int_of_num 0))]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                            [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                          ast.Lit (IntLit (int_of_num 0)))])
                    (Con none
                      [Con (some («namespace».Short (implode (lit "Lift"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Ident («namespace».Short (implode (lit "v36")))],
                            Ident («namespace».Short (implode (lit "v32"))),
                            App (Test (Compare Lt) IntT)
                              [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con none
                          [Ident («namespace».Short (implode (lit "v28"))),
                            Ident («namespace».Short (implode (lit "v32")))]]))),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                Let (some (implode (lit "v42")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v43")))])
                  (Mat (Ident («namespace».Short (implode (lit "v42"))))
                    [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                        Mat (Ident («namespace».Short (implode (lit "v40"))))
                          [(Pcon none [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                              Let (some (implode (lit "v37")))
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Map"))
                                            («namespace».Short (implode (lit "delete")))),
                                        Ident («namespace».Short (implode (lit "v38")))],
                                    Ident («namespace».Short (implode (lit "v44")))])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "Lift"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Fun")))))
                                          [Ident («namespace».Short (implode (lit "v44"))),
                                            Ident («namespace».Short (implode (lit "v43")))],
                                        Ident («namespace».Short (implode (lit "v37"))),
                                        App (Test (Compare Leq) IntT)
                                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v41"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con none
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_lift_consts_bump"))),
                                                Ident («namespace».Short (implode (lit "v44")))],
                                            Ident («namespace».Short (implode (lit "v39")))],
                                        Ident («namespace».Short (implode (lit "v37")))]]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                Let (some (implode (lit "v49")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exps"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v50")))])
                  (Mat (Ident («namespace».Short (implode (lit "v49"))))
                    [(Pcon none [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                        Mat (Ident («namespace».Short (implode (lit "v47"))))
                          [(Pcon none [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "App")))))
                                        [Ident («namespace».Short (implode (lit "v51"))),
                                          Ident («namespace».Short (implode (lit "v50")))],
                                      Ident («namespace».Short (implode (lit "v45"))),
                                      App (Test (Compare Lt) IntT)
                                        [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "v48")))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v46"))),
                                      Ident («namespace».Short (implode (lit "v45")))]])])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                  [Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                Let (some (implode (lit "v62")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v64")))])
                  (Mat (Ident («namespace».Short (implode (lit "v62"))))
                    [(Pcon none [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                        Mat (Ident («namespace».Short (implode (lit "v60"))))
                          [(Pcon none [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                              Let (some (implode (lit "v57")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v63")))])
                                (Mat (Ident («namespace».Short (implode (lit "v57"))))
                                  [(Pcon none [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                                      Mat (Ident («namespace».Short (implode (lit "v55"))))
                                        [(Pcon none [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                            Let (some (implode (lit "v52")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v58")))],
                                                  Ident («namespace».Short (implode (lit "v53")))])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Log")))))
                                                        [Ident («namespace».Short (implode (lit "v65"))),
                                                          Ident («namespace».Short (implode (lit "v64"))),
                                                          Ident («namespace».Short (implode (lit "v63")))],
                                                      Ident («namespace».Short (implode (lit "v52"))),
                                                      App (Test (Compare Lt) IntT)
                                                        [ast.Lit (IntLit (int_of_num 0)),
                                                          ast.Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v61"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v56"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v59")))],
                                                          Ident («namespace».Short (implode (lit "v54")))],
                                                      Ident («namespace».Short (implode (lit "v52")))]]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                  [Pvar (implode (lit "v84")), Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                Let (some (implode (lit "v81")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v84")))])
                  (Mat (Ident («namespace».Short (implode (lit "v81"))))
                    [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                        Mat (Ident («namespace».Short (implode (lit "v79"))))
                          [(Pcon none [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                              Let (some (implode (lit "v76")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v83")))])
                                (Mat (Ident («namespace».Short (implode (lit "v76"))))
                                  [(Pcon none [Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                                      Mat (Ident («namespace».Short (implode (lit "v74"))))
                                        [(Pcon none [Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                                            Let (some (implode (lit "v71")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_annotate_exp"))),
                                                      Ident («namespace».Short (implode (lit "v142")))],
                                                  Ident («namespace».Short (implode (lit "v82")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v71"))))
                                                [(Pcon none [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v69"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                                                          Let (some (implode (lit "v66")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "Map"))
                                                                        («namespace».Short (implode (lit "union")))),
                                                                    Ident («namespace».Short (implode (lit "v77")))],
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "Map"))
                                                                            («namespace».Short
                                                                              (implode (lit "union")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v72")))],
                                                                    Ident («namespace».Short (implode (lit "v67")))]])
                                                            (Con none
                                                              [Con (some («namespace».Short (implode (lit "Lift"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "If")))))
                                                                      [Ident («namespace».Short (implode (lit "v84"))),
                                                                        Ident («namespace».Short (implode (lit "v83"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v82")))],
                                                                    Ident («namespace».Short (implode (lit "v66"))),
                                                                    App (Test (Compare Lt) IntT)
                                                                      [ast.Lit (IntLit (int_of_num 0)),
                                                                        ast.Lit (IntLit (int_of_num 0))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v80"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v75"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v70"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]]],
                                                                Con none
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "max"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v78")))],
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "max"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v73")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v68")))]],
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "v66")))]]))])]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Pvar (implode (lit "v97")), Pvar (implode (lit "v96"))],
                Let (some (implode (lit "v95")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v97")))])
                  (Mat (Ident («namespace».Short (implode (lit "v95"))))
                    [(Pcon none [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                        Mat (Ident («namespace».Short (implode (lit "v93"))))
                          [(Pcon none [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                              Let (some (implode (lit "v90")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_pes"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v96")))])
                                (Mat (Ident («namespace».Short (implode (lit "v90"))))
                                  [(Pcon none [Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                                      Mat (Ident («namespace».Short (implode (lit "v88"))))
                                        [(Pcon none [Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                                            Let (some (implode (lit "v85")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v91")))],
                                                  Ident («namespace».Short (implode (lit "v86")))])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Mat")))))
                                                        [Ident («namespace».Short (implode (lit "v97"))),
                                                          Ident («namespace».Short (implode (lit "v96")))],
                                                      Ident («namespace».Short (implode (lit "v85"))),
                                                      App (Test (Compare Lt) IntT)
                                                        [ast.Lit (IntLit (int_of_num 0)),
                                                          ast.Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v94"))),
                                                          Ident («namespace».Short (implode (lit "v89")))]],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v92")))],
                                                          Ident («namespace».Short (implode (lit "v87")))],
                                                      Ident («namespace».Short (implode (lit "v85")))]]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Pvar (implode (lit "v114")), Pvar (implode (lit "v113")), Pvar (implode (lit "v112"))],
                Let (some (implode (lit "v111")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v113")))])
                  (Mat (Ident («namespace».Short (implode (lit "v111"))))
                    [(Pcon none [Pvar (implode (lit "v110")), Pvar (implode (lit "v109"))],
                        Mat (Ident («namespace».Short (implode (lit "v109"))))
                          [(Pcon none [Pvar (implode (lit "v108")), Pvar (implode (lit "v107"))],
                              Let (some (implode (lit "v106")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v112")))])
                                (Mat (Ident («namespace».Short (implode (lit "v106"))))
                                  [(Pcon none [Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
                                      Mat (Ident («namespace».Short (implode (lit "v104"))))
                                        [(Pcon none [Pvar (implode (lit "v103")), Pvar (implode (lit "v102"))],
                                            Let (some (implode (lit "v100")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v107")))],
                                                  Mat (Ident («namespace».Short (implode (lit "v114"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                        Ident («namespace».Short (implode (lit "v102")))),
                                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                          [Pvar (implode (lit "v101"))],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "Map"))
                                                                    («namespace».Short (implode (lit "delete")))),
                                                                Ident («namespace».Short (implode (lit "v102")))],
                                                            Ident («namespace».Short (implode (lit "v101")))])]])
                                              (Let (some (implode (lit "v98")))
                                                (Mat (Ident («namespace».Short (implode (lit "v114"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v108")))],
                                                          Ident («namespace».Short (implode (lit "v103")))]),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v99"))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_bump"))),
                                                              Ident («namespace».Short (implode (lit "v99")))],
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "max"))),
                                                                  Ident («namespace».Short (implode (lit "v108")))],
                                                              Ident («namespace».Short (implode (lit "v103")))]])])
                                                (Con none
                                                  [Con (some («namespace».Short (implode (lit "Lift"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Ident («namespace».Short (implode (lit "v114"))),
                                                            Ident («namespace».Short (implode (lit "v113"))),
                                                            Ident («namespace».Short (implode (lit "v112")))],
                                                        Ident («namespace».Short (implode (lit "v100"))),
                                                        App (Test (Compare Lt) IntT)
                                                          [ast.Lit (IntLit (int_of_num 0)),
                                                            ast.Lit (IntLit (int_of_num 0))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v110"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v105"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]],
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v98"))),
                                                        Ident («namespace».Short (implode (lit "v100")))]])))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                  [Pvar (implode (lit "v128")), Pvar (implode (lit "v127"))],
                Let (some (implode (lit "v126")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Ident («namespace».Short (implode (lit "fst")))],
                      Ident («namespace».Short (implode (lit "v128")))])
                  (Let (some (implode (lit "v125")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_funs"))),
                            Ident («namespace».Short (implode (lit "v142")))],
                        Ident («namespace».Short (implode (lit "v128")))])
                    (Mat (Ident («namespace».Short (implode (lit "v125"))))
                      [(Pcon none [Pvar (implode (lit "v124")), Pvar (implode (lit "v123"))],
                          Mat (Ident («namespace».Short (implode (lit "v123"))))
                            [(Pcon none [Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))],
                                Let (some (implode (lit "v120")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                          Ident («namespace».Short (implode (lit "v126")))],
                                      Ident («namespace».Short (implode (lit "v121")))])
                                  (Let (some (implode (lit "v119")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                            Ident («namespace».Short (implode (lit "v142")))],
                                        Ident («namespace».Short (implode (lit "v127")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v119"))))
                                      [(Pcon none [Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                                          Mat (Ident («namespace».Short (implode (lit "v117"))))
                                            [(Pcon none [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "Lift"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Letrec")))))
                                                          [Ident («namespace».Short (implode (lit "v128"))),
                                                            Ident («namespace».Short (implode (lit "v127")))],
                                                        Ident («namespace».Short (implode (lit "v120"))),
                                                        App (Test (Compare Lt) IntT)
                                                          [ast.Lit (IntLit (int_of_num 0)),
                                                            ast.Lit (IntLit (int_of_num 0))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v124")))]],
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_bump_all"))),
                                                                Ident («namespace».Short (implode (lit "v126")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "max"))),
                                                                    Ident («namespace».Short (implode (lit "v122")))],
                                                                Ident («namespace».Short (implode (lit "v116")))]],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_delete_all"))),
                                                                Ident («namespace».Short (implode (lit "v126")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "Map"))
                                                                        («namespace».Short (implode (lit "union")))),
                                                                    Ident («namespace».Short (implode (lit "v115")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v121")))]]]])])])))])]))),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                  [Pvar (implode (lit "v130")), Pvar (implode (lit "v129"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                        Ident («namespace».Short (implode (lit "v142")))],
                    Ident («namespace».Short (implode (lit "v130")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                  [Pvar (implode (lit "v132")), Pvar (implode (lit "v131"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                        Ident («namespace».Short (implode (lit "v142")))],
                    Ident («namespace».Short (implode (lit "v132")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                  [Pvar (implode (lit "v134")), Pvar (implode (lit "v133"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Lift"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                          [Ident («namespace».Short (implode (lit "v134"))),
                            Ident («namespace».Short (implode (lit "v133")))],
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty"))),
                        App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                  [Pvar (implode (lit "v141")), Pvar (implode (lit "v140"))],
                Let (some (implode (lit "v139")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v141")))])
                  (Mat (Ident («namespace».Short (implode (lit "v139"))))
                    [(Pcon none [Pvar (implode (lit "v138")), Pvar (implode (lit "v137"))],
                        Mat (Ident («namespace».Short (implode (lit "v137"))))
                          [(Pcon none [Pvar (implode (lit "v136")), Pvar (implode (lit "v135"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Assert")))))
                                        [Ident («namespace».Short (implode (lit "v141"))),
                                          Ident («namespace».Short (implode (lit "v140")))],
                                      Ident («namespace».Short (implode (lit "v135"))),
                                      App (Test (Compare Lt) IntT)
                                        [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v138"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v136"))),
                                      Ident («namespace».Short (implode (lit "v135")))]])])]))])),
      (implode (lit "source_lift_consts_annotate_exps"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Mat (Ident («namespace».Short (implode (lit "v14"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                Let (some (implode (lit "v10")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v13")))],
                      Ident («namespace».Short (implode (lit "v12")))])
                  (Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        Mat (Ident («namespace».Short (implode (lit "v8"))))
                          [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                              ast.If
                                (App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "null")))),
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v9"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v7"))),
                                        Ident («namespace».Short (implode (lit "v6")))]])
                                (Let (some (implode (lit "v5")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exps"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v11")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v7")))],
                                                          Ident («namespace».Short (implode (lit "v2")))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "Map"))
                                                                  («namespace».Short (implode (lit "union")))),
                                                              Ident («namespace».Short (implode (lit "v6")))],
                                                          Ident
                                                            («namespace».Short (implode (lit "v1")))]]])])])))])]))])),
      (implode (lit "source_lift_consts_annotate_pes"), implode (lit "v16"),
        Fun (implode (lit "v17"))
          (Mat (Ident («namespace».Short (implode (lit "v17"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Mat (Ident («namespace».Short (implode (lit "v15"))))
                  [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Let (some (implode (lit "v11")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                Ident («namespace».Short (implode (lit "v16")))],
                            Ident («namespace».Short (implode (lit "v12")))])
                        (Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                    Let (some (implode (lit "v6")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                                  Ident («namespace».Short (implode (lit "v13")))]],
                                          Ident («namespace».Short (implode (lit "v7")))])
                                      (Let (some (implode (lit "v5")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "source_lift_consts_annotate_pes"))),
                                                Ident («namespace».Short (implode (lit "v16")))],
                                            Ident («namespace».Short (implode (lit "v14")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v10"))),
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        Con none
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "max"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "source_lift_consts_bump_pat"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v8")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v13")))]],
                                                                Ident («namespace».Short (implode (lit "v2")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "Map"))
                                                                        («namespace».Short (implode (lit "union")))),
                                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v1")))]]])])])))])]))])])),
      (implode (lit "source_lift_consts_annotate_funs"), implode (lit "v18"),
        Fun (implode (lit "v19"))
          (Mat (Ident («namespace».Short (implode (lit "v19"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Mat (Ident («namespace».Short (implode (lit "v17"))))
                  [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                      Mat (Ident («namespace».Short (implode (lit "v14"))))
                        [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                            Let (some (implode (lit "v11")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v12")))])
                              (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                    Mat (Ident («namespace».Short (implode (lit "v9"))))
                                      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                          Let (some (implode (lit "v6")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Map"))
                                                        («namespace».Short (implode (lit "delete")))),
                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                Ident («namespace».Short (implode (lit "v13")))])
                                            (Let (some (implode (lit "v5")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_annotate_funs"))),
                                                      Ident («namespace».Short (implode (lit "v18")))],
                                                  Ident («namespace».Short (implode (lit "v16")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                                  Ident («namespace».Short (implode (lit "v4")))],
                                                              Con none
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "max"))),
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_bump"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v15")))],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "source_lift_consts_bump"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v13")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v8")))]]],
                                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "Map"))
                                                                              («namespace».Short
                                                                                (implode (lit "union")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v6")))],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v1")))]]])])])))])]))])])]))]
    (implode (lit "source_lift_consts_annotate_exps"))

/- HOL4: source_lift_consts_annotate_funs_v =
  Recclosure (merge_env from_cakeProg_env_109 (merge_env from_flatProg_env_54 init_env))
    [(«source_lift_consts_annotate_exp»,«v142»,
      Fun «v143»
        (Mat (Var (Short «v143»))
           [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v6»],
             Let (SOME «v5»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v6»)])
               (Mat (Var (Short «v5»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «Raise»))) [Var (Short «v6»)]; Var (Short «v1»);
                              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                              Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]];
                           Con NONE [Var (Short «v2»); Var (Short «v1»)]])])]));
            (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v19»; Pvar «v18»],
             Let (SOME «v17»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v19»)])
               (Mat (Var (Short «v17»))
                  [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                    Mat (Var (Short «v15»))
                      [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                        Let (SOME «v12»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_pes»); Var (Short «v142»)];
                              Var (Short «v18»)])
                          (Mat (Var (Short «v12»))
                             [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                               Mat (Var (Short «v10»))
                                 [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                   Let (SOME «v7»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v13»)];
                                         Var (Short «v8»)])
                                     (Con NONE
                                        [Con (SOME (Short «Lift»))
                                           [Con (SOME (Long «Ast» (Short «Handle»)))
                                              [Var (Short «v19»); Var (Short «v18»)]; Var (Short «v7»);
                                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                            Con (SOME (Short «::»)) [Var (Short «v16»); Var (Short «v11»)]];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v14»)]; Var (Short «v9»)];
                                            Var (Short «v7»)]]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v20»],
             Con NONE
               [Con (SOME (Short «Lift»))
                  [Con (SOME (Long «Ast» (Short «Lit»))) [Var (Short «v20»)];
                   Var (Short «source_lift_consts_str_empty»);
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []];
                Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v27»; Pvar «v26»],
             Let (SOME «v25»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exps»); Var (Short «v142»)]; Var (Short «v26»)])
               (Mat (Var (Short «v25»))
                  [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                    Mat (Var (Short «v23»))
                      [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «Con»))) [Var (Short «v27»); Var (Short «v26»)];
                              Var (Short «v21»);
                              App Opapp
                                [App Opapp
                                   [Var (Long «List» (Short «all»)); Var (Short «source_lift_consts_tree_value»)];
                                 Var (Short «v24»)]; Var (Short «v24»)];
                           Con NONE [Var (Short «v22»); Var (Short «v21»)]])])]));
            (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v36»],
             Let (SOME «v32»)
               (Mat (Var (Short «v36»))
                  [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v33»],
                    App Opapp
                      [App Opapp [Var (Short «fupdate»); Var (Short «source_lift_consts_str_empty»)];
                       Con NONE [Var (Short «v33»); Con NONE []]]);
                   (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v35»; Pvar «v34»],
                    Var (Short «source_lift_consts_str_empty»))])
               (Let (SOME «v28»)
                  (Mat (Var (Short «v36»))
                     [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v29»],
                       App Opapp [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v29»)]; Lit (IntLit 0)]);
                      (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v31»; Pvar «v30»],Lit (IntLit 0))])
                  (Con NONE
                     [Con (SOME (Short «Lift»))
                        [Con (SOME (Long «Ast» (Short «Ident»))) [Var (Short «v36»)]; Var (Short «v32»);
                         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []];
                      Con NONE [Var (Short «v28»); Var (Short «v32»)]])));
            (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v44»; Pvar «v43»],
             Let (SOME «v42»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v43»)])
               (Mat (Var (Short «v42»))
                  [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                    Mat (Var (Short «v40»))
                      [(Pcon NONE [Pvar «v39»; Pvar «v38»],
                        Let (SOME «v37»)
                          (App Opapp
                             [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v38»)]; Var (Short «v44»)])
                          (Con NONE
                             [Con (SOME (Short «Lift»))
                                [Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v44»); Var (Short «v43»)];
                                 Var (Short «v37»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                 Con (SOME (Short «::»)) [Var (Short «v41»); Con (SOME (Short «[]»)) []]];
                              Con NONE
                                [App Opapp
                                   [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v44»)];
                                    Var (Short «v39»)]; Var (Short «v37»)]]))])]));
            (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v51»; Pvar «v50»],
             Let (SOME «v49»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exps»); Var (Short «v142»)]; Var (Short «v50»)])
               (Mat (Var (Short «v49»))
                  [(Pcon NONE [Pvar «v48»; Pvar «v47»],
                    Mat (Var (Short «v47»))
                      [(Pcon NONE [Pvar «v46»; Pvar «v45»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «App»))) [Var (Short «v51»); Var (Short «v50»)];
                              Var (Short «v45»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                              Var (Short «v48»)]; Con NONE [Var (Short «v46»); Var (Short «v45»)]])])]));
            (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v65»; Pvar «v64»; Pvar «v63»],
             Let (SOME «v62»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v64»)])
               (Mat (Var (Short «v62»))
                  [(Pcon NONE [Pvar «v61»; Pvar «v60»],
                    Mat (Var (Short «v60»))
                      [(Pcon NONE [Pvar «v59»; Pvar «v58»],
                        Let (SOME «v57»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                              Var (Short «v63»)])
                          (Mat (Var (Short «v57»))
                             [(Pcon NONE [Pvar «v56»; Pvar «v55»],
                               Mat (Var (Short «v55»))
                                 [(Pcon NONE [Pvar «v54»; Pvar «v53»],
                                   Let (SOME «v52»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v58»)];
                                         Var (Short «v53»)])
                                     (Con NONE
                                        [Con (SOME (Short «Lift»))
                                           [Con (SOME (Long «Ast» (Short «Log»)))
                                              [Var (Short «v65»); Var (Short «v64»); Var (Short «v63»)];
                                            Var (Short «v52»);
                                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                            Con (SOME (Short «::»))
                                              [Var (Short «v61»);
                                               Con (SOME (Short «::»)) [Var (Short «v56»); Con (SOME (Short «[]»)) []]]];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v59»)]; Var (Short «v54»)];
                                            Var (Short «v52»)]]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v84»; Pvar «v83»; Pvar «v82»],
             Let (SOME «v81»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v84»)])
               (Mat (Var (Short «v81»))
                  [(Pcon NONE [Pvar «v80»; Pvar «v79»],
                    Mat (Var (Short «v79»))
                      [(Pcon NONE [Pvar «v78»; Pvar «v77»],
                        Let (SOME «v76»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                              Var (Short «v83»)])
                          (Mat (Var (Short «v76»))
                             [(Pcon NONE [Pvar «v75»; Pvar «v74»],
                               Mat (Var (Short «v74»))
                                 [(Pcon NONE [Pvar «v73»; Pvar «v72»],
                                   Let (SOME «v71»)
                                     (App Opapp
                                        [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                                         Var (Short «v82»)])
                                     (Mat (Var (Short «v71»))
                                        [(Pcon NONE [Pvar «v70»; Pvar «v69»],
                                          Mat (Var (Short «v69»))
                                            [(Pcon NONE [Pvar «v68»; Pvar «v67»],
                                              Let (SOME «v66»)
                                                (App Opapp
                                                   [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v77»)];
                                                    App Opapp
                                                      [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v72»)];
                                                       Var (Short «v67»)]])
                                                (Con NONE
                                                   [Con (SOME (Short «Lift»))
                                                      [Con (SOME (Long «Ast» (Short «If»)))
                                                         [Var (Short «v84»); Var (Short «v83»); Var (Short «v82»)];
                                                       Var (Short «v66»);
                                                       App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                       Con (SOME (Short «::»))
                                                         [Var (Short «v80»);
                                                          Con (SOME (Short «::»))
                                                            [Var (Short «v75»);
                                                             Con (SOME (Short «::»))
                                                               [Var (Short «v70»); Con (SOME (Short «[]»)) []]]]];
                                                    Con NONE
                                                      [App Opapp
                                                         [App Opapp [Var (Short «max»); Var (Short «v78»)];
                                                          App Opapp
                                                            [App Opapp [Var (Short «max»); Var (Short «v73»)];
                                                             Var (Short «v68»)]]; Var (Short «v66»)]]))])]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v97»; Pvar «v96»],
             Let (SOME «v95»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v97»)])
               (Mat (Var (Short «v95»))
                  [(Pcon NONE [Pvar «v94»; Pvar «v93»],
                    Mat (Var (Short «v93»))
                      [(Pcon NONE [Pvar «v92»; Pvar «v91»],
                        Let (SOME «v90»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_pes»); Var (Short «v142»)];
                              Var (Short «v96»)])
                          (Mat (Var (Short «v90»))
                             [(Pcon NONE [Pvar «v89»; Pvar «v88»],
                               Mat (Var (Short «v88»))
                                 [(Pcon NONE [Pvar «v87»; Pvar «v86»],
                                   Let (SOME «v85»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v91»)];
                                         Var (Short «v86»)])
                                     (Con NONE
                                        [Con (SOME (Short «Lift»))
                                           [Con (SOME (Long «Ast» (Short «Mat»))) [Var (Short «v97»); Var (Short «v96»)];
                                            Var (Short «v85»);
                                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                            Con (SOME (Short «::»)) [Var (Short «v94»); Var (Short «v89»)]];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v92»)]; Var (Short «v87»)];
                                            Var (Short «v85»)]]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v114»; Pvar «v113»; Pvar «v112»],
             Let (SOME «v111»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v113»)])
               (Mat (Var (Short «v111»))
                  [(Pcon NONE [Pvar «v110»; Pvar «v109»],
                    Mat (Var (Short «v109»))
                      [(Pcon NONE [Pvar «v108»; Pvar «v107»],
                        Let (SOME «v106»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                              Var (Short «v112»)])
                          (Mat (Var (Short «v106»))
                             [(Pcon NONE [Pvar «v105»; Pvar «v104»],
                               Mat (Var (Short «v104»))
                                 [(Pcon NONE [Pvar «v103»; Pvar «v102»],
                                   Let (SOME «v100»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v107»)];
                                         Mat (Var (Short «v114»))
                                           [(Pcon (SOME (Short «None»)) [],Var (Short «v102»));
                                            (Pcon (SOME (Short «Some»)) [Pvar «v101»],
                                             App Opapp
                                               [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v102»)];
                                                Var (Short «v101»)])]])
                                     (Let (SOME «v98»)
                                        (Mat (Var (Short «v114»))
                                           [(Pcon (SOME (Short «None»)) [],
                                             App Opapp
                                               [App Opapp [Var (Short «max»); Var (Short «v108»)]; Var (Short «v103»)]);
                                            (Pcon (SOME (Short «Some»)) [Pvar «v99»],
                                             App Opapp
                                               [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v99»)];
                                                App Opapp
                                                  [App Opapp [Var (Short «max»); Var (Short «v108»)];
                                                   Var (Short «v103»)]])])
                                        (Con NONE
                                           [Con (SOME (Short «Lift»))
                                              [Con (SOME (Long «Ast» (Short «Let»)))
                                                 [Var (Short «v114»); Var (Short «v113»); Var (Short «v112»)];
                                               Var (Short «v100»);
                                               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                               Con (SOME (Short «::»))
                                                 [Var (Short «v110»);
                                                  Con (SOME (Short «::»))
                                                    [Var (Short «v105»); Con (SOME (Short «[]»)) []]]];
                                            Con NONE [Var (Short «v98»); Var (Short «v100»)]])))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v128»; Pvar «v127»],
             Let (SOME «v126»)
               (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v128»)])
               (Let (SOME «v125»)
                  (App Opapp
                     [App Opapp [Var (Short «source_lift_consts_annotate_funs»); Var (Short «v142»)];
                      Var (Short «v128»)])
                  (Mat (Var (Short «v125»))
                     [(Pcon NONE [Pvar «v124»; Pvar «v123»],
                       Mat (Var (Short «v123»))
                         [(Pcon NONE [Pvar «v122»; Pvar «v121»],
                           Let (SOME «v120»)
                             (App Opapp
                                [App Opapp [Var (Short «source_lift_consts_delete_all»); Var (Short «v126»)];
                                 Var (Short «v121»)])
                             (Let (SOME «v119»)
                                (App Opapp
                                   [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                                    Var (Short «v127»)])
                                (Mat (Var (Short «v119»))
                                   [(Pcon NONE [Pvar «v118»; Pvar «v117»],
                                     Mat (Var (Short «v117»))
                                       [(Pcon NONE [Pvar «v116»; Pvar «v115»],
                                         Con NONE
                                           [Con (SOME (Short «Lift»))
                                              [Con (SOME (Long «Ast» (Short «Letrec»)))
                                                 [Var (Short «v128»); Var (Short «v127»)]; Var (Short «v120»);
                                               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                               Con (SOME (Short «::»)) [Var (Short «v118»); Var (Short «v124»)]];
                                            Con NONE
                                              [App Opapp
                                                 [App Opapp
                                                    [Var (Short «source_lift_consts_bump_all»); Var (Short «v126»)];
                                                  App Opapp
                                                    [App Opapp [Var (Short «max»); Var (Short «v122»)];
                                                     Var (Short «v116»)]];
                                               App Opapp
                                                 [App Opapp
                                                    [Var (Short «source_lift_consts_delete_all»); Var (Short «v126»)];
                                                  App Opapp
                                                    [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v115»)];
                                                     Var (Short «v121»)]]]])])])))])])));
            (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v130»; Pvar «v129»],
             App Opapp
               [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v130»)]);
            (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v132»; Pvar «v131»],
             App Opapp
               [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v132»)]);
            (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v134»; Pvar «v133»],
             Con NONE
               [Con (SOME (Short «Lift»))
                  [Con (SOME (Long «Ast» (Short «Open»))) [Var (Short «v134»); Var (Short «v133»)];
                   Var (Short «source_lift_consts_str_empty»);
                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []];
                Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v141»; Pvar «v140»],
             Let (SOME «v139»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v141»)])
               (Mat (Var (Short «v139»))
                  [(Pcon NONE [Pvar «v138»; Pvar «v137»],
                    Mat (Var (Short «v137»))
                      [(Pcon NONE [Pvar «v136»; Pvar «v135»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «Assert»))) [Var (Short «v141»); Var (Short «v140»)];
                              Var (Short «v135»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                              Con (SOME (Short «::»)) [Var (Short «v138»); Con (SOME (Short «[]»)) []]];
                           Con NONE [Var (Short «v136»); Var (Short «v135»)]])])]))]));
     («source_lift_consts_annotate_exps»,«v13»,
      Fun «v14»
        (Mat (Var (Short «v14»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Con (SOME (Short «[]»)) []; Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
             Let (SOME «v10»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v13»)]; Var (Short «v12»)])
               (Mat (Var (Short «v10»))
                  [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                    Mat (Var (Short «v8»))
                      [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                        If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v11»)])
                          (Con NONE
                             [Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []];
                              Con NONE [Var (Short «v7»); Var (Short «v6»)]])
                          (Let (SOME «v5»)
                             (App Opapp
                                [App Opapp [Var (Short «source_lift_consts_annotate_exps»); Var (Short «v13»)];
                                 Var (Short «v11»)])
                             (Mat (Var (Short «v5»))
                                [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                  Mat (Var (Short «v3»))
                                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                      Con NONE
                                        [Con (SOME (Short «::»)) [Var (Short «v9»); Var (Short «v4»)];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v7»)]; Var (Short «v2»)];
                                            App Opapp
                                              [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v6»)];
                                               Var (Short «v1»)]]])])])))])]))]));
     («source_lift_consts_annotate_pes»,«v16»,
      Fun «v17»
        (Mat (Var (Short «v17»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Con (SOME (Short «[]»)) []; Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
             Mat (Var (Short «v15»))
               [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                 Let (SOME «v11»)
                   (App Opapp
                      [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v16»)]; Var (Short «v12»)])
                   (Mat (Var (Short «v11»))
                      [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                        Mat (Var (Short «v9»))
                          [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                            Let (SOME «v6»)
                              (App Opapp
                                 [App Opapp
                                    [Var (Short «source_lift_consts_delete_all»);
                                     App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v13»)]]; Var (Short «v7»)])
                              (Let (SOME «v5»)
                                 (App Opapp
                                    [App Opapp [Var (Short «source_lift_consts_annotate_pes»); Var (Short «v16»)];
                                     Var (Short «v14»)])
                                 (Mat (Var (Short «v5»))
                                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                      Mat (Var (Short «v3»))
                                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                          Con NONE
                                            [Con (SOME (Short «::»)) [Var (Short «v10»); Var (Short «v4»)];
                                             Con NONE
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Short «max»);
                                                      App Opapp
                                                        [App Opapp
                                                           [Var (Short «source_lift_consts_bump_pat»); Var (Short «v8»)];
                                                         Var (Short «v13»)]]; Var (Short «v2»)];
                                                App Opapp
                                                  [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v6»)];
                                                   Var (Short «v1»)]]])])])))])]))])]));
     («source_lift_consts_annotate_funs»,«v18»,
      Fun «v19»
        (Mat (Var (Short «v19»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Con (SOME (Short «[]»)) []; Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],
             Mat (Var (Short «v17»))
               [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                 Mat (Var (Short «v14»))
                   [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                     Let (SOME «v11»)
                       (App Opapp
                          [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v18»)];
                           Var (Short «v12»)])
                       (Mat (Var (Short «v11»))
                          [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                            Mat (Var (Short «v9»))
                              [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                Let (SOME «v6»)
                                  (App Opapp
                                     [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v7»)];
                                      Var (Short «v13»)])
                                  (Let (SOME «v5»)
                                     (App Opapp
                                        [App Opapp [Var (Short «source_lift_consts_annotate_funs»); Var (Short «v18»)];
                                         Var (Short «v16»)])
                                     (Mat (Var (Short «v5»))
                                        [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                          Mat (Var (Short «v3»))
                                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                              Con NONE
                                                [Con (SOME (Short «::»)) [Var (Short «v10»); Var (Short «v4»)];
                                                 Con NONE
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Short «max»);
                                                          App Opapp
                                                            [App Opapp
                                                               [Var (Short «source_lift_consts_bump»);
                                                                Var (Short «v15»)];
                                                             App Opapp
                                                               [App Opapp
                                                                  [Var (Short «source_lift_consts_bump»);
                                                                   Var (Short «v13»)]; Var (Short «v8»)]]];
                                                       Var (Short «v2»)];
                                                    App Opapp
                                                      [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v6»)];
                                                       Var (Short «v1»)]]])])])))])]))])])]))]
    «source_lift_consts_annotate_funs» -/
def source_lift_consts_annotate_funs_v : v :=
  Recclosure (merge_env from_cakeProg_env_109 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_annotate_exp"), implode (lit "v142"),
        Fun (implode (lit "v143"))
          (Mat (Ident («namespace».Short (implode (lit "v143"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                  [Pvar (implode (lit "v6"))],
                Let (some (implode (lit "v5")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Raise")))))
                                        [Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v1"))),
                                      App (Test (Compare Lt) IntT)
                                        [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]])])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                  [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                Let (some (implode (lit "v17")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v19")))])
                  (Mat (Ident («namespace».Short (implode (lit "v17"))))
                    [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                        Mat (Ident («namespace».Short (implode (lit "v15"))))
                          [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                              Let (some (implode (lit "v12")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_pes"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v18")))])
                                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                                  [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                      Mat (Ident («namespace».Short (implode (lit "v10"))))
                                        [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                            Let (some (implode (lit "v7")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                  Ident («namespace».Short (implode (lit "v8")))])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Handle")))))
                                                        [Ident («namespace».Short (implode (lit "v19"))),
                                                          Ident («namespace».Short (implode (lit "v18")))],
                                                      Ident («namespace».Short (implode (lit "v7"))),
                                                      App (Test (Compare Lt) IntT)
                                                        [ast.Lit (IntLit (int_of_num 0)),
                                                          ast.Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v16"))),
                                                          Ident («namespace».Short (implode (lit "v11")))]],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v14")))],
                                                          Ident («namespace».Short (implode (lit "v9")))],
                                                      Ident («namespace».Short (implode (lit "v7")))]]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                  [Pvar (implode (lit "v20"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Lift"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                          [Ident («namespace».Short (implode (lit "v20")))],
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty"))),
                        App (Test (Compare Leq) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                Let (some (implode (lit "v25")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exps"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v26")))])
                  (Mat (Ident («namespace».Short (implode (lit "v25"))))
                    [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                        Mat (Ident («namespace».Short (implode (lit "v23"))))
                          [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Con")))))
                                        [Ident («namespace».Short (implode (lit "v27"))),
                                          Ident («namespace».Short (implode (lit "v26")))],
                                      Ident («namespace».Short (implode (lit "v21"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "all")))),
                                              Ident
                                                («namespace».Short (implode (lit "source_lift_consts_tree_value")))],
                                          Ident («namespace».Short (implode (lit "v24")))],
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v22"))),
                                      Ident («namespace».Short (implode (lit "v21")))]])])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [Pvar (implode (lit "v36"))],
                Let (some (implode (lit "v32")))
                  (Mat (Ident («namespace».Short (implode (lit "v36"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Pvar (implode (lit "v33"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "fupdate"))),
                                Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))],
                            Con none [Ident («namespace».Short (implode (lit "v33"))), Con none []]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                          [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty"))))])
                  (Let (some (implode (lit "v28")))
                    (Mat (Ident («namespace».Short (implode (lit "v36"))))
                      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                            [Pvar (implode (lit "v29"))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_lift_consts_bump"))),
                                  Ident («namespace».Short (implode (lit "v29")))],
                              ast.Lit (IntLit (int_of_num 0))]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                            [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                          ast.Lit (IntLit (int_of_num 0)))])
                    (Con none
                      [Con (some («namespace».Short (implode (lit "Lift"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Ident («namespace».Short (implode (lit "v36")))],
                            Ident («namespace».Short (implode (lit "v32"))),
                            App (Test (Compare Lt) IntT)
                              [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con none
                          [Ident («namespace».Short (implode (lit "v28"))),
                            Ident («namespace».Short (implode (lit "v32")))]]))),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                Let (some (implode (lit "v42")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v43")))])
                  (Mat (Ident («namespace».Short (implode (lit "v42"))))
                    [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                        Mat (Ident («namespace».Short (implode (lit "v40"))))
                          [(Pcon none [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                              Let (some (implode (lit "v37")))
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Map"))
                                            («namespace».Short (implode (lit "delete")))),
                                        Ident («namespace».Short (implode (lit "v38")))],
                                    Ident («namespace».Short (implode (lit "v44")))])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "Lift"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Fun")))))
                                          [Ident («namespace».Short (implode (lit "v44"))),
                                            Ident («namespace».Short (implode (lit "v43")))],
                                        Ident («namespace».Short (implode (lit "v37"))),
                                        App (Test (Compare Leq) IntT)
                                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v41"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con none
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_lift_consts_bump"))),
                                                Ident («namespace».Short (implode (lit "v44")))],
                                            Ident («namespace».Short (implode (lit "v39")))],
                                        Ident («namespace».Short (implode (lit "v37")))]]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                Let (some (implode (lit "v49")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exps"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v50")))])
                  (Mat (Ident («namespace».Short (implode (lit "v49"))))
                    [(Pcon none [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                        Mat (Ident («namespace».Short (implode (lit "v47"))))
                          [(Pcon none [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "App")))))
                                        [Ident («namespace».Short (implode (lit "v51"))),
                                          Ident («namespace».Short (implode (lit "v50")))],
                                      Ident («namespace».Short (implode (lit "v45"))),
                                      App (Test (Compare Lt) IntT)
                                        [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "v48")))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v46"))),
                                      Ident («namespace».Short (implode (lit "v45")))]])])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                  [Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                Let (some (implode (lit "v62")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v64")))])
                  (Mat (Ident («namespace».Short (implode (lit "v62"))))
                    [(Pcon none [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                        Mat (Ident («namespace».Short (implode (lit "v60"))))
                          [(Pcon none [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                              Let (some (implode (lit "v57")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v63")))])
                                (Mat (Ident («namespace».Short (implode (lit "v57"))))
                                  [(Pcon none [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                                      Mat (Ident («namespace».Short (implode (lit "v55"))))
                                        [(Pcon none [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                            Let (some (implode (lit "v52")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v58")))],
                                                  Ident («namespace».Short (implode (lit "v53")))])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Log")))))
                                                        [Ident («namespace».Short (implode (lit "v65"))),
                                                          Ident («namespace».Short (implode (lit "v64"))),
                                                          Ident («namespace».Short (implode (lit "v63")))],
                                                      Ident («namespace».Short (implode (lit "v52"))),
                                                      App (Test (Compare Lt) IntT)
                                                        [ast.Lit (IntLit (int_of_num 0)),
                                                          ast.Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v61"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v56"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v59")))],
                                                          Ident («namespace».Short (implode (lit "v54")))],
                                                      Ident («namespace».Short (implode (lit "v52")))]]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                  [Pvar (implode (lit "v84")), Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                Let (some (implode (lit "v81")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v84")))])
                  (Mat (Ident («namespace».Short (implode (lit "v81"))))
                    [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                        Mat (Ident («namespace».Short (implode (lit "v79"))))
                          [(Pcon none [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                              Let (some (implode (lit "v76")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v83")))])
                                (Mat (Ident («namespace».Short (implode (lit "v76"))))
                                  [(Pcon none [Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                                      Mat (Ident («namespace».Short (implode (lit "v74"))))
                                        [(Pcon none [Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                                            Let (some (implode (lit "v71")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_annotate_exp"))),
                                                      Ident («namespace».Short (implode (lit "v142")))],
                                                  Ident («namespace».Short (implode (lit "v82")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v71"))))
                                                [(Pcon none [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v69"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                                                          Let (some (implode (lit "v66")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "Map"))
                                                                        («namespace».Short (implode (lit "union")))),
                                                                    Ident («namespace».Short (implode (lit "v77")))],
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "Map"))
                                                                            («namespace».Short
                                                                              (implode (lit "union")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v72")))],
                                                                    Ident («namespace».Short (implode (lit "v67")))]])
                                                            (Con none
                                                              [Con (some («namespace».Short (implode (lit "Lift"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "If")))))
                                                                      [Ident («namespace».Short (implode (lit "v84"))),
                                                                        Ident («namespace».Short (implode (lit "v83"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v82")))],
                                                                    Ident («namespace».Short (implode (lit "v66"))),
                                                                    App (Test (Compare Lt) IntT)
                                                                      [ast.Lit (IntLit (int_of_num 0)),
                                                                        ast.Lit (IntLit (int_of_num 0))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v80"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v75"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v70"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]]],
                                                                Con none
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "max"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v78")))],
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "max"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v73")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v68")))]],
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "v66")))]]))])]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Pvar (implode (lit "v97")), Pvar (implode (lit "v96"))],
                Let (some (implode (lit "v95")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v97")))])
                  (Mat (Ident («namespace».Short (implode (lit "v95"))))
                    [(Pcon none [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                        Mat (Ident («namespace».Short (implode (lit "v93"))))
                          [(Pcon none [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                              Let (some (implode (lit "v90")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_pes"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v96")))])
                                (Mat (Ident («namespace».Short (implode (lit "v90"))))
                                  [(Pcon none [Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                                      Mat (Ident («namespace».Short (implode (lit "v88"))))
                                        [(Pcon none [Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                                            Let (some (implode (lit "v85")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v91")))],
                                                  Ident («namespace».Short (implode (lit "v86")))])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Mat")))))
                                                        [Ident («namespace».Short (implode (lit "v97"))),
                                                          Ident («namespace».Short (implode (lit "v96")))],
                                                      Ident («namespace».Short (implode (lit "v85"))),
                                                      App (Test (Compare Lt) IntT)
                                                        [ast.Lit (IntLit (int_of_num 0)),
                                                          ast.Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v94"))),
                                                          Ident («namespace».Short (implode (lit "v89")))]],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v92")))],
                                                          Ident («namespace».Short (implode (lit "v87")))],
                                                      Ident («namespace».Short (implode (lit "v85")))]]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Pvar (implode (lit "v114")), Pvar (implode (lit "v113")), Pvar (implode (lit "v112"))],
                Let (some (implode (lit "v111")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v113")))])
                  (Mat (Ident («namespace».Short (implode (lit "v111"))))
                    [(Pcon none [Pvar (implode (lit "v110")), Pvar (implode (lit "v109"))],
                        Mat (Ident («namespace».Short (implode (lit "v109"))))
                          [(Pcon none [Pvar (implode (lit "v108")), Pvar (implode (lit "v107"))],
                              Let (some (implode (lit "v106")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v112")))])
                                (Mat (Ident («namespace».Short (implode (lit "v106"))))
                                  [(Pcon none [Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
                                      Mat (Ident («namespace».Short (implode (lit "v104"))))
                                        [(Pcon none [Pvar (implode (lit "v103")), Pvar (implode (lit "v102"))],
                                            Let (some (implode (lit "v100")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v107")))],
                                                  Mat (Ident («namespace».Short (implode (lit "v114"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                        Ident («namespace».Short (implode (lit "v102")))),
                                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                          [Pvar (implode (lit "v101"))],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "Map"))
                                                                    («namespace».Short (implode (lit "delete")))),
                                                                Ident («namespace».Short (implode (lit "v102")))],
                                                            Ident («namespace».Short (implode (lit "v101")))])]])
                                              (Let (some (implode (lit "v98")))
                                                (Mat (Ident («namespace».Short (implode (lit "v114"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v108")))],
                                                          Ident («namespace».Short (implode (lit "v103")))]),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v99"))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_bump"))),
                                                              Ident («namespace».Short (implode (lit "v99")))],
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "max"))),
                                                                  Ident («namespace».Short (implode (lit "v108")))],
                                                              Ident («namespace».Short (implode (lit "v103")))]])])
                                                (Con none
                                                  [Con (some («namespace».Short (implode (lit "Lift"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Ident («namespace».Short (implode (lit "v114"))),
                                                            Ident («namespace».Short (implode (lit "v113"))),
                                                            Ident («namespace».Short (implode (lit "v112")))],
                                                        Ident («namespace».Short (implode (lit "v100"))),
                                                        App (Test (Compare Lt) IntT)
                                                          [ast.Lit (IntLit (int_of_num 0)),
                                                            ast.Lit (IntLit (int_of_num 0))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v110"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v105"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]],
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v98"))),
                                                        Ident («namespace».Short (implode (lit "v100")))]])))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                  [Pvar (implode (lit "v128")), Pvar (implode (lit "v127"))],
                Let (some (implode (lit "v126")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Ident («namespace».Short (implode (lit "fst")))],
                      Ident («namespace».Short (implode (lit "v128")))])
                  (Let (some (implode (lit "v125")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_funs"))),
                            Ident («namespace».Short (implode (lit "v142")))],
                        Ident («namespace».Short (implode (lit "v128")))])
                    (Mat (Ident («namespace».Short (implode (lit "v125"))))
                      [(Pcon none [Pvar (implode (lit "v124")), Pvar (implode (lit "v123"))],
                          Mat (Ident («namespace».Short (implode (lit "v123"))))
                            [(Pcon none [Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))],
                                Let (some (implode (lit "v120")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                          Ident («namespace».Short (implode (lit "v126")))],
                                      Ident («namespace».Short (implode (lit "v121")))])
                                  (Let (some (implode (lit "v119")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                            Ident («namespace».Short (implode (lit "v142")))],
                                        Ident («namespace».Short (implode (lit "v127")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v119"))))
                                      [(Pcon none [Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                                          Mat (Ident («namespace».Short (implode (lit "v117"))))
                                            [(Pcon none [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "Lift"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Letrec")))))
                                                          [Ident («namespace».Short (implode (lit "v128"))),
                                                            Ident («namespace».Short (implode (lit "v127")))],
                                                        Ident («namespace».Short (implode (lit "v120"))),
                                                        App (Test (Compare Lt) IntT)
                                                          [ast.Lit (IntLit (int_of_num 0)),
                                                            ast.Lit (IntLit (int_of_num 0))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v124")))]],
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_bump_all"))),
                                                                Ident («namespace».Short (implode (lit "v126")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "max"))),
                                                                    Ident («namespace».Short (implode (lit "v122")))],
                                                                Ident («namespace».Short (implode (lit "v116")))]],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_delete_all"))),
                                                                Ident («namespace».Short (implode (lit "v126")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "Map"))
                                                                        («namespace».Short (implode (lit "union")))),
                                                                    Ident («namespace».Short (implode (lit "v115")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v121")))]]]])])])))])]))),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                  [Pvar (implode (lit "v130")), Pvar (implode (lit "v129"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                        Ident («namespace».Short (implode (lit "v142")))],
                    Ident («namespace».Short (implode (lit "v130")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                  [Pvar (implode (lit "v132")), Pvar (implode (lit "v131"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                        Ident («namespace».Short (implode (lit "v142")))],
                    Ident («namespace».Short (implode (lit "v132")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                  [Pvar (implode (lit "v134")), Pvar (implode (lit "v133"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Lift"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                          [Ident («namespace».Short (implode (lit "v134"))),
                            Ident («namespace».Short (implode (lit "v133")))],
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty"))),
                        App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                  [Pvar (implode (lit "v141")), Pvar (implode (lit "v140"))],
                Let (some (implode (lit "v139")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v141")))])
                  (Mat (Ident («namespace».Short (implode (lit "v139"))))
                    [(Pcon none [Pvar (implode (lit "v138")), Pvar (implode (lit "v137"))],
                        Mat (Ident («namespace».Short (implode (lit "v137"))))
                          [(Pcon none [Pvar (implode (lit "v136")), Pvar (implode (lit "v135"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Assert")))))
                                        [Ident («namespace».Short (implode (lit "v141"))),
                                          Ident («namespace».Short (implode (lit "v140")))],
                                      Ident («namespace».Short (implode (lit "v135"))),
                                      App (Test (Compare Lt) IntT)
                                        [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v138"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v136"))),
                                      Ident («namespace».Short (implode (lit "v135")))]])])]))])),
      (implode (lit "source_lift_consts_annotate_exps"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Mat (Ident («namespace».Short (implode (lit "v14"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                Let (some (implode (lit "v10")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v13")))],
                      Ident («namespace».Short (implode (lit "v12")))])
                  (Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        Mat (Ident («namespace».Short (implode (lit "v8"))))
                          [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                              ast.If
                                (App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "null")))),
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v9"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v7"))),
                                        Ident («namespace».Short (implode (lit "v6")))]])
                                (Let (some (implode (lit "v5")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exps"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v11")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v7")))],
                                                          Ident («namespace».Short (implode (lit "v2")))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "Map"))
                                                                  («namespace».Short (implode (lit "union")))),
                                                              Ident («namespace».Short (implode (lit "v6")))],
                                                          Ident
                                                            («namespace».Short (implode (lit "v1")))]]])])])))])]))])),
      (implode (lit "source_lift_consts_annotate_pes"), implode (lit "v16"),
        Fun (implode (lit "v17"))
          (Mat (Ident («namespace».Short (implode (lit "v17"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Mat (Ident («namespace».Short (implode (lit "v15"))))
                  [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Let (some (implode (lit "v11")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                Ident («namespace».Short (implode (lit "v16")))],
                            Ident («namespace».Short (implode (lit "v12")))])
                        (Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                    Let (some (implode (lit "v6")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                                  Ident («namespace».Short (implode (lit "v13")))]],
                                          Ident («namespace».Short (implode (lit "v7")))])
                                      (Let (some (implode (lit "v5")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "source_lift_consts_annotate_pes"))),
                                                Ident («namespace».Short (implode (lit "v16")))],
                                            Ident («namespace».Short (implode (lit "v14")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v10"))),
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        Con none
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "max"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "source_lift_consts_bump_pat"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v8")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v13")))]],
                                                                Ident («namespace».Short (implode (lit "v2")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "Map"))
                                                                        («namespace».Short (implode (lit "union")))),
                                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v1")))]]])])])))])]))])])),
      (implode (lit "source_lift_consts_annotate_funs"), implode (lit "v18"),
        Fun (implode (lit "v19"))
          (Mat (Ident («namespace».Short (implode (lit "v19"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Mat (Ident («namespace».Short (implode (lit "v17"))))
                  [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                      Mat (Ident («namespace».Short (implode (lit "v14"))))
                        [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                            Let (some (implode (lit "v11")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v12")))])
                              (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                    Mat (Ident («namespace».Short (implode (lit "v9"))))
                                      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                          Let (some (implode (lit "v6")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Map"))
                                                        («namespace».Short (implode (lit "delete")))),
                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                Ident («namespace».Short (implode (lit "v13")))])
                                            (Let (some (implode (lit "v5")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_annotate_funs"))),
                                                      Ident («namespace».Short (implode (lit "v18")))],
                                                  Ident («namespace».Short (implode (lit "v16")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                                  Ident («namespace».Short (implode (lit "v4")))],
                                                              Con none
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "max"))),
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_bump"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v15")))],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "source_lift_consts_bump"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v13")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v8")))]]],
                                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "Map"))
                                                                              («namespace».Short
                                                                                (implode (lit "union")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v6")))],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v1")))]]])])])))])]))])])]))]
    (implode (lit "source_lift_consts_annotate_funs"))

/- HOL4: source_lift_consts_annotate_pes_v =
  Recclosure (merge_env from_cakeProg_env_109 (merge_env from_flatProg_env_54 init_env))
    [(«source_lift_consts_annotate_exp»,«v142»,
      Fun «v143»
        (Mat (Var (Short «v143»))
           [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v6»],
             Let (SOME «v5»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v6»)])
               (Mat (Var (Short «v5»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «Raise»))) [Var (Short «v6»)]; Var (Short «v1»);
                              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                              Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]];
                           Con NONE [Var (Short «v2»); Var (Short «v1»)]])])]));
            (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v19»; Pvar «v18»],
             Let (SOME «v17»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v19»)])
               (Mat (Var (Short «v17»))
                  [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                    Mat (Var (Short «v15»))
                      [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                        Let (SOME «v12»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_pes»); Var (Short «v142»)];
                              Var (Short «v18»)])
                          (Mat (Var (Short «v12»))
                             [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                               Mat (Var (Short «v10»))
                                 [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                   Let (SOME «v7»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v13»)];
                                         Var (Short «v8»)])
                                     (Con NONE
                                        [Con (SOME (Short «Lift»))
                                           [Con (SOME (Long «Ast» (Short «Handle»)))
                                              [Var (Short «v19»); Var (Short «v18»)]; Var (Short «v7»);
                                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                            Con (SOME (Short «::»)) [Var (Short «v16»); Var (Short «v11»)]];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v14»)]; Var (Short «v9»)];
                                            Var (Short «v7»)]]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v20»],
             Con NONE
               [Con (SOME (Short «Lift»))
                  [Con (SOME (Long «Ast» (Short «Lit»))) [Var (Short «v20»)];
                   Var (Short «source_lift_consts_str_empty»);
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []];
                Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v27»; Pvar «v26»],
             Let (SOME «v25»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exps»); Var (Short «v142»)]; Var (Short «v26»)])
               (Mat (Var (Short «v25»))
                  [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                    Mat (Var (Short «v23»))
                      [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «Con»))) [Var (Short «v27»); Var (Short «v26»)];
                              Var (Short «v21»);
                              App Opapp
                                [App Opapp
                                   [Var (Long «List» (Short «all»)); Var (Short «source_lift_consts_tree_value»)];
                                 Var (Short «v24»)]; Var (Short «v24»)];
                           Con NONE [Var (Short «v22»); Var (Short «v21»)]])])]));
            (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v36»],
             Let (SOME «v32»)
               (Mat (Var (Short «v36»))
                  [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v33»],
                    App Opapp
                      [App Opapp [Var (Short «fupdate»); Var (Short «source_lift_consts_str_empty»)];
                       Con NONE [Var (Short «v33»); Con NONE []]]);
                   (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v35»; Pvar «v34»],
                    Var (Short «source_lift_consts_str_empty»))])
               (Let (SOME «v28»)
                  (Mat (Var (Short «v36»))
                     [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v29»],
                       App Opapp [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v29»)]; Lit (IntLit 0)]);
                      (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v31»; Pvar «v30»],Lit (IntLit 0))])
                  (Con NONE
                     [Con (SOME (Short «Lift»))
                        [Con (SOME (Long «Ast» (Short «Ident»))) [Var (Short «v36»)]; Var (Short «v32»);
                         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []];
                      Con NONE [Var (Short «v28»); Var (Short «v32»)]])));
            (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v44»; Pvar «v43»],
             Let (SOME «v42»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v43»)])
               (Mat (Var (Short «v42»))
                  [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                    Mat (Var (Short «v40»))
                      [(Pcon NONE [Pvar «v39»; Pvar «v38»],
                        Let (SOME «v37»)
                          (App Opapp
                             [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v38»)]; Var (Short «v44»)])
                          (Con NONE
                             [Con (SOME (Short «Lift»))
                                [Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v44»); Var (Short «v43»)];
                                 Var (Short «v37»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                 Con (SOME (Short «::»)) [Var (Short «v41»); Con (SOME (Short «[]»)) []]];
                              Con NONE
                                [App Opapp
                                   [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v44»)];
                                    Var (Short «v39»)]; Var (Short «v37»)]]))])]));
            (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v51»; Pvar «v50»],
             Let (SOME «v49»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exps»); Var (Short «v142»)]; Var (Short «v50»)])
               (Mat (Var (Short «v49»))
                  [(Pcon NONE [Pvar «v48»; Pvar «v47»],
                    Mat (Var (Short «v47»))
                      [(Pcon NONE [Pvar «v46»; Pvar «v45»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «App»))) [Var (Short «v51»); Var (Short «v50»)];
                              Var (Short «v45»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                              Var (Short «v48»)]; Con NONE [Var (Short «v46»); Var (Short «v45»)]])])]));
            (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v65»; Pvar «v64»; Pvar «v63»],
             Let (SOME «v62»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v64»)])
               (Mat (Var (Short «v62»))
                  [(Pcon NONE [Pvar «v61»; Pvar «v60»],
                    Mat (Var (Short «v60»))
                      [(Pcon NONE [Pvar «v59»; Pvar «v58»],
                        Let (SOME «v57»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                              Var (Short «v63»)])
                          (Mat (Var (Short «v57»))
                             [(Pcon NONE [Pvar «v56»; Pvar «v55»],
                               Mat (Var (Short «v55»))
                                 [(Pcon NONE [Pvar «v54»; Pvar «v53»],
                                   Let (SOME «v52»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v58»)];
                                         Var (Short «v53»)])
                                     (Con NONE
                                        [Con (SOME (Short «Lift»))
                                           [Con (SOME (Long «Ast» (Short «Log»)))
                                              [Var (Short «v65»); Var (Short «v64»); Var (Short «v63»)];
                                            Var (Short «v52»);
                                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                            Con (SOME (Short «::»))
                                              [Var (Short «v61»);
                                               Con (SOME (Short «::»)) [Var (Short «v56»); Con (SOME (Short «[]»)) []]]];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v59»)]; Var (Short «v54»)];
                                            Var (Short «v52»)]]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v84»; Pvar «v83»; Pvar «v82»],
             Let (SOME «v81»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v84»)])
               (Mat (Var (Short «v81»))
                  [(Pcon NONE [Pvar «v80»; Pvar «v79»],
                    Mat (Var (Short «v79»))
                      [(Pcon NONE [Pvar «v78»; Pvar «v77»],
                        Let (SOME «v76»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                              Var (Short «v83»)])
                          (Mat (Var (Short «v76»))
                             [(Pcon NONE [Pvar «v75»; Pvar «v74»],
                               Mat (Var (Short «v74»))
                                 [(Pcon NONE [Pvar «v73»; Pvar «v72»],
                                   Let (SOME «v71»)
                                     (App Opapp
                                        [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                                         Var (Short «v82»)])
                                     (Mat (Var (Short «v71»))
                                        [(Pcon NONE [Pvar «v70»; Pvar «v69»],
                                          Mat (Var (Short «v69»))
                                            [(Pcon NONE [Pvar «v68»; Pvar «v67»],
                                              Let (SOME «v66»)
                                                (App Opapp
                                                   [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v77»)];
                                                    App Opapp
                                                      [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v72»)];
                                                       Var (Short «v67»)]])
                                                (Con NONE
                                                   [Con (SOME (Short «Lift»))
                                                      [Con (SOME (Long «Ast» (Short «If»)))
                                                         [Var (Short «v84»); Var (Short «v83»); Var (Short «v82»)];
                                                       Var (Short «v66»);
                                                       App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                       Con (SOME (Short «::»))
                                                         [Var (Short «v80»);
                                                          Con (SOME (Short «::»))
                                                            [Var (Short «v75»);
                                                             Con (SOME (Short «::»))
                                                               [Var (Short «v70»); Con (SOME (Short «[]»)) []]]]];
                                                    Con NONE
                                                      [App Opapp
                                                         [App Opapp [Var (Short «max»); Var (Short «v78»)];
                                                          App Opapp
                                                            [App Opapp [Var (Short «max»); Var (Short «v73»)];
                                                             Var (Short «v68»)]]; Var (Short «v66»)]]))])]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v97»; Pvar «v96»],
             Let (SOME «v95»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v97»)])
               (Mat (Var (Short «v95»))
                  [(Pcon NONE [Pvar «v94»; Pvar «v93»],
                    Mat (Var (Short «v93»))
                      [(Pcon NONE [Pvar «v92»; Pvar «v91»],
                        Let (SOME «v90»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_pes»); Var (Short «v142»)];
                              Var (Short «v96»)])
                          (Mat (Var (Short «v90»))
                             [(Pcon NONE [Pvar «v89»; Pvar «v88»],
                               Mat (Var (Short «v88»))
                                 [(Pcon NONE [Pvar «v87»; Pvar «v86»],
                                   Let (SOME «v85»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v91»)];
                                         Var (Short «v86»)])
                                     (Con NONE
                                        [Con (SOME (Short «Lift»))
                                           [Con (SOME (Long «Ast» (Short «Mat»))) [Var (Short «v97»); Var (Short «v96»)];
                                            Var (Short «v85»);
                                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                            Con (SOME (Short «::»)) [Var (Short «v94»); Var (Short «v89»)]];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v92»)]; Var (Short «v87»)];
                                            Var (Short «v85»)]]))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v114»; Pvar «v113»; Pvar «v112»],
             Let (SOME «v111»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v113»)])
               (Mat (Var (Short «v111»))
                  [(Pcon NONE [Pvar «v110»; Pvar «v109»],
                    Mat (Var (Short «v109»))
                      [(Pcon NONE [Pvar «v108»; Pvar «v107»],
                        Let (SOME «v106»)
                          (App Opapp
                             [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                              Var (Short «v112»)])
                          (Mat (Var (Short «v106»))
                             [(Pcon NONE [Pvar «v105»; Pvar «v104»],
                               Mat (Var (Short «v104»))
                                 [(Pcon NONE [Pvar «v103»; Pvar «v102»],
                                   Let (SOME «v100»)
                                     (App Opapp
                                        [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v107»)];
                                         Mat (Var (Short «v114»))
                                           [(Pcon (SOME (Short «None»)) [],Var (Short «v102»));
                                            (Pcon (SOME (Short «Some»)) [Pvar «v101»],
                                             App Opapp
                                               [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v102»)];
                                                Var (Short «v101»)])]])
                                     (Let (SOME «v98»)
                                        (Mat (Var (Short «v114»))
                                           [(Pcon (SOME (Short «None»)) [],
                                             App Opapp
                                               [App Opapp [Var (Short «max»); Var (Short «v108»)]; Var (Short «v103»)]);
                                            (Pcon (SOME (Short «Some»)) [Pvar «v99»],
                                             App Opapp
                                               [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v99»)];
                                                App Opapp
                                                  [App Opapp [Var (Short «max»); Var (Short «v108»)];
                                                   Var (Short «v103»)]])])
                                        (Con NONE
                                           [Con (SOME (Short «Lift»))
                                              [Con (SOME (Long «Ast» (Short «Let»)))
                                                 [Var (Short «v114»); Var (Short «v113»); Var (Short «v112»)];
                                               Var (Short «v100»);
                                               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                               Con (SOME (Short «::»))
                                                 [Var (Short «v110»);
                                                  Con (SOME (Short «::»))
                                                    [Var (Short «v105»); Con (SOME (Short «[]»)) []]]];
                                            Con NONE [Var (Short «v98»); Var (Short «v100»)]])))])]))])]));
            (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v128»; Pvar «v127»],
             Let (SOME «v126»)
               (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v128»)])
               (Let (SOME «v125»)
                  (App Opapp
                     [App Opapp [Var (Short «source_lift_consts_annotate_funs»); Var (Short «v142»)];
                      Var (Short «v128»)])
                  (Mat (Var (Short «v125»))
                     [(Pcon NONE [Pvar «v124»; Pvar «v123»],
                       Mat (Var (Short «v123»))
                         [(Pcon NONE [Pvar «v122»; Pvar «v121»],
                           Let (SOME «v120»)
                             (App Opapp
                                [App Opapp [Var (Short «source_lift_consts_delete_all»); Var (Short «v126»)];
                                 Var (Short «v121»)])
                             (Let (SOME «v119»)
                                (App Opapp
                                   [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)];
                                    Var (Short «v127»)])
                                (Mat (Var (Short «v119»))
                                   [(Pcon NONE [Pvar «v118»; Pvar «v117»],
                                     Mat (Var (Short «v117»))
                                       [(Pcon NONE [Pvar «v116»; Pvar «v115»],
                                         Con NONE
                                           [Con (SOME (Short «Lift»))
                                              [Con (SOME (Long «Ast» (Short «Letrec»)))
                                                 [Var (Short «v128»); Var (Short «v127»)]; Var (Short «v120»);
                                               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                               Con (SOME (Short «::»)) [Var (Short «v118»); Var (Short «v124»)]];
                                            Con NONE
                                              [App Opapp
                                                 [App Opapp
                                                    [Var (Short «source_lift_consts_bump_all»); Var (Short «v126»)];
                                                  App Opapp
                                                    [App Opapp [Var (Short «max»); Var (Short «v122»)];
                                                     Var (Short «v116»)]];
                                               App Opapp
                                                 [App Opapp
                                                    [Var (Short «source_lift_consts_delete_all»); Var (Short «v126»)];
                                                  App Opapp
                                                    [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v115»)];
                                                     Var (Short «v121»)]]]])])])))])])));
            (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v130»; Pvar «v129»],
             App Opapp
               [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v130»)]);
            (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v132»; Pvar «v131»],
             App Opapp
               [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v132»)]);
            (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v134»; Pvar «v133»],
             Con NONE
               [Con (SOME (Short «Lift»))
                  [Con (SOME (Long «Ast» (Short «Open»))) [Var (Short «v134»); Var (Short «v133»)];
                   Var (Short «source_lift_consts_str_empty»);
                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []];
                Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v141»; Pvar «v140»],
             Let (SOME «v139»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v142»)]; Var (Short «v141»)])
               (Mat (Var (Short «v139»))
                  [(Pcon NONE [Pvar «v138»; Pvar «v137»],
                    Mat (Var (Short «v137»))
                      [(Pcon NONE [Pvar «v136»; Pvar «v135»],
                        Con NONE
                          [Con (SOME (Short «Lift»))
                             [Con (SOME (Long «Ast» (Short «Assert»))) [Var (Short «v141»); Var (Short «v140»)];
                              Var (Short «v135»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                              Con (SOME (Short «::»)) [Var (Short «v138»); Con (SOME (Short «[]»)) []]];
                           Con NONE [Var (Short «v136»); Var (Short «v135»)]])])]))]));
     («source_lift_consts_annotate_exps»,«v13»,
      Fun «v14»
        (Mat (Var (Short «v14»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Con (SOME (Short «[]»)) []; Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
             Let (SOME «v10»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v13»)]; Var (Short «v12»)])
               (Mat (Var (Short «v10»))
                  [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                    Mat (Var (Short «v8»))
                      [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                        If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v11»)])
                          (Con NONE
                             [Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []];
                              Con NONE [Var (Short «v7»); Var (Short «v6»)]])
                          (Let (SOME «v5»)
                             (App Opapp
                                [App Opapp [Var (Short «source_lift_consts_annotate_exps»); Var (Short «v13»)];
                                 Var (Short «v11»)])
                             (Mat (Var (Short «v5»))
                                [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                  Mat (Var (Short «v3»))
                                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                      Con NONE
                                        [Con (SOME (Short «::»)) [Var (Short «v9»); Var (Short «v4»)];
                                         Con NONE
                                           [App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v7»)]; Var (Short «v2»)];
                                            App Opapp
                                              [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v6»)];
                                               Var (Short «v1»)]]])])])))])]))]));
     («source_lift_consts_annotate_pes»,«v16»,
      Fun «v17»
        (Mat (Var (Short «v17»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Con (SOME (Short «[]»)) []; Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
             Mat (Var (Short «v15»))
               [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                 Let (SOME «v11»)
                   (App Opapp
                      [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v16»)]; Var (Short «v12»)])
                   (Mat (Var (Short «v11»))
                      [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                        Mat (Var (Short «v9»))
                          [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                            Let (SOME «v6»)
                              (App Opapp
                                 [App Opapp
                                    [Var (Short «source_lift_consts_delete_all»);
                                     App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v13»)]]; Var (Short «v7»)])
                              (Let (SOME «v5»)
                                 (App Opapp
                                    [App Opapp [Var (Short «source_lift_consts_annotate_pes»); Var (Short «v16»)];
                                     Var (Short «v14»)])
                                 (Mat (Var (Short «v5»))
                                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                      Mat (Var (Short «v3»))
                                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                          Con NONE
                                            [Con (SOME (Short «::»)) [Var (Short «v10»); Var (Short «v4»)];
                                             Con NONE
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Short «max»);
                                                      App Opapp
                                                        [App Opapp
                                                           [Var (Short «source_lift_consts_bump_pat»); Var (Short «v8»)];
                                                         Var (Short «v13»)]]; Var (Short «v2»)];
                                                App Opapp
                                                  [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v6»)];
                                                   Var (Short «v1»)]]])])])))])]))])]));
     («source_lift_consts_annotate_funs»,«v18»,
      Fun «v19»
        (Mat (Var (Short «v19»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Con (SOME (Short «[]»)) []; Con NONE [Lit (IntLit 0); Var (Short «source_lift_consts_str_empty»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],
             Mat (Var (Short «v17»))
               [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                 Mat (Var (Short «v14»))
                   [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                     Let (SOME «v11»)
                       (App Opapp
                          [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Var (Short «v18»)];
                           Var (Short «v12»)])
                       (Mat (Var (Short «v11»))
                          [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                            Mat (Var (Short «v9»))
                              [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                Let (SOME «v6»)
                                  (App Opapp
                                     [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v7»)];
                                      Var (Short «v13»)])
                                  (Let (SOME «v5»)
                                     (App Opapp
                                        [App Opapp [Var (Short «source_lift_consts_annotate_funs»); Var (Short «v18»)];
                                         Var (Short «v16»)])
                                     (Mat (Var (Short «v5»))
                                        [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                          Mat (Var (Short «v3»))
                                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                              Con NONE
                                                [Con (SOME (Short «::»)) [Var (Short «v10»); Var (Short «v4»)];
                                                 Con NONE
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Short «max»);
                                                          App Opapp
                                                            [App Opapp
                                                               [Var (Short «source_lift_consts_bump»);
                                                                Var (Short «v15»)];
                                                             App Opapp
                                                               [App Opapp
                                                                  [Var (Short «source_lift_consts_bump»);
                                                                   Var (Short «v13»)]; Var (Short «v8»)]]];
                                                       Var (Short «v2»)];
                                                    App Opapp
                                                      [App Opapp [Var (Long «Map» (Short «union»)); Var (Short «v6»)];
                                                       Var (Short «v1»)]]])])])))])]))])])]))]
    «source_lift_consts_annotate_pes» -/
def source_lift_consts_annotate_pes_v : v :=
  Recclosure (merge_env from_cakeProg_env_109 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_annotate_exp"), implode (lit "v142"),
        Fun (implode (lit "v143"))
          (Mat (Ident («namespace».Short (implode (lit "v143"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                  [Pvar (implode (lit "v6"))],
                Let (some (implode (lit "v5")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Raise")))))
                                        [Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v1"))),
                                      App (Test (Compare Lt) IntT)
                                        [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]])])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                  [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                Let (some (implode (lit "v17")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v19")))])
                  (Mat (Ident («namespace».Short (implode (lit "v17"))))
                    [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                        Mat (Ident («namespace».Short (implode (lit "v15"))))
                          [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                              Let (some (implode (lit "v12")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_pes"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v18")))])
                                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                                  [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                      Mat (Ident («namespace».Short (implode (lit "v10"))))
                                        [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                            Let (some (implode (lit "v7")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                  Ident («namespace».Short (implode (lit "v8")))])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Handle")))))
                                                        [Ident («namespace».Short (implode (lit "v19"))),
                                                          Ident («namespace».Short (implode (lit "v18")))],
                                                      Ident («namespace».Short (implode (lit "v7"))),
                                                      App (Test (Compare Lt) IntT)
                                                        [ast.Lit (IntLit (int_of_num 0)),
                                                          ast.Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v16"))),
                                                          Ident («namespace».Short (implode (lit "v11")))]],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v14")))],
                                                          Ident («namespace».Short (implode (lit "v9")))],
                                                      Ident («namespace».Short (implode (lit "v7")))]]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                  [Pvar (implode (lit "v20"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Lift"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                          [Ident («namespace».Short (implode (lit "v20")))],
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty"))),
                        App (Test (Compare Leq) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                Let (some (implode (lit "v25")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exps"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v26")))])
                  (Mat (Ident («namespace».Short (implode (lit "v25"))))
                    [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                        Mat (Ident («namespace».Short (implode (lit "v23"))))
                          [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Con")))))
                                        [Ident («namespace».Short (implode (lit "v27"))),
                                          Ident («namespace».Short (implode (lit "v26")))],
                                      Ident («namespace».Short (implode (lit "v21"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "all")))),
                                              Ident
                                                («namespace».Short (implode (lit "source_lift_consts_tree_value")))],
                                          Ident («namespace».Short (implode (lit "v24")))],
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v22"))),
                                      Ident («namespace».Short (implode (lit "v21")))]])])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [Pvar (implode (lit "v36"))],
                Let (some (implode (lit "v32")))
                  (Mat (Ident («namespace».Short (implode (lit "v36"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Pvar (implode (lit "v33"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "fupdate"))),
                                Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))],
                            Con none [Ident («namespace».Short (implode (lit "v33"))), Con none []]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                          [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty"))))])
                  (Let (some (implode (lit "v28")))
                    (Mat (Ident («namespace».Short (implode (lit "v36"))))
                      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                            [Pvar (implode (lit "v29"))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_lift_consts_bump"))),
                                  Ident («namespace».Short (implode (lit "v29")))],
                              ast.Lit (IntLit (int_of_num 0))]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                            [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                          ast.Lit (IntLit (int_of_num 0)))])
                    (Con none
                      [Con (some («namespace».Short (implode (lit "Lift"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Ident («namespace».Short (implode (lit "v36")))],
                            Ident («namespace».Short (implode (lit "v32"))),
                            App (Test (Compare Lt) IntT)
                              [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con none
                          [Ident («namespace».Short (implode (lit "v28"))),
                            Ident («namespace».Short (implode (lit "v32")))]]))),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                Let (some (implode (lit "v42")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v43")))])
                  (Mat (Ident («namespace».Short (implode (lit "v42"))))
                    [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                        Mat (Ident («namespace».Short (implode (lit "v40"))))
                          [(Pcon none [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                              Let (some (implode (lit "v37")))
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Map"))
                                            («namespace».Short (implode (lit "delete")))),
                                        Ident («namespace».Short (implode (lit "v38")))],
                                    Ident («namespace».Short (implode (lit "v44")))])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "Lift"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Fun")))))
                                          [Ident («namespace».Short (implode (lit "v44"))),
                                            Ident («namespace».Short (implode (lit "v43")))],
                                        Ident («namespace».Short (implode (lit "v37"))),
                                        App (Test (Compare Leq) IntT)
                                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v41"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con none
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_lift_consts_bump"))),
                                                Ident («namespace».Short (implode (lit "v44")))],
                                            Ident («namespace».Short (implode (lit "v39")))],
                                        Ident («namespace».Short (implode (lit "v37")))]]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                Let (some (implode (lit "v49")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exps"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v50")))])
                  (Mat (Ident («namespace».Short (implode (lit "v49"))))
                    [(Pcon none [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                        Mat (Ident («namespace».Short (implode (lit "v47"))))
                          [(Pcon none [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "App")))))
                                        [Ident («namespace».Short (implode (lit "v51"))),
                                          Ident («namespace».Short (implode (lit "v50")))],
                                      Ident («namespace».Short (implode (lit "v45"))),
                                      App (Test (Compare Lt) IntT)
                                        [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "v48")))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v46"))),
                                      Ident («namespace».Short (implode (lit "v45")))]])])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                  [Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                Let (some (implode (lit "v62")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v64")))])
                  (Mat (Ident («namespace».Short (implode (lit "v62"))))
                    [(Pcon none [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                        Mat (Ident («namespace».Short (implode (lit "v60"))))
                          [(Pcon none [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                              Let (some (implode (lit "v57")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v63")))])
                                (Mat (Ident («namespace».Short (implode (lit "v57"))))
                                  [(Pcon none [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                                      Mat (Ident («namespace».Short (implode (lit "v55"))))
                                        [(Pcon none [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                            Let (some (implode (lit "v52")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v58")))],
                                                  Ident («namespace».Short (implode (lit "v53")))])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Log")))))
                                                        [Ident («namespace».Short (implode (lit "v65"))),
                                                          Ident («namespace».Short (implode (lit "v64"))),
                                                          Ident («namespace».Short (implode (lit "v63")))],
                                                      Ident («namespace».Short (implode (lit "v52"))),
                                                      App (Test (Compare Lt) IntT)
                                                        [ast.Lit (IntLit (int_of_num 0)),
                                                          ast.Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v61"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v56"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v59")))],
                                                          Ident («namespace».Short (implode (lit "v54")))],
                                                      Ident («namespace».Short (implode (lit "v52")))]]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                  [Pvar (implode (lit "v84")), Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                Let (some (implode (lit "v81")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v84")))])
                  (Mat (Ident («namespace».Short (implode (lit "v81"))))
                    [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                        Mat (Ident («namespace».Short (implode (lit "v79"))))
                          [(Pcon none [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                              Let (some (implode (lit "v76")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v83")))])
                                (Mat (Ident («namespace».Short (implode (lit "v76"))))
                                  [(Pcon none [Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                                      Mat (Ident («namespace».Short (implode (lit "v74"))))
                                        [(Pcon none [Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                                            Let (some (implode (lit "v71")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_annotate_exp"))),
                                                      Ident («namespace».Short (implode (lit "v142")))],
                                                  Ident («namespace».Short (implode (lit "v82")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v71"))))
                                                [(Pcon none [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v69"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                                                          Let (some (implode (lit "v66")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "Map"))
                                                                        («namespace».Short (implode (lit "union")))),
                                                                    Ident («namespace».Short (implode (lit "v77")))],
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "Map"))
                                                                            («namespace».Short
                                                                              (implode (lit "union")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v72")))],
                                                                    Ident («namespace».Short (implode (lit "v67")))]])
                                                            (Con none
                                                              [Con (some («namespace».Short (implode (lit "Lift"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "If")))))
                                                                      [Ident («namespace».Short (implode (lit "v84"))),
                                                                        Ident («namespace».Short (implode (lit "v83"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v82")))],
                                                                    Ident («namespace».Short (implode (lit "v66"))),
                                                                    App (Test (Compare Lt) IntT)
                                                                      [ast.Lit (IntLit (int_of_num 0)),
                                                                        ast.Lit (IntLit (int_of_num 0))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v80"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v75"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v70"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]]],
                                                                Con none
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "max"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v78")))],
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "max"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v73")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v68")))]],
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "v66")))]]))])]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Pvar (implode (lit "v97")), Pvar (implode (lit "v96"))],
                Let (some (implode (lit "v95")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v97")))])
                  (Mat (Ident («namespace».Short (implode (lit "v95"))))
                    [(Pcon none [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                        Mat (Ident («namespace».Short (implode (lit "v93"))))
                          [(Pcon none [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                              Let (some (implode (lit "v90")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_pes"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v96")))])
                                (Mat (Ident («namespace».Short (implode (lit "v90"))))
                                  [(Pcon none [Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                                      Mat (Ident («namespace».Short (implode (lit "v88"))))
                                        [(Pcon none [Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                                            Let (some (implode (lit "v85")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v91")))],
                                                  Ident («namespace».Short (implode (lit "v86")))])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Mat")))))
                                                        [Ident («namespace».Short (implode (lit "v97"))),
                                                          Ident («namespace».Short (implode (lit "v96")))],
                                                      Ident («namespace».Short (implode (lit "v85"))),
                                                      App (Test (Compare Lt) IntT)
                                                        [ast.Lit (IntLit (int_of_num 0)),
                                                          ast.Lit (IntLit (int_of_num 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v94"))),
                                                          Ident («namespace».Short (implode (lit "v89")))]],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v92")))],
                                                          Ident («namespace».Short (implode (lit "v87")))],
                                                      Ident («namespace».Short (implode (lit "v85")))]]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Pvar (implode (lit "v114")), Pvar (implode (lit "v113")), Pvar (implode (lit "v112"))],
                Let (some (implode (lit "v111")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v113")))])
                  (Mat (Ident («namespace».Short (implode (lit "v111"))))
                    [(Pcon none [Pvar (implode (lit "v110")), Pvar (implode (lit "v109"))],
                        Mat (Ident («namespace».Short (implode (lit "v109"))))
                          [(Pcon none [Pvar (implode (lit "v108")), Pvar (implode (lit "v107"))],
                              Let (some (implode (lit "v106")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                        Ident («namespace».Short (implode (lit "v142")))],
                                    Ident («namespace».Short (implode (lit "v112")))])
                                (Mat (Ident («namespace».Short (implode (lit "v106"))))
                                  [(Pcon none [Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
                                      Mat (Ident («namespace».Short (implode (lit "v104"))))
                                        [(Pcon none [Pvar (implode (lit "v103")), Pvar (implode (lit "v102"))],
                                            Let (some (implode (lit "v100")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "Map"))
                                                          («namespace».Short (implode (lit "union")))),
                                                      Ident («namespace».Short (implode (lit "v107")))],
                                                  Mat (Ident («namespace».Short (implode (lit "v114"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                        Ident («namespace».Short (implode (lit "v102")))),
                                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                          [Pvar (implode (lit "v101"))],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "Map"))
                                                                    («namespace».Short (implode (lit "delete")))),
                                                                Ident («namespace».Short (implode (lit "v102")))],
                                                            Ident («namespace».Short (implode (lit "v101")))])]])
                                              (Let (some (implode (lit "v98")))
                                                (Mat (Ident («namespace».Short (implode (lit "v114"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v108")))],
                                                          Ident («namespace».Short (implode (lit "v103")))]),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v99"))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_bump"))),
                                                              Ident («namespace».Short (implode (lit "v99")))],
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "max"))),
                                                                  Ident («namespace».Short (implode (lit "v108")))],
                                                              Ident («namespace».Short (implode (lit "v103")))]])])
                                                (Con none
                                                  [Con (some («namespace».Short (implode (lit "Lift"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Ident («namespace».Short (implode (lit "v114"))),
                                                            Ident («namespace».Short (implode (lit "v113"))),
                                                            Ident («namespace».Short (implode (lit "v112")))],
                                                        Ident («namespace».Short (implode (lit "v100"))),
                                                        App (Test (Compare Lt) IntT)
                                                          [ast.Lit (IntLit (int_of_num 0)),
                                                            ast.Lit (IntLit (int_of_num 0))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v110"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v105"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]],
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v98"))),
                                                        Ident («namespace».Short (implode (lit "v100")))]])))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                  [Pvar (implode (lit "v128")), Pvar (implode (lit "v127"))],
                Let (some (implode (lit "v126")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Ident («namespace».Short (implode (lit "fst")))],
                      Ident («namespace».Short (implode (lit "v128")))])
                  (Let (some (implode (lit "v125")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_funs"))),
                            Ident («namespace».Short (implode (lit "v142")))],
                        Ident («namespace».Short (implode (lit "v128")))])
                    (Mat (Ident («namespace».Short (implode (lit "v125"))))
                      [(Pcon none [Pvar (implode (lit "v124")), Pvar (implode (lit "v123"))],
                          Mat (Ident («namespace».Short (implode (lit "v123"))))
                            [(Pcon none [Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))],
                                Let (some (implode (lit "v120")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                          Ident («namespace».Short (implode (lit "v126")))],
                                      Ident («namespace».Short (implode (lit "v121")))])
                                  (Let (some (implode (lit "v119")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                            Ident («namespace».Short (implode (lit "v142")))],
                                        Ident («namespace».Short (implode (lit "v127")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v119"))))
                                      [(Pcon none [Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                                          Mat (Ident («namespace».Short (implode (lit "v117"))))
                                            [(Pcon none [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "Lift"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Letrec")))))
                                                          [Ident («namespace».Short (implode (lit "v128"))),
                                                            Ident («namespace».Short (implode (lit "v127")))],
                                                        Ident («namespace».Short (implode (lit "v120"))),
                                                        App (Test (Compare Lt) IntT)
                                                          [ast.Lit (IntLit (int_of_num 0)),
                                                            ast.Lit (IntLit (int_of_num 0))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v124")))]],
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_bump_all"))),
                                                                Ident («namespace».Short (implode (lit "v126")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "max"))),
                                                                    Ident («namespace».Short (implode (lit "v122")))],
                                                                Ident («namespace».Short (implode (lit "v116")))]],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_delete_all"))),
                                                                Ident («namespace».Short (implode (lit "v126")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "Map"))
                                                                        («namespace».Short (implode (lit "union")))),
                                                                    Ident («namespace».Short (implode (lit "v115")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v121")))]]]])])])))])]))),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                  [Pvar (implode (lit "v130")), Pvar (implode (lit "v129"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                        Ident («namespace».Short (implode (lit "v142")))],
                    Ident («namespace».Short (implode (lit "v130")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                  [Pvar (implode (lit "v132")), Pvar (implode (lit "v131"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                        Ident («namespace».Short (implode (lit "v142")))],
                    Ident («namespace».Short (implode (lit "v132")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                  [Pvar (implode (lit "v134")), Pvar (implode (lit "v133"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Lift"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                          [Ident («namespace».Short (implode (lit "v134"))),
                            Ident («namespace».Short (implode (lit "v133")))],
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty"))),
                        App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                  [Pvar (implode (lit "v141")), Pvar (implode (lit "v140"))],
                Let (some (implode (lit "v139")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v142")))],
                      Ident («namespace».Short (implode (lit "v141")))])
                  (Mat (Ident («namespace».Short (implode (lit "v139"))))
                    [(Pcon none [Pvar (implode (lit "v138")), Pvar (implode (lit "v137"))],
                        Mat (Ident («namespace».Short (implode (lit "v137"))))
                          [(Pcon none [Pvar (implode (lit "v136")), Pvar (implode (lit "v135"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Lift"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Assert")))))
                                        [Ident («namespace».Short (implode (lit "v141"))),
                                          Ident («namespace».Short (implode (lit "v140")))],
                                      Ident («namespace».Short (implode (lit "v135"))),
                                      App (Test (Compare Lt) IntT)
                                        [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v138"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v136"))),
                                      Ident («namespace».Short (implode (lit "v135")))]])])]))])),
      (implode (lit "source_lift_consts_annotate_exps"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Mat (Ident («namespace».Short (implode (lit "v14"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                Let (some (implode (lit "v10")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Ident («namespace».Short (implode (lit "v13")))],
                      Ident («namespace».Short (implode (lit "v12")))])
                  (Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        Mat (Ident («namespace».Short (implode (lit "v8"))))
                          [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                              ast.If
                                (App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "null")))),
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v9"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v7"))),
                                        Ident («namespace».Short (implode (lit "v6")))]])
                                (Let (some (implode (lit "v5")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exps"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v11")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v7")))],
                                                          Ident («namespace».Short (implode (lit "v2")))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "Map"))
                                                                  («namespace».Short (implode (lit "union")))),
                                                              Ident («namespace».Short (implode (lit "v6")))],
                                                          Ident
                                                            («namespace».Short (implode (lit "v1")))]]])])])))])]))])),
      (implode (lit "source_lift_consts_annotate_pes"), implode (lit "v16"),
        Fun (implode (lit "v17"))
          (Mat (Ident («namespace».Short (implode (lit "v17"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Mat (Ident («namespace».Short (implode (lit "v15"))))
                  [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Let (some (implode (lit "v11")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                Ident («namespace».Short (implode (lit "v16")))],
                            Ident («namespace».Short (implode (lit "v12")))])
                        (Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                    Let (some (implode (lit "v6")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                                  Ident («namespace».Short (implode (lit "v13")))]],
                                          Ident («namespace».Short (implode (lit "v7")))])
                                      (Let (some (implode (lit "v5")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "source_lift_consts_annotate_pes"))),
                                                Ident («namespace».Short (implode (lit "v16")))],
                                            Ident («namespace».Short (implode (lit "v14")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v10"))),
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        Con none
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "max"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "source_lift_consts_bump_pat"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v8")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v13")))]],
                                                                Ident («namespace».Short (implode (lit "v2")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "Map"))
                                                                        («namespace».Short (implode (lit "union")))),
                                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v1")))]]])])])))])]))])])),
      (implode (lit "source_lift_consts_annotate_funs"), implode (lit "v18"),
        Fun (implode (lit "v19"))
          (Mat (Ident («namespace».Short (implode (lit "v19"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [ast.Lit (IntLit (int_of_num 0)),
                        Ident («namespace».Short (implode (lit "source_lift_consts_str_empty")))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Mat (Ident («namespace».Short (implode (lit "v17"))))
                  [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                      Mat (Ident («namespace».Short (implode (lit "v14"))))
                        [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                            Let (some (implode (lit "v11")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Ident («namespace».Short (implode (lit "v12")))])
                              (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                    Mat (Ident («namespace».Short (implode (lit "v9"))))
                                      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                          Let (some (implode (lit "v6")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Map"))
                                                        («namespace».Short (implode (lit "delete")))),
                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                Ident («namespace».Short (implode (lit "v13")))])
                                            (Let (some (implode (lit "v5")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_annotate_funs"))),
                                                      Ident («namespace».Short (implode (lit "v18")))],
                                                  Ident («namespace».Short (implode (lit "v16")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                                  Ident («namespace».Short (implode (lit "v4")))],
                                                              Con none
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "max"))),
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_bump"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v15")))],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "source_lift_consts_bump"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v13")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v8")))]]],
                                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "Map"))
                                                                              («namespace».Short
                                                                                (implode (lit "union")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v6")))],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v1")))]]])])])))])]))])])]))]
    (implode (lit "source_lift_consts_annotate_pes"))

/- HOL4: from_cakeProg_env_110 =
  write «source_lift_consts_annotate_exp» source_lift_consts_annotate_exp_v
    (write «source_lift_consts_annotate_exps» source_lift_consts_annotate_exps_v
       (write «source_lift_consts_annotate_pes» source_lift_consts_annotate_pes_v
          (write «source_lift_consts_annotate_funs» source_lift_consts_annotate_funs_v from_cakeProg_env_109))) -/
def from_cakeProg_env_110 : sem_env v :=
  write (implode (lit "source_lift_consts_annotate_exp")) source_lift_consts_annotate_exp_v
    (write (implode (lit "source_lift_consts_annotate_exps")) source_lift_consts_annotate_exps_v
      (write (implode (lit "source_lift_consts_annotate_pes")) source_lift_consts_annotate_pes_v
        (write (implode (lit "source_lift_consts_annotate_funs")) source_lift_consts_annotate_funs_v
          from_cakeProg_env_109)))

/- HOL4: source_lift_consts_make_local_v =
  Closure (merge_env from_cakeProg_env_110 (merge_env from_flatProg_env_54 init_env)) «v2»
    (Fun «v1»
       (If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v2»)]) (Var (Short «v1»))
          (Con (SOME (Long «Ast» (Short «Dlocal»)))
             [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v2»)];
              Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]))) -/
def source_lift_consts_make_local_v : v :=
  Closure (merge_env from_cakeProg_env_110 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (ast.If
        (App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
            Ident («namespace».Short (implode (lit "v2")))])
        (Ident («namespace».Short (implode (lit "v1"))))
        (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                Ident («namespace».Short (implode (lit "v2")))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Ident («namespace».Short (implode (lit "v1"))),
                Con (some («namespace».Short (implode (lit "[]")))) []]])))

/- HOL4: from_cakeProg_env_111 =
  write «source_lift_consts_make_local» source_lift_consts_make_local_v from_cakeProg_env_110 -/
def from_cakeProg_env_111 : sem_env v :=
  write (implode (lit "source_lift_consts_make_local")) source_lift_consts_make_local_v from_cakeProg_env_110

/- HOL4: source_lift_consts_compile_dec_v =
  Recclosure (merge_env from_cakeProg_env_111 (merge_env from_flatProg_env_54 init_env))
    [(«source_lift_consts_compile_dec»,«v59»,
      Mat (Var (Short «v59»))
        [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v16»; Pvar «v15»; Pvar «v14»],
          If (App (Arith Not BoolT) [App Opapp [Var (Short «source_dce_no_open»); Var (Short «v14»)]])
            (Con (SOME (Long «Ast» (Short «Dlet»))) [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»)])
            (Let (SOME «v13»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Con (SOME (Short «[]»)) []];
                   Var (Short «v14»)])
               (Mat (Var (Short «v13»))
                  [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                    Mat (Var (Short «v11»))
                      [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                        Let (SOME «v8»)
                          (Con NONE
                             [App Opapp
                                [App Opapp [Var (Short «source_lift_consts_bump_pat»); Var (Short «v10»)];
                                 Var (Short «v15»)];
                              Con NONE
                                [Con (SOME (Short «[]»)) [];
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «source_lift_consts_bind_all»);
                                       App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v15»)]]; Var (Short «v9»)]]])
                          (Let (SOME «v7»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [Var (Short «source_lift_consts_lower_exp»);
                                             Con (SOME (Short «Keepvalue»)) []];
                                          Var (Short «source_lift_consts_str_empty»)]; Var (Short «fempty»)];
                                    Var (Short «v8»)]; Var (Short «v12»)])
                             (Mat (Var (Short «v7»))
                                [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                  Mat (Var (Short «v5»))
                                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                      Mat (Var (Short «v3»))
                                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                          App Opapp
                                            [App Opapp [Var (Short «source_lift_consts_make_local»); Var (Short «v2»)];
                                             Con (SOME (Long «Ast» (Short «Dlet»)))
                                               [Var (Short «v16»); Var (Short «v15»); Var (Short «v6»)]])])])])))])])));
         (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v42»; Pvar «v41»],
          If
            (App (Arith Not BoolT)
               [App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v21»
                        (Mat (Var (Short «v21»))
                           [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                             Mat (Var (Short «v19»))
                               [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                                 App Opapp [Var (Short «source_dce_no_open»); Var (Short «v17»)])])])];
                   Var (Short «v41»)]])
            (Con (SOME (Long «Ast» (Short «Dletrec»))) [Var (Short «v42»); Var (Short «v41»)])
            (Let (SOME «v40»)
               (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v41»)])
               (Let (SOME «v39»)
                  (App Opapp
                     [App Opapp [Var (Short «source_lift_consts_annotate_funs»); Con (SOME (Short «[]»)) []];
                      Var (Short «v41»)])
                  (Mat (Var (Short «v39»))
                     [(Pcon NONE [Pvar «v38»; Pvar «v37»],
                       Mat (Var (Short «v37»))
                         [(Pcon NONE [Pvar «v36»; Pvar «v35»],
                           Let (SOME «v34»)
                             (Con NONE
                                [Var (Short «v36»);
                                 Con NONE
                                   [Con (SOME (Short «[]»)) [];
                                    App Opapp
                                      [App Opapp [Var (Short «source_lift_consts_bind_all»); Var (Short «v40»)];
                                       Var (Short «v35»)]]])
                             (Let (SOME «v28»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «source_lift_consts_lift_funs»);
                                                App Opapp
                                                  [App Opapp
                                                     [Var (Short «source_lift_consts_bind_all»); Var (Short «v40»)];
                                                   Var (Short «source_lift_consts_str_empty»)]]; Var (Short «fempty»)];
                                          Var (Short «v34»)];
                                       App Opapp
                                         [App Opapp
                                            [Var (Long «List» (Short «map»));
                                             Fun «v33»
                                               (Mat (Var (Short «v33»))
                                                  [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                                                    Mat (Var (Short «v31»))
                                                      [(Pcon NONE [Pvar «v30»; Pvar «v29»],
                                                        Con NONE [Var (Short «v32»); Var (Short «v30»)])])])];
                                          Var (Short «v41»)]]; Var (Short «v38»)])
                                (Mat (Var (Short «v28»))
                                   [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                                     Mat (Var (Short «v26»))
                                       [(Pcon NONE [Pvar «v25»; Pvar «v24»],
                                         Mat (Var (Short «v24»))
                                           [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                                             App Opapp
                                               [App Opapp
                                                  [Var (Short «source_lift_consts_make_local»); Var (Short «v23»)];
                                                Con (SOME (Long «Ast» (Short «Dletrec»)))
                                                  [Var (Short «v42»); Var (Short «v27»)]])])])])))])]))));
         (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v44»; Pvar «v43»],
          Con (SOME (Long «Ast» (Short «Dtype»))) [Var (Short «v44»); Var (Short «v43»)]);
         (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»],
          Con (SOME (Long «Ast» (Short «Dtabbrev»)))
            [Var (Short «v48»); Var (Short «v47»); Var (Short «v46»); Var (Short «v45»)]);
         (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v51»; Pvar «v50»; Pvar «v49»],
          Con (SOME (Long «Ast» (Short «Dexn»))) [Var (Short «v51»); Var (Short «v50»); Var (Short «v49»)]);
         (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v53»; Pvar «v52»],
          Con (SOME (Long «Ast» (Short «Dmod»)))
            [Var (Short «v53»); App Opapp [Var (Short «source_lift_consts_compile_decs»); Var (Short «v52»)]]);
         (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v55»; Pvar «v54»],
          Con (SOME (Long «Ast» (Short «Dlocal»)))
            [App Opapp [Var (Short «source_lift_consts_compile_decs»); Var (Short «v55»)];
             App Opapp [Var (Short «source_lift_consts_compile_decs»); Var (Short «v54»)]]);
         (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v56»],
          Con (SOME (Long «Ast» (Short «Denv»))) [Var (Short «v56»)]);
         (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v58»; Pvar «v57»],
          Con (SOME (Long «Ast» (Short «Dopen»))) [Var (Short «v58»); Var (Short «v57»)])]);
     («source_lift_consts_compile_decs»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «source_lift_consts_compile_dec»); Var (Short «v2»)];
             App Opapp [Var (Short «source_lift_consts_compile_decs»); Var (Short «v1»)]])])]
    «source_lift_consts_compile_dec» -/
def source_lift_consts_compile_dec_v : v :=
  Recclosure (merge_env from_cakeProg_env_111 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_compile_dec"), implode (lit "v59"),
        Mat (Ident («namespace».Short (implode (lit "v59"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              ast.If
                (App (Arith ast.Not BoolT)
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_dce_no_open"))),
                        Ident («namespace».Short (implode (lit "v14")))]])
                (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                  [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                    Ident («namespace».Short (implode (lit "v14")))])
                (Let (some (implode (lit "v13")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Ident («namespace».Short (implode (lit "v14")))])
                  (Mat (Ident («namespace».Short (implode (lit "v13"))))
                    [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                        Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Let (some (implode (lit "v8")))
                                (Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pat"))),
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        Ident («namespace».Short (implode (lit "v15")))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_lift_consts_bind_all"))),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                                    Ident («namespace».Short (implode (lit "v15")))]],
                                            Ident («namespace».Short (implode (lit "v9")))]]])
                                (Let (some (implode (lit "v7")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_lower_exp"))),
                                                      Con (some («namespace».Short (implode (lit "Keepvalue")))) []],
                                                  Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_str_empty")))],
                                              Ident («namespace».Short (implode (lit "fempty")))],
                                          Ident («namespace».Short (implode (lit "v8")))],
                                      Ident («namespace».Short (implode (lit "v12")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v7"))))
                                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_make_local"))),
                                                            Ident («namespace».Short (implode (lit "v2")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Dlet")))))
                                                          [Ident («namespace».Short (implode (lit "v16"))),
                                                            Ident («namespace».Short (implode (lit "v15"))),
                                                            Ident
                                                              («namespace».Short (implode (lit "v6")))]])])])])))])]))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
              ast.If
                (App (Arith ast.Not BoolT)
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                            Fun (implode (lit "v21"))
                              (Mat (Ident («namespace».Short (implode (lit "v21"))))
                                [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                    Mat (Ident («namespace».Short (implode (lit "v19"))))
                                      [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "source_dce_no_open"))),
                                              Ident («namespace».Short (implode (lit "v17")))])])])],
                        Ident («namespace».Short (implode (lit "v41")))]])
                (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                  [Ident («namespace».Short (implode (lit "v42"))), Ident («namespace».Short (implode (lit "v41")))])
                (Let (some (implode (lit "v40")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Ident («namespace».Short (implode (lit "fst")))],
                      Ident («namespace».Short (implode (lit "v41")))])
                  (Let (some (implode (lit "v39")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_funs"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Ident («namespace».Short (implode (lit "v41")))])
                    (Mat (Ident («namespace».Short (implode (lit "v39"))))
                      [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                          Mat (Ident («namespace».Short (implode (lit "v37"))))
                            [(Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                                Let (some (implode (lit "v34")))
                                  (Con none
                                    [Ident («namespace».Short (implode (lit "v36"))),
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                          App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_bind_all"))),
                                                  Ident («namespace».Short (implode (lit "v40")))],
                                              Ident («namespace».Short (implode (lit "v35")))]]])
                                  (Let (some (implode (lit "v28")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_lift_funs"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_bind_all"))),
                                                                Ident («namespace».Short (implode (lit "v40")))],
                                                            Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_str_empty")))]],
                                                    Ident («namespace».Short (implode (lit "fempty")))],
                                                Ident («namespace».Short (implode (lit "v34")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    Fun (implode (lit "v33"))
                                                      (Mat (Ident («namespace».Short (implode (lit "v33"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v31"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v30")),
                                                                      Pvar (implode (lit "v29"))],
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v32"))),
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v30")))])])])],
                                                Ident («namespace».Short (implode (lit "v41")))]],
                                        Ident («namespace».Short (implode (lit "v38")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v28"))))
                                      [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                          Mat (Ident («namespace».Short (implode (lit "v26"))))
                                            [(Pcon none [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                                Mat (Ident («namespace».Short (implode (lit "v24"))))
                                                  [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_make_local"))),
                                                              Ident («namespace».Short (implode (lit "v23")))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Dletrec")))))
                                                            [Ident («namespace».Short (implode (lit "v42"))),
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit "v27")))]])])])])))])])))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                [Ident («namespace».Short (implode (lit "v44"))), Ident («namespace».Short (implode (lit "v43")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46")),
                  Pvar (implode (lit "v45"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                [Ident («namespace».Short (implode (lit "v48"))), Ident («namespace».Short (implode (lit "v47"))),
                  Ident («namespace».Short (implode (lit "v46"))), Ident («namespace».Short (implode (lit "v45")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                [Ident («namespace».Short (implode (lit "v51"))), Ident («namespace».Short (implode (lit "v50"))),
                  Ident («namespace».Short (implode (lit "v49")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                [Ident («namespace».Short (implode (lit "v53"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_lift_consts_compile_decs"))),
                      Ident («namespace».Short (implode (lit "v52")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_lift_consts_compile_decs"))),
                      Ident («namespace».Short (implode (lit "v55")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_lift_consts_compile_decs"))),
                      Ident («namespace».Short (implode (lit "v54")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                [Pvar (implode (lit "v56"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                [Ident («namespace».Short (implode (lit "v56")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                [Ident («namespace».Short (implode (lit "v58"))), Ident («namespace».Short (implode (lit "v57")))])]),
      (implode (lit "source_lift_consts_compile_decs"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_lift_consts_compile_dec"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_lift_consts_compile_decs"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "source_lift_consts_compile_dec"))

/- HOL4: source_lift_consts_compile_decs_v =
  Recclosure (merge_env from_cakeProg_env_111 (merge_env from_flatProg_env_54 init_env))
    [(«source_lift_consts_compile_dec»,«v59»,
      Mat (Var (Short «v59»))
        [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v16»; Pvar «v15»; Pvar «v14»],
          If (App (Arith Not BoolT) [App Opapp [Var (Short «source_dce_no_open»); Var (Short «v14»)]])
            (Con (SOME (Long «Ast» (Short «Dlet»))) [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»)])
            (Let (SOME «v13»)
               (App Opapp
                  [App Opapp [Var (Short «source_lift_consts_annotate_exp»); Con (SOME (Short «[]»)) []];
                   Var (Short «v14»)])
               (Mat (Var (Short «v13»))
                  [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                    Mat (Var (Short «v11»))
                      [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                        Let (SOME «v8»)
                          (Con NONE
                             [App Opapp
                                [App Opapp [Var (Short «source_lift_consts_bump_pat»); Var (Short «v10»)];
                                 Var (Short «v15»)];
                              Con NONE
                                [Con (SOME (Short «[]»)) [];
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «source_lift_consts_bind_all»);
                                       App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v15»)]]; Var (Short «v9»)]]])
                          (Let (SOME «v7»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [Var (Short «source_lift_consts_lower_exp»);
                                             Con (SOME (Short «Keepvalue»)) []];
                                          Var (Short «source_lift_consts_str_empty»)]; Var (Short «fempty»)];
                                    Var (Short «v8»)]; Var (Short «v12»)])
                             (Mat (Var (Short «v7»))
                                [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                  Mat (Var (Short «v5»))
                                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                      Mat (Var (Short «v3»))
                                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                          App Opapp
                                            [App Opapp [Var (Short «source_lift_consts_make_local»); Var (Short «v2»)];
                                             Con (SOME (Long «Ast» (Short «Dlet»)))
                                               [Var (Short «v16»); Var (Short «v15»); Var (Short «v6»)]])])])])))])])));
         (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v42»; Pvar «v41»],
          If
            (App (Arith Not BoolT)
               [App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v21»
                        (Mat (Var (Short «v21»))
                           [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                             Mat (Var (Short «v19»))
                               [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                                 App Opapp [Var (Short «source_dce_no_open»); Var (Short «v17»)])])])];
                   Var (Short «v41»)]])
            (Con (SOME (Long «Ast» (Short «Dletrec»))) [Var (Short «v42»); Var (Short «v41»)])
            (Let (SOME «v40»)
               (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v41»)])
               (Let (SOME «v39»)
                  (App Opapp
                     [App Opapp [Var (Short «source_lift_consts_annotate_funs»); Con (SOME (Short «[]»)) []];
                      Var (Short «v41»)])
                  (Mat (Var (Short «v39»))
                     [(Pcon NONE [Pvar «v38»; Pvar «v37»],
                       Mat (Var (Short «v37»))
                         [(Pcon NONE [Pvar «v36»; Pvar «v35»],
                           Let (SOME «v34»)
                             (Con NONE
                                [Var (Short «v36»);
                                 Con NONE
                                   [Con (SOME (Short «[]»)) [];
                                    App Opapp
                                      [App Opapp [Var (Short «source_lift_consts_bind_all»); Var (Short «v40»)];
                                       Var (Short «v35»)]]])
                             (Let (SOME «v28»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «source_lift_consts_lift_funs»);
                                                App Opapp
                                                  [App Opapp
                                                     [Var (Short «source_lift_consts_bind_all»); Var (Short «v40»)];
                                                   Var (Short «source_lift_consts_str_empty»)]]; Var (Short «fempty»)];
                                          Var (Short «v34»)];
                                       App Opapp
                                         [App Opapp
                                            [Var (Long «List» (Short «map»));
                                             Fun «v33»
                                               (Mat (Var (Short «v33»))
                                                  [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                                                    Mat (Var (Short «v31»))
                                                      [(Pcon NONE [Pvar «v30»; Pvar «v29»],
                                                        Con NONE [Var (Short «v32»); Var (Short «v30»)])])])];
                                          Var (Short «v41»)]]; Var (Short «v38»)])
                                (Mat (Var (Short «v28»))
                                   [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                                     Mat (Var (Short «v26»))
                                       [(Pcon NONE [Pvar «v25»; Pvar «v24»],
                                         Mat (Var (Short «v24»))
                                           [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                                             App Opapp
                                               [App Opapp
                                                  [Var (Short «source_lift_consts_make_local»); Var (Short «v23»)];
                                                Con (SOME (Long «Ast» (Short «Dletrec»)))
                                                  [Var (Short «v42»); Var (Short «v27»)]])])])])))])]))));
         (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v44»; Pvar «v43»],
          Con (SOME (Long «Ast» (Short «Dtype»))) [Var (Short «v44»); Var (Short «v43»)]);
         (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»],
          Con (SOME (Long «Ast» (Short «Dtabbrev»)))
            [Var (Short «v48»); Var (Short «v47»); Var (Short «v46»); Var (Short «v45»)]);
         (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v51»; Pvar «v50»; Pvar «v49»],
          Con (SOME (Long «Ast» (Short «Dexn»))) [Var (Short «v51»); Var (Short «v50»); Var (Short «v49»)]);
         (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v53»; Pvar «v52»],
          Con (SOME (Long «Ast» (Short «Dmod»)))
            [Var (Short «v53»); App Opapp [Var (Short «source_lift_consts_compile_decs»); Var (Short «v52»)]]);
         (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v55»; Pvar «v54»],
          Con (SOME (Long «Ast» (Short «Dlocal»)))
            [App Opapp [Var (Short «source_lift_consts_compile_decs»); Var (Short «v55»)];
             App Opapp [Var (Short «source_lift_consts_compile_decs»); Var (Short «v54»)]]);
         (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v56»],
          Con (SOME (Long «Ast» (Short «Denv»))) [Var (Short «v56»)]);
         (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v58»; Pvar «v57»],
          Con (SOME (Long «Ast» (Short «Dopen»))) [Var (Short «v58»); Var (Short «v57»)])]);
     («source_lift_consts_compile_decs»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «source_lift_consts_compile_dec»); Var (Short «v2»)];
             App Opapp [Var (Short «source_lift_consts_compile_decs»); Var (Short «v1»)]])])]
    «source_lift_consts_compile_decs» -/
def source_lift_consts_compile_decs_v : v :=
  Recclosure (merge_env from_cakeProg_env_111 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_compile_dec"), implode (lit "v59"),
        Mat (Ident («namespace».Short (implode (lit "v59"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              ast.If
                (App (Arith ast.Not BoolT)
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_dce_no_open"))),
                        Ident («namespace».Short (implode (lit "v14")))]])
                (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                  [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                    Ident («namespace».Short (implode (lit "v14")))])
                (Let (some (implode (lit "v13")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_exp"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Ident («namespace».Short (implode (lit "v14")))])
                  (Mat (Ident («namespace».Short (implode (lit "v13"))))
                    [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                        Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Let (some (implode (lit "v8")))
                                (Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pat"))),
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        Ident («namespace».Short (implode (lit "v15")))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_lift_consts_bind_all"))),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                                    Ident («namespace».Short (implode (lit "v15")))]],
                                            Ident («namespace».Short (implode (lit "v9")))]]])
                                (Let (some (implode (lit "v7")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_lower_exp"))),
                                                      Con (some («namespace».Short (implode (lit "Keepvalue")))) []],
                                                  Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_str_empty")))],
                                              Ident («namespace».Short (implode (lit "fempty")))],
                                          Ident («namespace».Short (implode (lit "v8")))],
                                      Ident («namespace».Short (implode (lit "v12")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v7"))))
                                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_make_local"))),
                                                            Ident («namespace».Short (implode (lit "v2")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Dlet")))))
                                                          [Ident («namespace».Short (implode (lit "v16"))),
                                                            Ident («namespace».Short (implode (lit "v15"))),
                                                            Ident
                                                              («namespace».Short (implode (lit "v6")))]])])])])))])]))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
              ast.If
                (App (Arith ast.Not BoolT)
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                            Fun (implode (lit "v21"))
                              (Mat (Ident («namespace».Short (implode (lit "v21"))))
                                [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                    Mat (Ident («namespace».Short (implode (lit "v19"))))
                                      [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "source_dce_no_open"))),
                                              Ident («namespace».Short (implode (lit "v17")))])])])],
                        Ident («namespace».Short (implode (lit "v41")))]])
                (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                  [Ident («namespace».Short (implode (lit "v42"))), Ident («namespace».Short (implode (lit "v41")))])
                (Let (some (implode (lit "v40")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Ident («namespace».Short (implode (lit "fst")))],
                      Ident («namespace».Short (implode (lit "v41")))])
                  (Let (some (implode (lit "v39")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_lift_consts_annotate_funs"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Ident («namespace».Short (implode (lit "v41")))])
                    (Mat (Ident («namespace».Short (implode (lit "v39"))))
                      [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                          Mat (Ident («namespace».Short (implode (lit "v37"))))
                            [(Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                                Let (some (implode (lit "v34")))
                                  (Con none
                                    [Ident («namespace».Short (implode (lit "v36"))),
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                          App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_bind_all"))),
                                                  Ident («namespace».Short (implode (lit "v40")))],
                                              Ident («namespace».Short (implode (lit "v35")))]]])
                                  (Let (some (implode (lit "v28")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_lift_funs"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_bind_all"))),
                                                                Ident («namespace».Short (implode (lit "v40")))],
                                                            Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_str_empty")))]],
                                                    Ident («namespace».Short (implode (lit "fempty")))],
                                                Ident («namespace».Short (implode (lit "v34")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    Fun (implode (lit "v33"))
                                                      (Mat (Ident («namespace».Short (implode (lit "v33"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v31"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v30")),
                                                                      Pvar (implode (lit "v29"))],
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v32"))),
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v30")))])])])],
                                                Ident («namespace».Short (implode (lit "v41")))]],
                                        Ident («namespace».Short (implode (lit "v38")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v28"))))
                                      [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                          Mat (Ident («namespace».Short (implode (lit "v26"))))
                                            [(Pcon none [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                                Mat (Ident («namespace».Short (implode (lit "v24"))))
                                                  [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_make_local"))),
                                                              Ident («namespace».Short (implode (lit "v23")))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Dletrec")))))
                                                            [Ident («namespace».Short (implode (lit "v42"))),
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit "v27")))]])])])])))])])))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                [Ident («namespace».Short (implode (lit "v44"))), Ident («namespace».Short (implode (lit "v43")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46")),
                  Pvar (implode (lit "v45"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                [Ident («namespace».Short (implode (lit "v48"))), Ident («namespace».Short (implode (lit "v47"))),
                  Ident («namespace».Short (implode (lit "v46"))), Ident («namespace».Short (implode (lit "v45")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                [Ident («namespace».Short (implode (lit "v51"))), Ident («namespace».Short (implode (lit "v50"))),
                  Ident («namespace».Short (implode (lit "v49")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                [Ident («namespace».Short (implode (lit "v53"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_lift_consts_compile_decs"))),
                      Ident («namespace».Short (implode (lit "v52")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_lift_consts_compile_decs"))),
                      Ident («namespace».Short (implode (lit "v55")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_lift_consts_compile_decs"))),
                      Ident («namespace».Short (implode (lit "v54")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                [Pvar (implode (lit "v56"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                [Ident («namespace».Short (implode (lit "v56")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                [Ident («namespace».Short (implode (lit "v58"))), Ident («namespace».Short (implode (lit "v57")))])]),
      (implode (lit "source_lift_consts_compile_decs"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_lift_consts_compile_dec"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_lift_consts_compile_decs"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "source_lift_consts_compile_decs"))

/- HOL4: from_cakeProg_env_112 =
  write «source_lift_consts_compile_dec» source_lift_consts_compile_dec_v
    (write «source_lift_consts_compile_decs» source_lift_consts_compile_decs_v from_cakeProg_env_111) -/
def from_cakeProg_env_112 : sem_env v :=
  write (implode (lit "source_lift_consts_compile_dec")) source_lift_consts_compile_dec_v
    (write (implode (lit "source_lift_consts_compile_decs")) source_lift_consts_compile_decs_v from_cakeProg_env_111)

/- HOL4: source_dce_compile_decs_v =
  Closure (merge_env from_cakeProg_env_112 (merge_env from_flatProg_env_54 init_env)) «v2»
    (If (App (Arith Not BoolT) [App Opapp [Var (Short «source_dce_open_free_decs»); Var (Short «v2»)]])
       (Var (Short «v2»))
       (Let (SOME «v1»)
          (App Opapp
             [Var (Short «append»);
              App Opapp
                [Var (Short «fst»);
                 App Opapp
                   [App Opapp [Var (Short «source_dce_dce_decs»); Var (Short «source_dce_empty_names»)];
                    Var (Short «v2»)]]])
          (If (App Opapp [Var (Short «source_dce_has_denv_decs»); Var (Short «v1»)]) (Var (Short «v2»))
             (Var (Short «v1»))))) -/
def source_dce_compile_decs_v : v :=
  Closure (merge_env from_cakeProg_env_112 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v2"))
    (ast.If
      (App (Arith ast.Not BoolT)
        [App Opapp
            [Ident («namespace».Short (implode (lit "source_dce_open_free_decs"))),
              Ident («namespace».Short (implode (lit "v2")))]])
      (Ident («namespace».Short (implode (lit "v2"))))
      (Let (some (implode (lit "v1")))
        (App Opapp
          [Ident («namespace».Short (implode (lit "append"))),
            App Opapp
              [Ident («namespace».Short (implode (lit "fst"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_dce_dce_decs"))),
                        Ident («namespace».Short (implode (lit "source_dce_empty_names")))],
                    Ident («namespace».Short (implode (lit "v2")))]]])
        (ast.If
          (App Opapp
            [Ident («namespace».Short (implode (lit "source_dce_has_denv_decs"))),
              Ident («namespace».Short (implode (lit "v1")))])
          (Ident («namespace».Short (implode (lit "v2")))) (Ident («namespace».Short (implode (lit "v1")))))))

/- HOL4: from_cakeProg_env_113 = write «source_dce_compile_decs» source_dce_compile_decs_v from_cakeProg_env_112 -/
def from_cakeProg_env_113 : sem_env v :=
  write (implode (lit "source_dce_compile_decs")) source_dce_compile_decs_v from_cakeProg_env_112

/- HOL4: source_let_dest_let_v =
  Closure (merge_env from_cakeProg_env_113 (merge_env from_flatProg_env_54 init_env)) «v33»
    (Mat (Var (Short «v33»))
       [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v7»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v11»; Pvar «v10»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v19»; Pvar «v18»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
         Con (SOME (Short «Some»)) [Con NONE [Var (Short «v22»); Con NONE [Var (Short «v21»); Var (Short «v20»)]]]);
        (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v24»; Pvar «v23»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v26»; Pvar «v25»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v28»; Pvar «v27»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v30»; Pvar «v29»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v32»; Pvar «v31»],Con (SOME (Short «None»)) [])]) -/
def source_let_dest_let_v : v :=
  Closure (merge_env from_cakeProg_env_113 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v33"))
    (Mat (Ident («namespace».Short (implode (lit "v33"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
            [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
            [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
            [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
            [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con none
                [Ident («namespace».Short (implode (lit "v22"))),
                  Con none
                    [Ident («namespace».Short (implode (lit "v21"))),
                      Ident («namespace».Short (implode (lit "v20")))]]]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
            [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_cakeProg_env_114 = write «source_let_dest_let» source_let_dest_let_v from_cakeProg_env_113 -/
def from_cakeProg_env_114 : sem_env v :=
  write (implode (lit "source_let_dest_let")) source_let_dest_let_v from_cakeProg_env_113

/- HOL4: source_let_dest_letrec_v =
  Closure (merge_env from_cakeProg_env_114 (merge_env from_flatProg_env_54 init_env)) «v33»
    (Mat (Var (Short «v33»))
       [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v7»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v11»; Pvar «v10»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v19»; Pvar «v18»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v24»; Pvar «v23»],
         Con (SOME (Short «Some»)) [Con NONE [Var (Short «v24»); Var (Short «v23»)]]);
        (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v26»; Pvar «v25»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v28»; Pvar «v27»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v30»; Pvar «v29»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v32»; Pvar «v31»],Con (SOME (Short «None»)) [])]) -/
def source_let_dest_letrec_v : v :=
  Closure (merge_env from_cakeProg_env_114 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v33"))
    (Mat (Ident («namespace».Short (implode (lit "v33"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
            [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
            [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
            [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
            [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con none
                [Ident («namespace».Short (implode (lit "v24"))), Ident («namespace».Short (implode (lit "v23")))]]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
            [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_cakeProg_env_115 = write «source_let_dest_letrec» source_let_dest_letrec_v from_cakeProg_env_114 -/
def from_cakeProg_env_115 : sem_env v :=
  write (implode (lit "source_let_dest_letrec")) source_let_dest_letrec_v from_cakeProg_env_114

/- HOL4: source_let_lift_let_v =
  Closure (merge_env from_cakeProg_env_115 (merge_env from_flatProg_env_54 init_env)) «v31»
    (Mat (Var (Short «v31»))
       [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v12»; Pvar «v11»; Pvar «v10»],
         Mat (App Opapp [Var (Short «source_let_dest_let»); Var (Short «v10»)])
           [(Pcon (SOME (Short «None»)) [],
             Mat (App Opapp [Var (Short «source_let_dest_letrec»); Var (Short «v10»)])
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                 Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con (SOME (Short «Some»))
                       [Con NONE
                          [Con (SOME (Long «Ast» (Short «Dletrec»))) [Var (Short «v12»); Var (Short «v2»)];
                           Con (SOME (Long «Ast» (Short «Dlet»)))
                             [Var (Short «v12»); Var (Short «v11»); Var (Short «v1»)]]])])]);
            (Pcon (SOME (Short «Some»)) [Pvar «v9»],
             Mat (Var (Short «v9»))
               [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                 Mat (Var (Short «v7»))
                   [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                     Mat (Var (Short «v8»))
                       [(Pcon (SOME (Short «None»)) [],
                         Con (SOME (Short «Some»))
                           [Con NONE
                              [Con (SOME (Long «Ast» (Short «Dlet»)))
                                 [Var (Short «v12»); Con (SOME (Long «Ast» (Short «Pany»))) []; Var (Short «v6»)];
                               Con (SOME (Long «Ast» (Short «Dlet»)))
                                 [Var (Short «v12»); Var (Short «v11»); Var (Short «v5»)]]]);
                        (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                         Con (SOME (Short «Some»))
                           [Con NONE
                              [Con (SOME (Long «Ast» (Short «Dlet»)))
                                 [Var (Short «v12»); Con (SOME (Long «Ast» (Short «Pvar»))) [Var (Short «v4»)];
                                  Var (Short «v6»)];
                               Con (SOME (Long «Ast» (Short «Dlet»)))
                                 [Var (Short «v12»); Var (Short «v11»); Var (Short «v5»)]]])])])])]);
        (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v14»; Pvar «v13»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v16»; Pvar «v15»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
         Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v23»; Pvar «v22»; Pvar «v21»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v25»; Pvar «v24»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v27»; Pvar «v26»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v28»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v30»; Pvar «v29»],Con (SOME (Short «None»)) [])]) -/
def source_let_lift_let_v : v :=
  Closure (merge_env from_cakeProg_env_115 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v31"))
    (Mat (Ident («namespace».Short (implode (lit "v31"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
          Mat
            (App Opapp
              [Ident («namespace».Short (implode (lit "source_let_dest_let"))),
                Ident («namespace».Short (implode (lit "v10")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Mat
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_let_dest_letrec"))),
                      Ident («namespace».Short (implode (lit "v10")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Dletrec")))))
                                      [Ident («namespace».Short (implode (lit "v12"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Dlet")))))
                                      [Ident («namespace».Short (implode (lit "v12"))),
                                        Ident («namespace».Short (implode (lit "v11"))),
                                        Ident («namespace».Short (implode (lit "v1")))]]])])]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
                Mat (Ident («namespace».Short (implode (lit "v9"))))
                  [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Mat (Ident («namespace».Short (implode (lit "v7"))))
                        [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Dlet")))))
                                            [Ident («namespace».Short (implode (lit "v12"))),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Pany")))))
                                                [],
                                              Ident («namespace».Short (implode (lit "v6")))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Dlet")))))
                                            [Ident («namespace».Short (implode (lit "v12"))),
                                              Ident («namespace».Short (implode (lit "v11"))),
                                              Ident («namespace».Short (implode (lit "v5")))]]]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Dlet")))))
                                            [Ident («namespace».Short (implode (lit "v12"))),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Pvar")))))
                                                [Ident («namespace».Short (implode (lit "v4")))],
                                              Ident («namespace».Short (implode (lit "v6")))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Dlet")))))
                                            [Ident («namespace».Short (implode (lit "v12"))),
                                              Ident («namespace».Short (implode (lit "v11"))),
                                              Ident («namespace».Short (implode (lit "v5")))]]])])])])]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
              Pvar (implode (lit "v17"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
            [Pvar (implode (lit "v23")), Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
            [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
            [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
            [Pvar (implode (lit "v28"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_cakeProg_env_116 = write «source_let_lift_let» source_let_lift_let_v from_cakeProg_env_115 -/
def from_cakeProg_env_116 : sem_env v :=
  write (implode (lit "source_let_lift_let")) source_let_lift_let_v from_cakeProg_env_115

/- HOL4: source_let_lift_lets_v =
  Recclosure (merge_env from_cakeProg_env_116 (merge_env from_flatProg_env_54 init_env))
    [(«source_let_lift_lets»,«v7»,
      Fun «v6»
        (Mat (App Opapp [Var (Short «source_let_lift_let»); Var (Short «v6»)])
           [(Pcon (SOME (Short «None»)) [],
             Mat (Var (Short «v7»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 Con (SOME (Short «Some»))
                   [Con NONE [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v7»)]; Var (Short «v6»)]])]);
            (Pcon (SOME (Short «Some»)) [Pvar «v5»],
             Mat (Var (Short «v5»))
               [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                 App Opapp
                   [App Opapp
                      [Var (Short «source_let_lift_lets»); Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v7»)]];
                    Var (Short «v3»)])])]))] «source_let_lift_lets» -/
def source_let_lift_lets_v : v :=
  Recclosure (merge_env from_cakeProg_env_116 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_let_lift_lets"), implode (lit "v7"),
        Fun (implode (lit "v6"))
          (Mat
            (App Opapp
              [Ident («namespace».Short (implode (lit "source_let_lift_let"))),
                Ident («namespace».Short (implode (lit "v6")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Mat (Ident («namespace».Short (implode (lit "v7"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Con none
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v6")))]])]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_let_lift_lets"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  Ident («namespace».Short (implode (lit "v7")))]],
                          Ident («namespace».Short (implode (lit "v3")))])])]))]
    (implode (lit "source_let_lift_lets"))

/- HOL4: from_cakeProg_env_117 = write «source_let_lift_lets» source_let_lift_lets_v from_cakeProg_env_116 -/
def from_cakeProg_env_117 : sem_env v :=
  write (implode (lit "source_let_lift_lets")) source_let_lift_lets_v from_cakeProg_env_116

/- HOL4: source_let_compile_decs_v =
  Recclosure (merge_env from_cakeProg_env_117 (merge_env from_flatProg_env_54 init_env))
    [(«source_let_compile_decs»,«v27»,
      Mat (Var (Short «v27»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v26»; Pvar «v25»],
          Mat
            (App Opapp [App Opapp [Var (Short «source_let_lift_lets»); Con (SOME (Short «[]»)) []]; Var (Short «v26»)])
            [(Pcon (SOME (Short «None»)) [],
              Mat (Var (Short «v26»))
                [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Var (Short «v26»); App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v25»)]]);
                 (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v5»; Pvar «v4»],
                  Con (SOME (Short «::»))
                    [Var (Short «v26»); App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v25»)]]);
                 (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v7»; Pvar «v6»],
                  Con (SOME (Short «::»))
                    [Var (Short «v26»); App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v25»)]]);
                 (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
                  Con (SOME (Short «::»))
                    [Var (Short «v26»); App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v25»)]]);
                 (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                  Con (SOME (Short «::»))
                    [Var (Short «v26»); App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v25»)]]);
                 (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v16»; Pvar «v15»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «Ast» (Short «Dmod»)))
                       [Var (Short «v16»); App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v15»)]];
                     App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v25»)]]);
                 (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v18»; Pvar «v17»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «Ast» (Short «Dlocal»)))
                       [App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v18»)];
                        App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v17»)]];
                     App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v25»)]]);
                 (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v19»],
                  Con (SOME (Short «::»))
                    [Var (Short «v26»); App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v25»)]]);
                 (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v21»; Pvar «v20»],
                  Con (SOME (Short «::»))
                    [Var (Short «v26»); App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v25»)]])]);
             (Pcon (SOME (Short «Some»)) [Pvar «v24»],
              Mat (Var (Short «v24»))
                [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «Ast» (Short «Dlocal»)))
                       [Var (Short «v23»); Con (SOME (Short «::»)) [Var (Short «v22»); Con (SOME (Short «[]»)) []]];
                     App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v25»)]])])])])]
    «source_let_compile_decs» -/
def source_let_compile_decs_v : v :=
  Recclosure (merge_env from_cakeProg_env_117 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_let_compile_decs"), implode (lit "v27"),
        Mat (Ident («namespace».Short (implode (lit "v27"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              Mat
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_let_lift_lets"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Ident («namespace».Short (implode (lit "v26")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v26"))))
                      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v26"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
                                  Ident («namespace».Short (implode (lit "v25")))]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v26"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
                                  Ident («namespace».Short (implode (lit "v25")))]]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v26"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
                                  Ident («namespace».Short (implode (lit "v25")))]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                              Pvar (implode (lit "v8"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v26"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
                                  Ident («namespace».Short (implode (lit "v25")))]]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v26"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
                                  Ident («namespace».Short (implode (lit "v25")))]]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                                [Ident («namespace».Short (implode (lit "v16"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
                                      Ident («namespace».Short (implode (lit "v15")))]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
                                  Ident («namespace».Short (implode (lit "v25")))]]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                            [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
                                      Ident («namespace».Short (implode (lit "v17")))]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
                                  Ident («namespace».Short (implode (lit "v25")))]]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                            [Pvar (implode (lit "v19"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v26"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
                                  Ident («namespace».Short (implode (lit "v25")))]]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                            [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v26"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
                                  Ident («namespace».Short (implode (lit "v25")))]])]),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v24"))],
                    Mat (Ident («namespace».Short (implode (lit "v24"))))
                      [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                                [Ident («namespace».Short (implode (lit "v23"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v22"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
                                  Ident («namespace».Short (implode (lit "v25")))]])])])])]
    (implode (lit "source_let_compile_decs"))

/- HOL4: from_cakeProg_env_118 = write «source_let_compile_decs» source_let_compile_decs_v from_cakeProg_env_117 -/
def from_cakeProg_env_118 : sem_env v :=
  write (implode (lit "source_let_compile_decs")) source_let_compile_decs_v from_cakeProg_env_117

/- HOL4: source_to_source_compile_v =
  Closure (merge_env from_cakeProg_env_118 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Let (SOME «v3») (App Opapp [Var (Short «source_dce_compile_decs»); Var (Short «v4»)])
       (Let (SOME «v2») (App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v3»)])
          (App Opapp [Var (Short «source_lift_consts_compile_decs»); Var (Short «v2»)]))) -/
def source_to_source_compile_v : v :=
  Closure (merge_env from_cakeProg_env_118 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Let (some (implode (lit "v3")))
      (App Opapp
        [Ident («namespace».Short (implode (lit "source_dce_compile_decs"))),
          Ident («namespace».Short (implode (lit "v4")))])
      (Let (some (implode (lit "v2")))
        (App Opapp
          [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
            Ident («namespace».Short (implode (lit "v3")))])
        (App Opapp
          [Ident («namespace».Short (implode (lit "source_lift_consts_compile_decs"))),
            Ident («namespace».Short (implode (lit "v2")))])))

/- HOL4: from_cakeProg_env_119 = write «source_to_source_compile» source_to_source_compile_v from_cakeProg_env_118 -/
def from_cakeProg_env_119 : sem_env v :=
  write (implode (lit "source_to_source_compile")) source_to_source_compile_v from_cakeProg_env_118

/- HOL4: source_to_source_inc_compile_v =
  Closure (merge_env from_cakeProg_env_119 (merge_env from_flatProg_env_54 init_env)) «v3»
    (Let (SOME «v2») (App Opapp [Var (Short «source_let_compile_decs»); Var (Short «v3»)])
       (App Opapp [Var (Short «source_lift_consts_compile_decs»); Var (Short «v2»)])) -/
def source_to_source_inc_compile_v : v :=
  Closure (merge_env from_cakeProg_env_119 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v3"))
    (Let (some (implode (lit "v2")))
      (App Opapp
        [Ident («namespace».Short (implode (lit "source_let_compile_decs"))),
          Ident («namespace».Short (implode (lit "v3")))])
      (App Opapp
        [Ident («namespace».Short (implode (lit "source_lift_consts_compile_decs"))),
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: from_cakeProg_env_120 =
  write «source_to_source_inc_compile» source_to_source_inc_compile_v from_cakeProg_env_119 -/
def from_cakeProg_env_120 : sem_env v :=
  write (implode (lit "source_to_source_inc_compile")) source_to_source_inc_compile_v from_cakeProg_env_119

/- HOL4: source_eval_init_rename_v =
  Closure (merge_env from_cakeProg_env_120 (merge_env from_flatProg_env_54 init_env)) «v3»
    (Mat (App Explode [Var (Short «v3»)])
       [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"$")])
           (App Implode [Con (SOME (Short «::»)) [Lit (Char #"$"); App Explode [Var (Short «v3»)]]]) (Var (Short «v3»)))]) -/
def source_eval_init_rename_v : v :=
  Closure (merge_env from_cakeProg_env_120 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v3"))
    (Mat (App Explode [Ident («namespace».Short (implode (lit "v3")))])
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          ast.If
            (App (Test ast.Equal CharT) [Ident («namespace».Short (implode (lit "v2"))), ast.Lit (ast.Char (CHR 36))])
            (App Implode
              [Con (some («namespace».Short (implode (lit "::"))))
                  [ast.Lit (ast.Char (CHR 36)), App Explode [Ident («namespace».Short (implode (lit "v3")))]]])
            (Ident («namespace».Short (implode (lit "v3")))))])

/- HOL4: from_cakeProg_env_121 = write «source_eval_init_rename» source_eval_init_rename_v from_cakeProg_env_120 -/
def from_cakeProg_env_121 : sem_env v :=
  write (implode (lit "source_eval_init_rename")) source_eval_init_rename_v from_cakeProg_env_120

/- HOL4: source_eval_init_rename_id_v =
  Recclosure (merge_env from_cakeProg_env_121 (merge_env from_flatProg_env_54 init_env))
    [(«source_eval_init_rename_id»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v1»],
          Con (SOME (Long «Ast» (Short «Short»))) [App Opapp [Var (Short «source_eval_init_rename»); Var (Short «v1»)]]);
         (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v3»; Pvar «v2»],
          Con (SOME (Long «Ast» (Short «Long»)))
            [Var (Short «v3»); App Opapp [Var (Short «source_eval_init_rename_id»); Var (Short «v2»)]])])]
    «source_eval_init_rename_id» -/
def source_eval_init_rename_id_v : v :=
  Recclosure (merge_env from_cakeProg_env_121 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_eval_init_rename_id"), implode (lit "v4"),
        Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_rename"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                [Ident («namespace».Short (implode (lit "v3"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_rename_id"))),
                      Ident («namespace».Short (implode (lit "v2")))]])])]
    (implode (lit "source_eval_init_rename_id"))

/- HOL4: from_cakeProg_env_122 = write «source_eval_init_rename_id» source_eval_init_rename_id_v from_cakeProg_env_121 -/
def from_cakeProg_env_122 : sem_env v :=
  write (implode (lit "source_eval_init_rename_id")) source_eval_init_rename_id_v from_cakeProg_env_121

/- HOL4: source_eval_init_compile_pat_v =
  Recclosure (merge_env from_cakeProg_env_122 (merge_env from_flatProg_env_54 init_env))
    [(«source_eval_init_compile_pat»,«v11»,
      Mat (Var (Short «v11»))
        [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],Con (SOME (Long «Ast» (Short «Pany»))) []);
         (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],
          Con (SOME (Long «Ast» (Short «Pvar»))) [App Opapp [Var (Short «source_eval_init_rename»); Var (Short «v1»)]]);
         (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],Con (SOME (Long «Ast» (Short «Plit»))) [Var (Short «v2»)]);
         (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v5»; Pvar «v4»],
          Con (SOME (Long «Ast» (Short «Pcon»)))
            [Var (Short «v5»);
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v3» (App Opapp [Var (Short «source_eval_init_compile_pat»); Var (Short «v3»)])];
                Var (Short «v4»)]]);
         (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v6»],
          Con (SOME (Long «Ast» (Short «Pref»)))
            [App Opapp [Var (Short «source_eval_init_compile_pat»); Var (Short «v6»)]]);
         (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v8»; Pvar «v7»],
          Con (SOME (Long «Ast» (Short «Pas»)))
            [App Opapp [Var (Short «source_eval_init_compile_pat»); Var (Short «v8»)];
             App Opapp [Var (Short «source_eval_init_rename»); Var (Short «v7»)]]);
         (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v10»; Pvar «v9»],
          Con (SOME (Long «Ast» (Short «Ptannot»)))
            [App Opapp [Var (Short «source_eval_init_compile_pat»); Var (Short «v10»)]; Var (Short «v9»)])])]
    «source_eval_init_compile_pat» -/
def source_eval_init_compile_pat_v : v :=
  Recclosure (merge_env from_cakeProg_env_122 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_eval_init_compile_pat"), implode (lit "v11"),
        Mat (Ident («namespace».Short (implode (lit "v11"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_rename"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                [Pvar (implode (lit "v2"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                [Ident («namespace».Short (implode (lit "v2")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                [Ident («namespace».Short (implode (lit "v5"))),
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v3"))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "source_eval_init_compile_pat"))),
                                Ident («namespace».Short (implode (lit "v3")))])],
                      Ident («namespace».Short (implode (lit "v4")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                [Pvar (implode (lit "v6"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_pat"))),
                      Ident («namespace».Short (implode (lit "v6")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_pat"))),
                      Ident («namespace».Short (implode (lit "v8")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_rename"))),
                      Ident («namespace».Short (implode (lit "v7")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_pat"))),
                      Ident («namespace».Short (implode (lit "v10")))],
                  Ident («namespace».Short (implode (lit "v9")))])])]
    (implode (lit "source_eval_init_compile_pat"))

/- HOL4: from_cakeProg_env_123 =
  write «source_eval_init_compile_pat» source_eval_init_compile_pat_v from_cakeProg_env_122 -/
def from_cakeProg_env_123 : sem_env v :=
  write (implode (lit "source_eval_init_compile_pat")) source_eval_init_compile_pat_v from_cakeProg_env_122

/- HOL4: source_eval_init_compile_exp_v =
  Recclosure (merge_env from_cakeProg_env_123 (merge_env from_flatProg_env_54 init_env))
    [(«source_eval_init_compile_exp»,«v54»,
      Mat (Var (Short «v54»))
        [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
          Con (SOME (Long «Ast» (Short «Raise»)))
            [App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v1»)]]);
         (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v6»; Pvar «v5»],
          Con (SOME (Long «Ast» (Short «Handle»)))
            [App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v6»)];
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v4»
                     (Mat (Var (Short «v4»))
                        [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                          Con NONE
                            [App Opapp [Var (Short «source_eval_init_compile_pat»); Var (Short «v3»)];
                             App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v2»)]])])];
                Var (Short «v5»)]]);
         (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v7»],Con (SOME (Long «Ast» (Short «Lit»))) [Var (Short «v7»)]);
         (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v10»; Pvar «v9»],
          Con (SOME (Long «Ast» (Short «Con»)))
            [Var (Short «v10»);
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v8» (App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v8»)])];
                Var (Short «v9»)]]);
         (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v11»],
          Con (SOME (Long «Ast» (Short «Ident»)))
            [App Opapp [Var (Short «source_eval_init_rename_id»); Var (Short «v11»)]]);
         (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v13»; Pvar «v12»],
          Con (SOME (Long «Ast» (Short «Fun»)))
            [App Opapp [Var (Short «source_eval_init_rename»); Var (Short «v13»)];
             App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v12»)]]);
         (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v24»; Pvar «v23»],
          If (App Equality [Var (Short «v24»); Con (SOME (Long «Ast» (Short «Eval»))) []])
            (Mat (Var (Short «v23»))
               [(Pcon (SOME (Short «[]»)) [],
                 Con (SOME (Long «Ast» (Short «App»)))
                   [Var (Short «v24»);
                    App Opapp
                      [App Opapp
                         [Var (Long «List» (Short «map»));
                          Fun «v14» (App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v14»)])];
                       Var (Short «v23»)]]);
                (Pcon (SOME (Short «::»)) [Pvar «v21»; Pvar «v20»],
                 Mat (Var (Short «v20»))
                   [(Pcon (SOME (Short «[]»)) [],
                     Con (SOME (Long «Ast» (Short «App»)))
                       [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «Ast» (Short «Ident»)))
                             [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «$init»)]];
                           Con (SOME (Short «::»))
                             [App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v21»)];
                              Con (SOME (Short «[]»)) []]]]);
                    (Pcon (SOME (Short «::»)) [Pvar «v19»; Pvar «v18»],
                     Mat (Var (Short «v18»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Con (SOME (Long «Ast» (Short «App»)))
                           [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Ident»)))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «$eval»)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Con»)))
                                    [Con (SOME (Short «None»)) [];
                                     Con (SOME (Short «::»))
                                       [App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v21»)];
                                        Con (SOME (Short «::»))
                                          [App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v19»)];
                                           Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]);
                        (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],
                         Con (SOME (Long «Ast» (Short «App»)))
                           [Var (Short «v24»);
                            App Opapp
                              [App Opapp
                                 [Var (Long «List» (Short «map»));
                                  Fun «v15» (App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v15»)])];
                               Var (Short «v23»)]])])])])
            (Con (SOME (Long «Ast» (Short «App»)))
               [Var (Short «v24»);
                App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v22» (App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v22»)])];
                   Var (Short «v23»)]]));
         (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v27»; Pvar «v26»; Pvar «v25»],
          Con (SOME (Long «Ast» (Short «Log»)))
            [Var (Short «v27»); App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v26»)];
             App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v25»)]]);
         (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v30»; Pvar «v29»; Pvar «v28»],
          Con (SOME (Long «Ast» (Short «If»)))
            [App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v30»)];
             App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v29»)];
             App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v28»)]]);
         (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v35»; Pvar «v34»],
          Con (SOME (Long «Ast» (Short «Mat»)))
            [App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v35»)];
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v33»
                     (Mat (Var (Short «v33»))
                        [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                          Con NONE
                            [App Opapp [Var (Short «source_eval_init_compile_pat»); Var (Short «v32»)];
                             App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v31»)]])])];
                Var (Short «v34»)]]);
         (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
          Con (SOME (Long «Ast» (Short «Let»)))
            [App Opapp
               [App Opapp [Var (Long «Option» (Short «map»)); Var (Short «source_eval_init_rename»)]; Var (Short «v38»)];
             App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v37»)];
             App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v36»)]]);
         (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v45»; Pvar «v44»],
          Con (SOME (Long «Ast» (Short «Letrec»)))
            [App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v43»
                     (Mat (Var (Short «v43»))
                        [(Pcon NONE [Pvar «v42»; Pvar «v41»],
                          Mat (Var (Short «v41»))
                            [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                              Con NONE
                                [App Opapp [Var (Short «source_eval_init_rename»); Var (Short «v42»)];
                                 Con NONE
                                   [App Opapp [Var (Short «source_eval_init_rename»); Var (Short «v40»)];
                                    App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v39»)]]])])])];
                Var (Short «v45»)]; App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v44»)]]);
         (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v47»; Pvar «v46»],
          App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v47»)]);
         (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v49»; Pvar «v48»],
          App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v49»)]);
         (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v51»; Pvar «v50»],
          Con (SOME (Long «Ast» (Short «Open»)))
            [Var (Short «v51»); App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v50»)]]);
         (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v53»; Pvar «v52»],
          Con (SOME (Long «Ast» (Short «Assert»)))
            [App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v53»)]; Var (Short «v52»)])])]
    «source_eval_init_compile_exp» -/
def source_eval_init_compile_exp_v : v :=
  Recclosure (merge_env from_cakeProg_env_123 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_eval_init_compile_exp"), implode (lit "v54"),
        Mat (Ident («namespace».Short (implode (lit "v54"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v4"))
                            (Mat (Ident («namespace».Short (implode (lit "v4"))))
                              [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                  Con none
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_eval_init_compile_pat"))),
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                                          Ident («namespace».Short (implode (lit "v2")))]])])],
                      Ident («namespace».Short (implode (lit "v5")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                [Pvar (implode (lit "v7"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                [Ident («namespace».Short (implode (lit "v7")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Ident («namespace».Short (implode (lit "v10"))),
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v8"))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                                Ident («namespace».Short (implode (lit "v8")))])],
                      Ident («namespace».Short (implode (lit "v9")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [Pvar (implode (lit "v11"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_rename_id"))),
                      Ident («namespace».Short (implode (lit "v11")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_rename"))),
                      Ident («namespace».Short (implode (lit "v13")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v12")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
              ast.If
                (App Equality
                  [Ident («namespace».Short (implode (lit "v24"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Eval"))))) []])
                (Mat (Ident («namespace».Short (implode (lit "v23"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                        [Ident («namespace».Short (implode (lit "v24"))),
                          App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  Fun (implode (lit "v14"))
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v14")))])],
                              Ident («namespace».Short (implode (lit "v23")))]]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                      Mat (Ident («namespace».Short (implode (lit "v20"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Opapp")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [ast.Lit (StrLit (implode (lit "$init")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                                            Ident («namespace».Short (implode (lit "v21")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                            Mat (Ident («namespace».Short (implode (lit "v18"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "App")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Opapp")))))
                                        [],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Ident")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Short")))))
                                                [ast.Lit (StrLit (implode (lit "$eval")))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Con")))))
                                                [Con (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_eval_init_compile_exp"))),
                                                          Ident («namespace».Short (implode (lit "v21")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_eval_init_compile_exp"))),
                                                              Ident («namespace».Short (implode (lit "v19")))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "App")))))
                                    [Ident («namespace».Short (implode (lit "v24"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Fun (implode (lit "v15"))
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_eval_init_compile_exp"))),
                                                    Ident («namespace».Short (implode (lit "v15")))])],
                                          Ident («namespace».Short (implode (lit "v23")))]])])])])
                (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Ident («namespace».Short (implode (lit "v24"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v22"))
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v22")))])],
                        Ident («namespace».Short (implode (lit "v23")))]])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [Ident («namespace».Short (implode (lit "v27"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v26")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v25")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v30")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v29")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v28")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v35")))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v33"))
                            (Mat (Ident («namespace».Short (implode (lit "v33"))))
                              [(Pcon none [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                  Con none
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_eval_init_compile_pat"))),
                                          Ident («namespace».Short (implode (lit "v32")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                                          Ident («namespace».Short (implode (lit "v31")))]])])],
                      Ident («namespace».Short (implode (lit "v34")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "map")))),
                          Ident («namespace».Short (implode (lit "source_eval_init_rename")))],
                      Ident («namespace».Short (implode (lit "v38")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v37")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v36")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v43"))
                            (Mat (Ident («namespace».Short (implode (lit "v43"))))
                              [(Pcon none [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                  Mat (Ident («namespace».Short (implode (lit "v41"))))
                                    [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                        Con none
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_eval_init_rename"))),
                                                Ident («namespace».Short (implode (lit "v42")))],
                                            Con none
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "source_eval_init_rename"))),
                                                    Ident («namespace».Short (implode (lit "v40")))],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_eval_init_compile_exp"))),
                                                    Ident («namespace».Short (implode (lit "v39")))]]])])])],
                      Ident («namespace».Short (implode (lit "v45")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v44")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                  Ident («namespace».Short (implode (lit "v47")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                  Ident («namespace».Short (implode (lit "v49")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                [Ident («namespace».Short (implode (lit "v51"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v50")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v53")))],
                  Ident («namespace».Short (implode (lit "v52")))])])]
    (implode (lit "source_eval_init_compile_exp"))

/- HOL4: from_cakeProg_env_124 =
  write «source_eval_init_compile_exp» source_eval_init_compile_exp_v from_cakeProg_env_123 -/
def from_cakeProg_env_124 : sem_env v :=
  write (implode (lit "source_eval_init_compile_exp")) source_eval_init_compile_exp_v from_cakeProg_env_123

/- HOL4: source_eval_init_compile_dec_v =
  Recclosure (merge_env from_cakeProg_env_124 (merge_env from_flatProg_env_54 init_env))
    [(«source_eval_init_compile_dec»,«v30»,
      Mat (Var (Short «v30»))
        [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «Ast» (Short «Dlet»)))
            [Var (Short «v3»); App Opapp [Var (Short «source_eval_init_compile_pat»); Var (Short «v2»)];
             App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v1»)]]);
         (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v10»; Pvar «v9»],
          Con (SOME (Long «Ast» (Short «Dletrec»)))
            [Var (Short «v10»);
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v8»
                     (Mat (Var (Short «v8»))
                        [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                          Mat (Var (Short «v6»))
                            [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                              Con NONE
                                [App Opapp [Var (Short «source_eval_init_rename»); Var (Short «v7»)];
                                 Con NONE
                                   [App Opapp [Var (Short «source_eval_init_rename»); Var (Short «v5»)];
                                    App Opapp [Var (Short «source_eval_init_compile_exp»); Var (Short «v4»)]]])])])];
                Var (Short «v9»)]]);
         (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Long «Ast» (Short «Dtype»))) [Var (Short «v12»); Var (Short «v11»)]);
         (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Long «Ast» (Short «Dtabbrev»)))
            [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»)]);
         (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v19»; Pvar «v18»; Pvar «v17»],
          Con (SOME (Long «Ast» (Short «Dexn»))) [Var (Short «v19»); Var (Short «v18»); Var (Short «v17»)]);
         (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v22»; Pvar «v21»],
          Con (SOME (Long «Ast» (Short «Dmod»)))
            [Var (Short «v22»);
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v20» (App Opapp [Var (Short «source_eval_init_compile_dec»); Var (Short «v20»)])];
                Var (Short «v21»)]]);
         (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v26»; Pvar «v25»],
          Con (SOME (Long «Ast» (Short «Dlocal»)))
            [App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v23» (App Opapp [Var (Short «source_eval_init_compile_dec»); Var (Short «v23»)])];
                Var (Short «v26»)];
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v24» (App Opapp [Var (Short «source_eval_init_compile_dec»); Var (Short «v24»)])];
                Var (Short «v25»)]]);
         (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v27»],
          Con (SOME (Long «Ast» (Short «Denv»))) [App Opapp [Var (Short «source_eval_init_rename»); Var (Short «v27»)]]);
         (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v29»; Pvar «v28»],
          Con (SOME (Long «Ast» (Short «Dopen»))) [Var (Short «v29»); Var (Short «v28»)])])]
    «source_eval_init_compile_dec» -/
def source_eval_init_compile_dec_v : v :=
  Recclosure (merge_env from_cakeProg_env_124 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_eval_init_compile_dec"), implode (lit "v30"),
        Mat (Ident («namespace».Short (implode (lit "v30"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                [Ident («namespace».Short (implode (lit "v3"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_pat"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                [Ident («namespace».Short (implode (lit "v10"))),
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v8"))
                            (Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Con none
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_eval_init_rename"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            Con none
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "source_eval_init_rename"))),
                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_eval_init_compile_exp"))),
                                                    Ident («namespace».Short (implode (lit "v4")))]]])])])],
                      Ident («namespace».Short (implode (lit "v9")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                  Pvar (implode (lit "v13"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                  Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                [Ident («namespace».Short (implode (lit "v19"))), Ident («namespace».Short (implode (lit "v18"))),
                  Ident («namespace».Short (implode (lit "v17")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                [Ident («namespace».Short (implode (lit "v22"))),
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v20"))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "source_eval_init_compile_dec"))),
                                Ident («namespace».Short (implode (lit "v20")))])],
                      Ident («namespace».Short (implode (lit "v21")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v23"))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "source_eval_init_compile_dec"))),
                                Ident («namespace».Short (implode (lit "v23")))])],
                      Ident («namespace».Short (implode (lit "v26")))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v24"))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "source_eval_init_compile_dec"))),
                                Ident («namespace».Short (implode (lit "v24")))])],
                      Ident («namespace».Short (implode (lit "v25")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                [Pvar (implode (lit "v27"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_eval_init_rename"))),
                      Ident («namespace».Short (implode (lit "v27")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                [Ident («namespace».Short (implode (lit "v29"))), Ident («namespace».Short (implode (lit "v28")))])])]
    (implode (lit "source_eval_init_compile_dec"))

/- HOL4: from_cakeProg_env_125 =
  write «source_eval_init_compile_dec» source_eval_init_compile_dec_v from_cakeProg_env_124 -/
def from_cakeProg_env_125 : sem_env v :=
  write (implode (lit "source_eval_init_compile_dec")) source_eval_init_compile_dec_v from_cakeProg_env_124

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def source_eval_init_init_body_v : v := (HOL.Aux.specPick fun x => EXP_TYPE init_body x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_cakeProg_env_125 (merge_env from_flatProg_env_54 init_env))
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                    [ast.Lit (StrLit (implode (lit "x")))]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con none
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                        [Con (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                                [ast.Lit (StrLit (implode (lit "s")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Pvar")))))
                                    [ast.Lit (StrLit (implode (lit "c")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                        [Con (some («namespace».Short (implode (lit "None")))) [],
                          Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Opassign")))))
                                [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Ident")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Short")))))
                                        [ast.Lit (StrLit (implode (lit "pending")))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lit")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Intlit")))))
                                            [ast.Lit (IntLit (int_of_num 0))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                            [Con (some («namespace».Short (implode (lit "None")))) [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Opassign")))))
                                    [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Ident")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [ast.Lit (StrLit (implode (lit "state")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Ident")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Short")))))
                                                [ast.Lit (StrLit (implode (lit "s")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Opassign")))))
                                    [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Ident")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [ast.Lit (StrLit (implode (lit "compiler")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Ident")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Short")))))
                                                [ast.Lit (StrLit (implode (lit "c")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                      [ast.Lit (StrLit (implode (lit "x")))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con none
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                          [Con (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Pvar")))))
                                  [ast.Lit (StrLit (implode (lit "s")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Pvar")))))
                                      [ast.Lit (StrLit (implode (lit "c")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                          [Con (some («namespace».Short (implode (lit "None")))) [],
                            Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Opassign")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [ast.Lit (StrLit (implode (lit "pending")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Lit")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Intlit")))))
                                              [ast.Lit (IntLit (int_of_num 0))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                              [Con (some («namespace».Short (implode (lit "None")))) [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "App")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Opassign")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "state")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ident")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [ast.Lit (StrLit (implode (lit "s")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "App")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Opassign")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [ast.Lit (StrLit (implode (lit "compiler")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ident")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [ast.Lit (StrLit (implode (lit "c")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]) →
          refs' = [])).val

/- HOL4: from_cakeProg_env_126 = write «source_eval_init_init_body» source_eval_init_init_body_v from_cakeProg_env_125 -/
def from_cakeProg_env_126 : sem_env v :=
  write (implode (lit "source_eval_init_init_body")) source_eval_init_init_body_v from_cakeProg_env_125

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def source_eval_init_eval_fail_v : v := (HOL.Aux.specPick fun x => EXP_TYPE eval_fail x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_cakeProg_env_126 (merge_env from_flatProg_env_54 init_env))
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Con (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                        [ast.Lit (StrLit (implode (lit "env")))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                            [ast.Lit (StrLit (implode (lit "Compiler error")))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
              [Con (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [ast.Lit (StrLit (implode (lit "env")))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                              [ast.Lit (StrLit (implode (lit "Compiler error")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]) →
          refs' = [])).val

/- HOL4: from_cakeProg_env_127 = write «source_eval_init_eval_fail» source_eval_init_eval_fail_v from_cakeProg_env_126 -/
def from_cakeProg_env_127 : sem_env v :=
  write (implode (lit "source_eval_init_eval_fail")) source_eval_init_eval_fail_v from_cakeProg_env_126

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def source_eval_init_eval_body_v : v := (HOL.Aux.specPick fun x => EXP_TYPE eval_body x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_cakeProg_env_127 (merge_env from_flatProg_env_54 init_env))
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                    [ast.Lit (StrLit (implode (lit "x")))]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con none
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                        [Con (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                                [ast.Lit (StrLit (implode (lit "env")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Pvar")))))
                                    [ast.Lit (StrLit (implode (lit "decs")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Opderef")))))
                                [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Ident")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Short")))))
                                        [ast.Lit (StrLit (implode (lit "pending")))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Plit")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Intlit")))))
                                        [ast.Lit (IntLit (int_of_num 0))]],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Let")))))
                                    [Con (some («namespace».Short (implode (lit "Some"))))
                                        [ast.Lit (StrLit (implode (lit "st")))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "App")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Opderef")))))
                                            [],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Ident")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Short")))))
                                                    [ast.Lit (StrLit (implode (lit "state")))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Mat")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Handle")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Con")))))
                                                [Con (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Lit")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Intlit")))))
                                                            [ast.Lit (IntLit (int_of_num 0))]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "App")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Opapp")))))
                                                                [],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "App")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Opderef")))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Ident")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Short")))))
                                                                                [ast.Lit
                                                                                    (StrLit
                                                                                      (implode (lit "compiler")))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Con")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "None"))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "App")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Env_id")))))
                                                                                    [],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Ident")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Short")))))
                                                                                            [ast.Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "env")))]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Ident")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Short")))))
                                                                                        [ast.Lit
                                                                                            (StrLit
                                                                                              (implode (lit "st")))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Ident")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Short")))))
                                                                                            [ast.Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "decs")))]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []]]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Pany")))))
                                                        [],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Con")))))
                                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Lit")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Intlit")))))
                                                                    [ast.Lit (IntLit (int_of_num 1))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Con")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Lit")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Intlit")))))
                                                                                [ast.Lit (IntLit (int_of_num 0))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Lit")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Intlit")))))
                                                                                    [ast.Lit
                                                                                        (IntLit (int_of_num 0))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Lit")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Intlit")))))
                                                                                        [ast.Lit
                                                                                            (IntLit (int_of_num 0))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Pcon")))))
                                                    [Con (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Plit")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Intlit")))))
                                                                [ast.Lit (IntLit (int_of_num 0))]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Pcon")))))
                                                                [Con (some («namespace».Short (implode (lit "None"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Pvar")))))
                                                                        [ast.Lit (StrLit (implode (lit "st2")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Pvar")))))
                                                                            [ast.Lit (StrLit (implode (lit "bs")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Pvar")))))
                                                                                [ast.Lit
                                                                                    (StrLit (implode (lit "ws")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Let")))))
                                                    [Con (some («namespace».Short (implode (lit "None")))) [],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "App")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Opassign")))))
                                                            [],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Ident")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Short")))))
                                                                    [ast.Lit (StrLit (implode (lit "state")))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Ident")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Short")))))
                                                                        [ast.Lit (StrLit (implode (lit "st2")))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Con")))))
                                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "App")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Eval")))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Ident")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Short")))))
                                                                            [ast.Lit (StrLit (implode (lit "env")))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Ident")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Short")))))
                                                                                [ast.Lit
                                                                                    (StrLit (implode (lit "st")))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Ident")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Short")))))
                                                                                    [ast.Lit
                                                                                        (StrLit
                                                                                          (implode (lit "decs")))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Ident")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Short")))))
                                                                                        [ast.Lit
                                                                                            (StrLit
                                                                                              (implode
                                                                                                (lit "st2")))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Ident")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Short")))))
                                                                                            [ast.Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "bs")))]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Ident")))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "Ast"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Short")))))
                                                                                                [ast.Lit
                                                                                                    (StrLit
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "ws")))]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []]]]]]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Lit")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Strlit")))))
                                                                        [ast.Lit (StrLit (implode []))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Pany")))))
                                                        [],
                                                      Ident
                                                        («namespace».Short
                                                          (implode (lit "source_eval_init_eval_fail")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Pany")))))
                                        [],
                                      Ident («namespace».Short (implode (lit "source_eval_init_eval_fail")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                      [ast.Lit (StrLit (implode (lit "x")))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con none
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                          [Con (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Pvar")))))
                                  [ast.Lit (StrLit (implode (lit "env")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Pvar")))))
                                      [ast.Lit (StrLit (implode (lit "decs")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Opderef")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [ast.Lit (StrLit (implode (lit "pending")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Plit")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Intlit")))))
                                          [ast.Lit (IntLit (int_of_num 0))]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Let")))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [ast.Lit (StrLit (implode (lit "st")))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "App")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Opderef")))))
                                              [],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Ident")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [ast.Lit (StrLit (implode (lit "state")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Mat")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Handle")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Con")))))
                                                  [Con (some («namespace».Short (implode (lit "None")))) [],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Lit")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Intlit")))))
                                                              [ast.Lit (IntLit (int_of_num 0))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "App")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Opapp")))))
                                                                  [],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "App")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Opderef")))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Ident")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Short")))))
                                                                                  [ast.Lit
                                                                                      (StrLit
                                                                                        (implode (lit "compiler")))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Con")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "App")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "Env_id")))))
                                                                                      [],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Ident")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Short")))))
                                                                                              [ast.Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit "env")))]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Ident")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Short")))))
                                                                                          [ast.Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit "st")))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Ident")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Short")))))
                                                                                              [ast.Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "decs")))]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Pany")))))
                                                          [],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Con")))))
                                                          [Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Lit")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Intlit")))))
                                                                      [ast.Lit (IntLit (int_of_num 1))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Con")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "None"))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Lit")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Intlit")))))
                                                                                  [ast.Lit (IntLit (int_of_num 0))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Lit")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "Intlit")))))
                                                                                      [ast.Lit
                                                                                          (IntLit (int_of_num 0))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Lit")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Intlit")))))
                                                                                          [ast.Lit
                                                                                              (IntLit
                                                                                                (int_of_num 0))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Pcon")))))
                                                      [Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Plit")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Intlit")))))
                                                                  [ast.Lit (IntLit (int_of_num 0))]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Pcon")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "None"))))
                                                                      [],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Pvar")))))
                                                                          [ast.Lit (StrLit (implode (lit "st2")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Pvar")))))
                                                                              [ast.Lit (StrLit (implode (lit "bs")))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Pvar")))))
                                                                                  [ast.Lit
                                                                                      (StrLit (implode (lit "ws")))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Let")))))
                                                      [Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "App")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Opassign")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Ident")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Short")))))
                                                                      [ast.Lit (StrLit (implode (lit "state")))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Ident")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [ast.Lit (StrLit (implode (lit "st2")))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Con")))))
                                                          [Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "App")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Eval")))))
                                                                      [],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Ident")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Short")))))
                                                                              [ast.Lit
                                                                                  (StrLit (implode (lit "env")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Ident")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Short")))))
                                                                                  [ast.Lit
                                                                                      (StrLit (implode (lit "st")))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Ident")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Short")))))
                                                                                      [ast.Lit
                                                                                          (StrLit
                                                                                            (implode (lit "decs")))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Ident")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Short")))))
                                                                                          [ast.Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit "st2")))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Ident")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Short")))))
                                                                                              [ast.Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit "bs")))]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Ident")))))
                                                                                              [Con
                                                                                                  (some
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit "Ast"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Short")))))
                                                                                                  [ast.Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "ws")))]],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "[]"))))
                                                                                              []]]]]]]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Lit")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Strlit")))))
                                                                          [ast.Lit (StrLit (implode []))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Pany")))))
                                                          [],
                                                        Ident
                                                          («namespace».Short
                                                            (implode (lit "source_eval_init_eval_fail")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Pany")))))
                                          [],
                                        Ident («namespace».Short (implode (lit "source_eval_init_eval_fail")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]) →
          refs' = [])).val

/- HOL4: from_cakeProg_env_128 = write «source_eval_init_eval_body» source_eval_init_eval_body_v from_cakeProg_env_127 -/
def from_cakeProg_env_128 : sem_env v :=
  write (implode (lit "source_eval_init_eval_body")) source_eval_init_eval_body_v from_cakeProg_env_127

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def source_eval_init_prelude_v : v := (HOL.Aux.specPick fun x => DEC_TYPE prelude x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_cakeProg_env_128 (merge_env from_flatProg_env_54 init_env))
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
            [Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                        [],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                        [ast.Lit (StrLit (implode (lit "pending")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opref")))))
                            [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Intlit")))))
                                    [ast.Lit (IntLit (int_of_num 1))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                            [],
                          Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                            [ast.Lit (StrLit (implode (lit "state")))],
                          Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Opref")))))
                                [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lit")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Intlit")))))
                                        [ast.Lit (IntLit (int_of_num 0))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Nolocs")))))
                                [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                                [ast.Lit (StrLit (implode (lit "compiler")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Opref")))))
                                    [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lit")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Intlit")))))
                                            [ast.Lit (IntLit (int_of_num 0))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                        [],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                        [Con (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                                [ast.Lit (StrLit (implode (lit "$init")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Pvar")))))
                                    [ast.Lit (StrLit (implode (lit "$eval")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                        [Con (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                                [ast.Lit (StrLit (implode (lit "x"))),
                                  Ident («namespace».Short (implode (lit "source_eval_init_init_body")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Fun")))))
                                    [ast.Lit (StrLit (implode (lit "x"))),
                                      Ident («namespace».Short (implode (lit "source_eval_init_eval_body")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
              [Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                      [Con
                          (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                          [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                          [ast.Lit (StrLit (implode (lit "pending")))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opref")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Lit")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Intlit")))))
                                      [ast.Lit (IntLit (int_of_num 1))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                              [],
                            Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                              [ast.Lit (StrLit (implode (lit "state")))],
                            Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Opref")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Lit")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Intlit")))))
                                          [ast.Lit (IntLit (int_of_num 0))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Nolocs")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Pvar")))))
                                  [ast.Lit (StrLit (implode (lit "compiler")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "App")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Opref")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Lit")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Intlit")))))
                                              [ast.Lit (IntLit (int_of_num 0))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                      [Con
                          (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                          [],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                          [Con (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Pvar")))))
                                  [ast.Lit (StrLit (implode (lit "$init")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Pvar")))))
                                      [ast.Lit (StrLit (implode (lit "$eval")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Fun")))))
                                  [ast.Lit (StrLit (implode (lit "x"))),
                                    Ident («namespace».Short (implode (lit "source_eval_init_init_body")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Fun")))))
                                      [ast.Lit (StrLit (implode (lit "x"))),
                                        Ident («namespace».Short (implode (lit "source_eval_init_eval_body")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]) →
          refs' = [])).val

/- HOL4: from_cakeProg_env_129 = write «source_eval_init_prelude» source_eval_init_prelude_v from_cakeProg_env_128 -/
def from_cakeProg_env_129 : sem_env v :=
  write (implode (lit "source_eval_init_prelude")) source_eval_init_prelude_v from_cakeProg_env_128

/- HOL4: source_eval_init_compile_decs_v =
  Closure (merge_env from_cakeProg_env_129 (merge_env from_flatProg_env_54 init_env)) «v1»
    (Con (SOME (Short «::»))
       [Var (Short «source_eval_init_prelude»);
        App Opapp
          [App Opapp [Var (Long «List» (Short «map»)); Var (Short «source_eval_init_compile_dec»)]; Var (Short «v1»)]]) -/
def source_eval_init_compile_decs_v : v :=
  Closure (merge_env from_cakeProg_env_129 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [Ident («namespace».Short (implode (lit "source_eval_init_prelude"))),
        App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                Ident («namespace».Short (implode (lit "source_eval_init_compile_dec")))],
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: from_cakeProg_env_130 =
  write «source_eval_init_compile_decs» source_eval_init_compile_decs_v from_cakeProg_env_129 -/
def from_cakeProg_env_130 : sem_env v :=
  write (implode (lit "source_eval_init_compile_decs")) source_eval_init_compile_decs_v from_cakeProg_env_129

/- HOL4: source_eval_init_inc_compile_decs_v =
  Closure (merge_env from_cakeProg_env_130 (merge_env from_flatProg_env_54 init_env)) «v1»
    (App Opapp
       [App Opapp [Var (Long «List» (Short «map»)); Var (Short «source_eval_init_compile_dec»)]; Var (Short «v1»)]) -/
def source_eval_init_inc_compile_decs_v : v :=
  Closure (merge_env from_cakeProg_env_130 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
            Ident («namespace».Short (implode (lit "source_eval_init_compile_dec")))],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_cakeProg_env_131 =
  write «source_eval_init_inc_compile_decs» source_eval_init_inc_compile_decs_v from_cakeProg_env_130 -/
def from_cakeProg_env_131 : sem_env v :=
  write (implode (lit "source_eval_init_inc_compile_decs")) source_eval_init_inc_compile_decs_v from_cakeProg_env_130

/- HOL4: flatlang_smartif_v =
  Closure (merge_env from_cakeProg_env_131 (merge_env from_flatProg_env_54 init_env)) «v22»
    (Fun «v19»
       (Fun «v20»
          (Fun «v21»
             (Mat (Var (Short «v19»))
                [(Pcon (SOME (Long «explorerProg» (Short «Con»)))
                    [Pvar «v14»;
                     Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «v12»; Pcon (SOME (Short «Some»)) [Pvar «v11»]]];
                     Pcon (SOME (Short «[]»)) []],
                  If (App (Test Equal IntT) [Var (Short «v11»); Var (Short «flatlang_bool_id»)])
                    (If
                       (App (Test Equal IntT)
                          [Var (Short «v12»); Var (Long «from_bvlProg» (Short «backend_common_true_tag»))])
                       (Var (Short «v20»))
                       (If
                          (App (Test Equal IntT)
                             [Var (Short «v12»); Var (Long «from_bvlProg» (Short «backend_common_false_tag»))])
                          (Var (Short «v21»))
                          (Con (SOME (Long «explorerProg» (Short «If»)))
                             [Var (Short «v22»); Var (Short «v19»); Var (Short «v20»); Var (Short «v21»)])))
                    (Con (SOME (Long «explorerProg» (Short «If»)))
                       [Var (Short «v22»); Var (Short «v19»); Var (Short «v20»); Var (Short «v21»)]));
                 (Pvar «v18»,
                  Con (SOME (Long «explorerProg» (Short «If»)))
                    [Var (Short «v22»); Var (Short «v19»); Var (Short «v20»); Var (Short «v21»)])])))) -/
def flatlang_smartif_v : v :=
  Closure (merge_env from_cakeProg_env_131 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v22"))
    (Fun (implode (lit "v19"))
      (Fun (implode (lit "v20"))
        (Fun (implode (lit "v21"))
          (Mat (Ident («namespace».Short (implode (lit "v19"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                  [Pvar (implode (lit "v14")),
                    Pcon (some («namespace».Short (implode (lit "Some"))))
                      [Pcon none
                          [Pvar (implode (lit "v12")),
                            Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))]]],
                    Pcon (some («namespace».Short (implode (lit "[]")))) []],
                ast.If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v11"))),
                      Ident («namespace».Short (implode (lit "flatlang_bool_id")))])
                  (ast.If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v12"))),
                        Ident
                          («namespace».Long (implode (lit "from_bvlProg"))
                            («namespace».Short (implode (lit "backend_common_true_tag"))))])
                    (Ident («namespace».Short (implode (lit "v20"))))
                    (ast.If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Ident
                            («namespace».Long (implode (lit "from_bvlProg"))
                              («namespace».Short (implode (lit "backend_common_false_tag"))))])
                      (Ident («namespace».Short (implode (lit "v21"))))
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                        [Ident («namespace».Short (implode (lit "v22"))),
                          Ident («namespace».Short (implode (lit "v19"))),
                          Ident («namespace».Short (implode (lit "v20"))),
                          Ident («namespace».Short (implode (lit "v21")))])))
                  (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                    [Ident («namespace».Short (implode (lit "v22"))), Ident («namespace».Short (implode (lit "v19"))),
                      Ident («namespace».Short (implode (lit "v20"))),
                      Ident («namespace».Short (implode (lit "v21")))])),
              (Pvar (implode (lit "v18")),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                  [Ident («namespace».Short (implode (lit "v22"))), Ident («namespace».Short (implode (lit "v19"))),
                    Ident («namespace».Short (implode (lit "v20"))),
                    Ident («namespace».Short (implode (lit "v21")))])]))))

/- HOL4: from_cakeProg_env_132 = write «flatlang_smartif» flatlang_smartif_v from_cakeProg_env_131 -/
def from_cakeProg_env_132 : sem_env v :=
  write (implode (lit "flatlang_smartif")) flatlang_smartif_v from_cakeProg_env_131

/- HOL4: from_cakeProg_env_133 =
  write_cons «Pos» (2,TypeStamp «Pos» 162 1)
    (write_cons «Emptypos» (0,TypeStamp «Emptypos» 162 0) from_cakeProg_env_132) -/
def from_cakeProg_env_133 : sem_env v :=
  write_cons (implode (lit "Pos")) (2, TypeStamp (implode (lit "Pos")) 162 1)
    (write_cons (implode (lit "Emptypos")) (0, TypeStamp (implode (lit "Emptypos")) 162 0) from_cakeProg_env_132)

/- HOL4: from_cakeProg_env_134 =
  write_cons «Liteq» (1,TypeStamp «Liteq» 163 1)
    (write_cons «Tagleneq» (2,TypeStamp «Tagleneq» 163 0) from_cakeProg_env_133) -/
def from_cakeProg_env_134 : sem_env v :=
  write_cons (implode (lit "Liteq")) (1, TypeStamp (implode (lit "Liteq")) 163 1)
    (write_cons (implode (lit "Tagleneq")) (2, TypeStamp (implode (lit "Tagleneq")) 163 0) from_cakeProg_env_133)

/- HOL4: from_cakeProg_env_135 =
  write_cons «True_1» (0,TypeStamp «True_1» 164 4)
    (write_cons «Disj» (2,TypeStamp «Disj» 164 3)
       (write_cons «Conj» (2,TypeStamp «Conj» 164 2)
          (write_cons «Not» (1,TypeStamp «Not» 164 1)
             (write_cons «Postest» (2,TypeStamp «Postest» 164 0) from_cakeProg_env_134)))) -/
def from_cakeProg_env_135 : sem_env v :=
  write_cons (implode (lit "True_1")) (0, TypeStamp (implode (lit "True_1")) 164 4)
    (write_cons (implode (lit "Disj")) (2, TypeStamp (implode (lit "Disj")) 164 3)
      (write_cons (implode (lit "Conj")) (2, TypeStamp (implode (lit "Conj")) 164 2)
        (write_cons (implode (lit "Not")) (1, TypeStamp (implode (lit "Not")) 164 1)
          (write_cons (implode (lit "Postest")) (2, TypeStamp (implode (lit "Postest")) 164 0) from_cakeProg_env_134))))

/- HOL4: pattern_comp_is_true_v =
  Closure (merge_env from_cakeProg_env_135 (merge_env from_flatProg_env_54 init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Postest»)) [Pvar «v2»; Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Not»)) [Pvar «v3»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Conj»)) [Pvar «v5»; Pvar «v4»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Disj»)) [Pvar «v7»; Pvar «v6»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «True_1»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def pattern_comp_is_true_v : v :=
  Closure (merge_env from_cakeProg_env_135 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Postest"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Not")))) [Pvar (implode (lit "v3"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Conj")))) [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Disj")))) [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "True_1")))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])

/- HOL4: from_cakeProg_env_136 = write «pattern_comp_is_true» pattern_comp_is_true_v from_cakeProg_env_135 -/
def from_cakeProg_env_136 : sem_env v :=
  write (implode (lit "pattern_comp_is_true")) pattern_comp_is_true_v from_cakeProg_env_135

/- HOL4: from_cakeProg_env_137 =
  write_cons «Ref» (1,TypeStamp «Ref» 165 4)
    (write_cons «Lit» (1,TypeStamp «Lit» 165 3)
       (write_cons «Or_1» (2,TypeStamp «Or_1» 165 2)
          (write_cons «Cons» (2,TypeStamp «Cons» 165 1)
             (write_cons «Any» (0,TypeStamp «Any» 165 0) from_cakeProg_env_136)))) -/
def from_cakeProg_env_137 : sem_env v :=
  write_cons (implode (lit "Ref")) (1, TypeStamp (implode (lit "Ref")) 165 4)
    (write_cons (implode (lit "Lit")) (1, TypeStamp (implode (lit "Lit")) 165 3)
      (write_cons (implode (lit "Or_1")) (2, TypeStamp (implode (lit "Or_1")) 165 2)
        (write_cons (implode (lit "Cons")) (2, TypeStamp (implode (lit "Cons")) 165 1)
          (write_cons (implode (lit "Any")) (0, TypeStamp (implode (lit "Any")) 165 0) from_cakeProg_env_136))))

/- HOL4: pattern_comp_is_any_v =
  Recclosure (merge_env from_cakeProg_env_137 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_comp_is_any»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «Any»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «Cons»)) [Pvar «v2»; Pvar «v1»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «Or_1»)) [Pvar «v4»; Pvar «v3»],
          Log Orelse (App Opapp [Var (Short «pattern_comp_is_any»); Var (Short «v4»)])
            (App Opapp [Var (Short «pattern_comp_is_any»); Var (Short «v3»)]));
         (Pcon (SOME (Short «Lit»)) [Pvar «v5»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «Ref»)) [Pvar «v6»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])]
    «pattern_comp_is_any» -/
def pattern_comp_is_any_v : v :=
  Recclosure (merge_env from_cakeProg_env_137 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_comp_is_any"), implode (lit "v7"),
        Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(Pcon (some («namespace».Short (implode (lit "Any")))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "Cons"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "Or_1"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "pattern_comp_is_any"))),
                    Ident («namespace».Short (implode (lit "v4")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "pattern_comp_is_any"))),
                    Ident («namespace».Short (implode (lit "v3")))])),
            (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v5"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "Ref")))) [Pvar (implode (lit "v6"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])]
    (implode (lit "pattern_comp_is_any"))

/- HOL4: from_cakeProg_env_138 = write «pattern_comp_is_any» pattern_comp_is_any_v from_cakeProg_env_137 -/
def from_cakeProg_env_138 : sem_env v :=
  write (implode (lit "pattern_comp_is_any")) pattern_comp_is_any_v from_cakeProg_env_137

/- HOL4: pattern_comp_take_until_any_v =
  Recclosure (merge_env from_cakeProg_env_138 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_comp_take_until_any»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              If (App Opapp [Var (Short «pattern_comp_is_any»); Var (Short «v2»)])
                (Con (SOME (Short «::»)) [Con NONE [Var (Short «v2»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []])
                (Con (SOME (Short «::»))
                   [Con NONE [Var (Short «v2»); Var (Short «v1»)];
                    App Opapp [Var (Short «pattern_comp_take_until_any»); Var (Short «v3»)]]))])])]
    «pattern_comp_take_until_any» -/
def pattern_comp_take_until_any_v : v :=
  Recclosure (merge_env from_cakeProg_env_138 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_comp_take_until_any"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    ast.If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "pattern_comp_is_any"))),
                          Ident («namespace».Short (implode (lit "v2")))])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "pattern_comp_take_until_any"))),
                              Ident («namespace».Short (implode (lit "v3")))]]))])])]
    (implode (lit "pattern_comp_take_until_any"))

/- HOL4: from_cakeProg_env_139 = write «pattern_comp_take_until_any» pattern_comp_take_until_any_v from_cakeProg_env_138 -/
def from_cakeProg_env_139 : sem_env v :=
  write (implode (lit "pattern_comp_take_until_any")) pattern_comp_take_until_any_v from_cakeProg_env_138

/- HOL4: from_cakeProg_env_140 =
  write_cons «If» (3,TypeStamp «If» 166 3)
    (write_cons «Typefail» (0,TypeStamp «Typefail» 166 2)
       (write_cons «Fail_2» (0,TypeStamp «Fail_2» 166 1)
          (write_cons «Leaf» (1,TypeStamp «Leaf» 166 0) from_cakeProg_env_139))) -/
def from_cakeProg_env_140 : sem_env v :=
  write_cons (implode (lit "If")) (3, TypeStamp (implode (lit "If")) 166 3)
    (write_cons (implode (lit "Typefail")) (0, TypeStamp (implode (lit "Typefail")) 166 2)
      (write_cons (implode (lit "Fail_2")) (0, TypeStamp (implode (lit "Fail_2")) 166 1)
        (write_cons (implode (lit "Leaf")) (1, TypeStamp (implode (lit "Leaf")) 166 0) from_cakeProg_env_139)))

/- HOL4: pattern_comp_is_or_row_v =
  Closure (merge_env from_cakeProg_env_140 (merge_env from_flatProg_env_54 init_env)) «v9»
    (Mat (Var (Short «v9»))
       [(Pcon NONE [Pvar «v8»; Pvar «v7»],
         Mat (Var (Short «v8»))
           [(Pcon (SOME (Short «Any»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Cons»)) [Pvar «v2»; Pvar «v1»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Or_1»)) [Pvar «v4»; Pvar «v3»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Lit»)) [Pvar «v5»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Ref»)) [Pvar «v6»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])]) -/
def pattern_comp_is_or_row_v : v :=
  Closure (merge_env from_cakeProg_env_140 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v9"))
    (Mat (Ident («namespace».Short (implode (lit "v9"))))
      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon (some («namespace».Short (implode (lit "Any")))) [],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Cons"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Or_1"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v5"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Ref")))) [Pvar (implode (lit "v6"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])])

/- HOL4: from_cakeProg_env_141 = write «pattern_comp_is_or_row» pattern_comp_is_or_row_v from_cakeProg_env_140 -/
def from_cakeProg_env_141 : sem_env v :=
  write (implode (lit "pattern_comp_is_or_row")) pattern_comp_is_or_row_v from_cakeProg_env_140

/- HOL4: pattern_comp_is_const_row_v =
  Closure (merge_env from_cakeProg_env_141 (merge_env from_flatProg_env_54 init_env)) «v9»
    (Mat (Var (Short «v9»))
       [(Pcon NONE [Pvar «v8»; Pvar «v7»],
         Mat (Var (Short «v8»))
           [(Pcon (SOME (Short «Any»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Cons»)) [Pvar «v2»; Pvar «v1»],
             App Opapp [Var (Long «List» (Short «null»)); Var (Short «v1»)]);
            (Pcon (SOME (Short «Or_1»)) [Pvar «v4»; Pvar «v3»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Lit»)) [Pvar «v5»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Ref»)) [Pvar «v6»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])]) -/
def pattern_comp_is_const_row_v : v :=
  Closure (merge_env from_cakeProg_env_141 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v9"))
    (Mat (Ident («namespace».Short (implode (lit "v9"))))
      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon (some («namespace».Short (implode (lit "Any")))) [],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Cons"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                    Ident («namespace».Short (implode (lit "v1")))]),
              (Pcon (some («namespace».Short (implode (lit "Or_1"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v5"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Ref")))) [Pvar (implode (lit "v6"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])])

/- HOL4: from_cakeProg_env_142 = write «pattern_comp_is_const_row» pattern_comp_is_const_row_v from_cakeProg_env_141 -/
def from_cakeProg_env_142 : sem_env v :=
  write (implode (lit "pattern_comp_is_const_row")) pattern_comp_is_const_row_v from_cakeProg_env_141

/- HOL4: pattern_comp_move_const_up_v =
  Closure (merge_env from_cakeProg_env_142 (merge_env from_flatProg_env_54 init_env)) «v3»
    (Let (SOME «v2») (App Opapp [Var (Short «pattern_comp_take_until_any»); Var (Short «v3»)])
       (If
          (Log Orelse
             (App (Test (Compare Leq) IntT)
                [Lit (IntLit 5); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]])
             (App Opapp
                [App Opapp [Var (Long «List» (Short «exists»)); Var (Short «pattern_comp_is_or_row»)]; Var (Short «v2»)]))
          (Var (Short «v2»))
          (App ListAppend
             [App Opapp
                [App Opapp [Var (Long «List» (Short «filter»)); Var (Short «pattern_comp_is_const_row»)];
                 Var (Short «v2»)];
              App Opapp
                [App Opapp
                   [Var (Long «List» (Short «filter»));
                    Fun «v1»
                      (App (Arith Not BoolT) [App Opapp [Var (Short «pattern_comp_is_const_row»); Var (Short «v1»)]])];
                 Var (Short «v2»)]]))) -/
def pattern_comp_move_const_up_v : v :=
  Closure (merge_env from_cakeProg_env_142 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v3"))
    (Let (some (implode (lit "v2")))
      (App Opapp
        [Ident («namespace».Short (implode (lit "pattern_comp_take_until_any"))),
          Ident («namespace».Short (implode (lit "v3")))])
      (ast.If
        (Log Orelse
          (App (Test (Compare Leq) IntT)
            [ast.Lit (IntLit (int_of_num 5)),
              App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                  Ident («namespace».Short (implode (lit "v2")))]])
          (App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "exists")))),
                  Ident («namespace».Short (implode (lit "pattern_comp_is_or_row")))],
              Ident («namespace».Short (implode (lit "v2")))]))
        (Ident («namespace».Short (implode (lit "v2"))))
        (App ListAppend
          [App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "filter")))),
                    Ident («namespace».Short (implode (lit "pattern_comp_is_const_row")))],
                Ident («namespace».Short (implode (lit "v2")))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "filter")))),
                    Fun (implode (lit "v1"))
                      (App (Arith ast.Not BoolT)
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "pattern_comp_is_const_row"))),
                              Ident («namespace».Short (implode (lit "v1")))]])],
                Ident («namespace».Short (implode (lit "v2")))]])))

/- HOL4: from_cakeProg_env_143 = write «pattern_comp_move_const_up» pattern_comp_move_const_up_v from_cakeProg_env_142 -/
def from_cakeProg_env_143 : sem_env v :=
  write (implode (lit "pattern_comp_move_const_up")) pattern_comp_move_const_up_v from_cakeProg_env_142

/- HOL4: from_cakeProg_env_144 =
  write_cons «Refc» (0,TypeStamp «Refc» 167 2)
    (write_cons «Tupc» (1,TypeStamp «Tupc» 167 1)
       (write_cons «Tagc» (2,TypeStamp «Tagc» 167 0) from_cakeProg_env_143)) -/
def from_cakeProg_env_144 : sem_env v :=
  write_cons (implode (lit "Refc")) (0, TypeStamp (implode (lit "Refc")) 167 2)
    (write_cons (implode (lit "Tupc")) (1, TypeStamp (implode (lit "Tupc")) 167 1)
      (write_cons (implode (lit "Tagc")) (2, TypeStamp (implode (lit "Tagc")) 167 0) from_cakeProg_env_143))

/- HOL4: pattern_exh_ctor_keep_v =
  Recclosure (merge_env from_cakeProg_env_144 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_ctor_keep»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v2»)]; Var (Short «v4»)])
               (Con (SOME (Short «::»))
                  [Var (Short «v2»);
                   App Opapp [App Opapp [Var (Short «pattern_exh_ctor_keep»); Var (Short «v1»)]; Var (Short «v4»)]])
               (App Opapp [App Opapp [Var (Short «pattern_exh_ctor_keep»); Var (Short «v1»)]; Var (Short «v4»)]))]))]
    «pattern_exh_ctor_keep» -/
def pattern_exh_ctor_keep_v : v :=
  Recclosure (merge_env from_cakeProg_env_144 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_ctor_keep"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      Ident («namespace».Short (implode (lit "v4")))])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "pattern_exh_ctor_keep"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v4")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "pattern_exh_ctor_keep"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v4")))]))]))]
    (implode (lit "pattern_exh_ctor_keep"))

/- HOL4: from_cakeProg_env_145 = write «pattern_exh_ctor_keep» pattern_exh_ctor_keep_v from_cakeProg_env_144 -/
def from_cakeProg_env_145 : sem_env v :=
  write (implode (lit "pattern_exh_ctor_keep")) pattern_exh_ctor_keep_v from_cakeProg_env_144

/- HOL4: pattern_exh_ctor_inter_v =
  Closure (merge_env from_cakeProg_env_145 (merge_env from_flatProg_env_54 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «None»)) [],Var (Short «v4»));
           (Pcon (SOME (Short «Some»)) [Pvar «v2»],
            Mat (Var (Short «v4»))
              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Some»)) [Var (Short «v2»)]);
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                Con (SOME (Short «Some»))
                  [App Opapp [App Opapp [Var (Short «pattern_exh_ctor_keep»); Var (Short «v2»)]; Var (Short «v1»)]])])])) -/
def pattern_exh_ctor_inter_v : v :=
  Closure (merge_env from_cakeProg_env_145 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v4")))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
            Mat (Ident («namespace».Short (implode (lit "v4"))))
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v2")))]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "pattern_exh_ctor_keep"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          Ident («namespace».Short (implode (lit "v1")))]])])]))

/- HOL4: from_cakeProg_env_146 = write «pattern_exh_ctor_inter» pattern_exh_ctor_inter_v from_cakeProg_env_145 -/
def from_cakeProg_env_146 : sem_env v :=
  write (implode (lit "pattern_exh_ctor_inter")) pattern_exh_ctor_inter_v from_cakeProg_env_145

/- HOL4: pattern_exh_ctor_nub_v =
  Recclosure (merge_env from_cakeProg_env_146 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_ctor_nub»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          If (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v2»)]; Var (Short «v1»)])
            (App Opapp [Var (Short «pattern_exh_ctor_nub»); Var (Short «v1»)])
            (Con (SOME (Short «::»))
               [Var (Short «v2»); App Opapp [Var (Short «pattern_exh_ctor_nub»); Var (Short «v1»)]]))])]
    «pattern_exh_ctor_nub» -/
def pattern_exh_ctor_nub_v : v :=
  Recclosure (merge_env from_cakeProg_env_146 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_ctor_nub"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              ast.If
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v1")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "pattern_exh_ctor_nub"))),
                    Ident («namespace».Short (implode (lit "v1")))])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v2"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "pattern_exh_ctor_nub"))),
                        Ident («namespace».Short (implode (lit "v1")))]]))])]
    (implode (lit "pattern_exh_ctor_nub"))

/- HOL4: from_cakeProg_env_147 = write «pattern_exh_ctor_nub» pattern_exh_ctor_nub_v from_cakeProg_env_146 -/
def from_cakeProg_env_147 : sem_env v :=
  write (implode (lit "pattern_exh_ctor_nub")) pattern_exh_ctor_nub_v from_cakeProg_env_146

/- HOL4: pattern_exh_tag_ctors_v =
  Recclosure (merge_env from_cakeProg_env_147 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_tag_ctors»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con (SOME (Short «Tagc»)) [Var (Short «v2»); Var (Short «v1»)];
                 App Opapp [Var (Short «pattern_exh_tag_ctors»); Var (Short «v3»)]])])])] «pattern_exh_tag_ctors» -/
def pattern_exh_tag_ctors_v : v :=
  Recclosure (merge_env from_cakeProg_env_147 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_tag_ctors"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Tagc"))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_exh_tag_ctors"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])])]
    (implode (lit "pattern_exh_tag_ctors"))

/- HOL4: from_cakeProg_env_148 = write «pattern_exh_tag_ctors» pattern_exh_tag_ctors_v from_cakeProg_env_147 -/
def from_cakeProg_env_148 : sem_env v :=
  write (implode (lit "pattern_exh_tag_ctors")) pattern_exh_tag_ctors_v from_cakeProg_env_147

/- HOL4: pattern_exh_ctors_of_v =
  Closure (merge_env from_cakeProg_env_148 (merge_env from_flatProg_env_54 init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Any»)) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Cons»)) [Pvar «v6»; Pvar «v5»],
         Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «None»)) [],
             Con (SOME (Short «Some»))
               [Con (SOME (Short «::»))
                  [Con (SOME (Short «Tupc»)) [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v5»)]];
                   Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «Some»)) [Pvar «v4»],
             Mat (Var (Short «v4»))
               [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                 Mat (Var (Short «v2»))
                   [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                     Con (SOME (Short «Some»))
                       [App Opapp
                          [Var (Short «pattern_exh_ctor_nub»);
                           Con (SOME (Short «::»))
                             [Con (SOME (Short «Tagc»))
                                [Var (Short «v3»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v5»)]];
                              App Opapp [Var (Short «pattern_exh_tag_ctors»); Var (Short «v1»)]]]])])])]);
        (Pcon (SOME (Short «Or_1»)) [Pvar «v8»; Pvar «v7»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Lit»)) [Pvar «v9»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Ref»)) [Pvar «v10»],
         Con (SOME (Short «Some»)) [Con (SOME (Short «::»)) [Con (SOME (Short «Refc»)) []; Con (SOME (Short «[]»)) []]])]) -/
def pattern_exh_ctors_of_v : v :=
  Closure (merge_env from_cakeProg_env_148 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Any")))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Cons")))) [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "Some"))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Tupc"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "length")))),
                                Ident («namespace».Short (implode (lit "v5")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
                Mat (Ident («namespace».Short (implode (lit "v4"))))
                  [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                      Mat (Ident («namespace».Short (implode (lit "v2"))))
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "pattern_exh_ctor_nub"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con (some («namespace».Short (implode (lit "Tagc"))))
                                          [Ident («namespace».Short (implode (lit "v3"))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "length")))),
                                                Ident («namespace».Short (implode (lit "v5")))]],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "pattern_exh_tag_ctors"))),
                                            Ident («namespace».Short (implode (lit "v1")))]]]])])])]),
        (Pcon (some («namespace».Short (implode (lit "Or_1")))) [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Ref")))) [Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Refc")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []]])])

/- HOL4: from_cakeProg_env_149 = write «pattern_exh_ctors_of» pattern_exh_ctors_of_v from_cakeProg_env_148 -/
def from_cakeProg_env_149 : sem_env v :=
  write (implode (lit "pattern_exh_ctors_of")) pattern_exh_ctors_of_v from_cakeProg_env_148

/- HOL4: pattern_exh_col_ctors_v =
  Recclosure (merge_env from_cakeProg_env_149 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_col_ctors»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «pattern_exh_col_ctors»); Var (Short «v3»)]);
             (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
              App Opapp
                [App Opapp
                   [Var (Short «pattern_exh_ctor_inter»);
                    App Opapp [Var (Short «pattern_exh_ctors_of»); Var (Short «v2»)]];
                 App Opapp [Var (Short «pattern_exh_col_ctors»); Var (Short «v3»)]])])])] «pattern_exh_col_ctors» -/
def pattern_exh_col_ctors_v : v :=
  Recclosure (merge_env from_cakeProg_env_149 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_col_ctors"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "pattern_exh_col_ctors"))),
                        Ident («namespace».Short (implode (lit "v3")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_exh_ctor_inter"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "pattern_exh_ctors_of"))),
                                Ident («namespace».Short (implode (lit "v2")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_exh_col_ctors"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])])]
    (implode (lit "pattern_exh_col_ctors"))

/- HOL4: from_cakeProg_env_150 = write «pattern_exh_col_ctors» pattern_exh_col_ctors_v from_cakeProg_env_149 -/
def from_cakeProg_env_150 : sem_env v :=
  write (implode (lit "pattern_exh_col_ctors")) pattern_exh_col_ctors_v from_cakeProg_env_149

end from_cakeProg
