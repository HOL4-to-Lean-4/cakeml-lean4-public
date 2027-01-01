import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg1
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_closProg
open HOL
open ast (Andalso Arith BoolT CharT Compare Con Equality Explode FromTo Fun Ident IntLit IntT Leq ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar RoundDown StrLit StrT Strlen Test W64 WordT arith div_round lop opb pat prim_type test word_size)
open backend_common (closure_tag empty_metadata metadata partial_app_tag tra tuple_tag)
open closLang (Call Fn Handle Letrec Op Raise Tick pure)
open clos_annotate (alt_free no_overlap)
open clos_call (free)
open clos_known (gO_Int gO_None gO_NullTuple globalOpt inlD_Annotate inlD_LetInline inlD_Nothing inliningDecision)
open clos_to_bvl (force_thunk_code num_added_globals partial_app_label_table_loc)
open db_vars (db_var_set)
open explorerProg (BACKEND_COMMON_METADATA_TYPE BVL_EXP_TYPE CLOSLANG_EXP_TYPE)
open from_bvlProg (from_bvlProg_env_167)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (INT NUM build_state no_change_refs)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)

/- HOL4: clos_known_known_v =
  Recclosure (merge_env from_closProg_env_56 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_known_known»,«v151»,
      Fun «v152»
        (Fun «v153»
           (Fun «v154»
              (Mat (Var (Short «v152»))
                 [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v154»)]);
                  (Pcon (SOME (Short «::»)) [Pvar «v150»; Pvar «v149»],
                   Mat (Var (Short «v149»))
                     [(Pcon (SOME (Short «[]»)) [],
                       Mat (Var (Short «v150»))
                         [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                           Con NONE
                             [Con (SOME (Short «::»))
                                [Con NONE
                                   [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                      [Var (Short «v2»); Var (Short «v1»)];
                                    App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Long «from_bviProg» (Short «misc_any_el»)); Var (Short «v1»)];
                                          Var (Short «v153»)]; Con (SOME (Long «from_labProg» (Short «Other»))) []]];
                                 Con (SOME (Short «[]»)) []]; Var (Short «v154»)]);
                          (Pcon (SOME (Long «explorerProg» (Short «If_4»)))
                             [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
                           Let (SOME «v20»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                       Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]];
                                    Var (Short «v153»)]; Var (Short «v154»)])
                             (Mat (Var (Short «v20»))
                                [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                  Let (SOME «v17»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                              Con (SOME (Short «::»)) [Var (Short «v22»); Con (SOME (Short «[]»)) []]];
                                           Var (Short «v153»)]; Var (Short «v18»)])
                                    (Mat (Var (Short «v17»))
                                       [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                         Let (SOME «v14»)
                                           (App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                                     Con (SOME (Short «::»))
                                                       [Var (Short «v21»); Con (SOME (Short «[]»)) []]];
                                                  Var (Short «v153»)]; Var (Short «v15»)])
                                           (Mat (Var (Short «v14»))
                                              [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                                Let (SOME «v11»)
                                                  (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v19»)])
                                                  (Mat (Var (Short «v11»))
                                                     [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                                       Let (SOME «v8»)
                                                         (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v16»)])
                                                         (Mat (Var (Short «v8»))
                                                            [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                                              Let (SOME «v5»)
                                                                (App Opapp
                                                                   [Var (Long «List» (Short «hd»)); Var (Short «v13»)])
                                                                (Mat (Var (Short «v5»))
                                                                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                                                     Con NONE
                                                                       [Con (SOME (Short «::»))
                                                                          [Con NONE
                                                                             [Con
                                                                                (SOME
                                                                                   (Long «explorerProg» (Short «If_4»)))
                                                                                [Var (Short «v24»); Var (Short «v10»);
                                                                                 Var (Short «v7»); Var (Short «v4»)];
                                                                              App Opapp
                                                                                [App Opapp
                                                                                   [Var (Short «clos_known_merge»);
                                                                                    Var (Short «v6»)]; Var (Short «v3»)]];
                                                                           Con (SOME (Short «[]»)) []];
                                                                        Var (Short «v12»)])]))]))]))]))]))]));
                          (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v36»; Pvar «v35»; Pvar «v34»],
                           Let (SOME «v33»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                       Var (Short «v35»)]; Var (Short «v153»)]; Var (Short «v154»)])
                             (Mat (Var (Short «v33»))
                                [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                                  Let (SOME «v30»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                              Con (SOME (Short «::»)) [Var (Short «v34»); Con (SOME (Short «[]»)) []]];
                                           App ListAppend
                                             [App Opapp
                                                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                                                 Var (Short «v32»)]; Var (Short «v153»)]]; Var (Short «v31»)])
                                    (Mat (Var (Short «v30»))
                                       [(Pcon NONE [Pvar «v29»; Pvar «v28»],
                                         Let (SOME «v27»)
                                           (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v29»)])
                                           (Mat (Var (Short «v27»))
                                              [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                                                Con NONE
                                                  [Con (SOME (Short «::»))
                                                     [Con NONE
                                                        [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                                                           [Var (Short «v36»);
                                                            App Opapp
                                                              [App Opapp
                                                                 [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                                                               Var (Short «v32»)]; Var (Short «v26»)];
                                                         Var (Short «v25»)]; Con (SOME (Short «[]»)) []];
                                                   Var (Short «v28»)])]))]))]));
                          (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v44»; Pvar «v43»],
                           Let (SOME «v42»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                       Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]];
                                    Var (Short «v153»)]; Var (Short «v154»)])
                             (Mat (Var (Short «v42»))
                                [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                                  Let (SOME «v39») (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v41»)])
                                    (Mat (Var (Short «v39»))
                                       [(Pcon NONE [Pvar «v38»; Pvar «v37»],
                                         Con NONE
                                           [Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                                                    [Var (Short «v44»); Var (Short «v38»)];
                                                  Con (SOME (Long «from_labProg» (Short «Impossible»))) []];
                                               Con (SOME (Short «[]»)) []]; Var (Short «v40»)])]))]));
                          (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v59»; Pvar «v58»; Pvar «v57»],
                           Let (SOME «v56»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                       Con (SOME (Short «::»)) [Var (Short «v58»); Con (SOME (Short «[]»)) []]];
                                    Var (Short «v153»)]; Var (Short «v154»)])
                             (Mat (Var (Short «v56»))
                                [(Pcon NONE [Pvar «v55»; Pvar «v54»],
                                  Let (SOME «v53»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                              Con (SOME (Short «::»)) [Var (Short «v57»); Con (SOME (Short «[]»)) []]];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «from_labProg» (Short «Other»))) []; Var (Short «v153»)]];
                                        Var (Short «v54»)])
                                    (Mat (Var (Short «v53»))
                                       [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                                         Let (SOME «v50»)
                                           (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v55»)])
                                           (Mat (Var (Short «v50»))
                                              [(Pcon NONE [Pvar «v49»; Pvar «v48»],
                                                Let (SOME «v47»)
                                                  (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v52»)])
                                                  (Mat (Var (Short «v47»))
                                                     [(Pcon NONE [Pvar «v46»; Pvar «v45»],
                                                       Con NONE
                                                         [Con (SOME (Short «::»))
                                                            [Con NONE
                                                               [Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                                                                  [Var (Short «v59»); Var (Short «v49»);
                                                                   Var (Short «v46»)];
                                                                App Opapp
                                                                  [App Opapp
                                                                     [Var (Short «clos_known_merge»); Var (Short «v48»)];
                                                                   Var (Short «v45»)]]; Con (SOME (Short «[]»)) []];
                                                          Var (Short «v51»)])]))]))]))]));
                          (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v67»; Pvar «v66»],
                           Let (SOME «v65»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                       Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]];
                                    Var (Short «v153»)]; Var (Short «v154»)])
                             (Mat (Var (Short «v65»))
                                [(Pcon NONE [Pvar «v64»; Pvar «v63»],
                                  Let (SOME «v62») (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v64»)])
                                    (Mat (Var (Short «v62»))
                                       [(Pcon NONE [Pvar «v61»; Pvar «v60»],
                                         Con NONE
                                           [Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Con (SOME (Long «explorerProg» (Short «Tick_4»)))
                                                    [Var (Short «v67»); Var (Short «v61»)]; Var (Short «v60»)];
                                               Con (SOME (Short «[]»)) []]; Var (Short «v63»)])]))]));
                          (Pcon (SOME (Long «explorerProg» (Short «Call_4»)))
                             [Pvar «v74»; Pvar «v73»; Pvar «v72»; Pvar «v71»],
                           Let (SOME «v70»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                       Var (Short «v71»)]; Var (Short «v153»)]; Var (Short «v154»)])
                             (Mat (Var (Short «v70»))
                                [(Pcon NONE [Pvar «v69»; Pvar «v68»],
                                  Con NONE
                                    [Con (SOME (Short «::»))
                                       [Con NONE
                                          [Con (SOME (Long «explorerProg» (Short «Call_4»)))
                                             [Var (Short «v74»); Var (Short «v73»); Var (Short «v72»);
                                              App Opapp
                                                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                                                 Var (Short «v69»)]];
                                           Con (SOME (Long «from_labProg» (Short «Other»))) []];
                                        Con (SOME (Short «[]»)) []]; Var (Short «v68»)])]));
                          (Pcon (SOME (Long «explorerProg» (Short «App_1»)))
                             [Pvar «v95»; Pvar «v94»; Pvar «v93»; Pvar «v92»],
                           Let (SOME «v91»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                       Var (Short «v92»)]; Var (Short «v153»)]; Var (Short «v154»)])
                             (Mat (Var (Short «v91»))
                                [(Pcon NONE [Pvar «v90»; Pvar «v89»],
                                  Let (SOME «v88»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                              Con (SOME (Short «::»)) [Var (Short «v93»); Con (SOME (Short «[]»)) []]];
                                           Var (Short «v153»)]; Var (Short «v89»)])
                                    (Mat (Var (Short «v88»))
                                       [(Pcon NONE [Pvar «v87»; Pvar «v86»],
                                         Let (SOME «v85»)
                                           (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v87»)])
                                           (Mat (Var (Short «v85»))
                                              [(Pcon NONE [Pvar «v84»; Pvar «v83»],
                                                Mat
                                                  (App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «clos_known_decide_inline»);
                                                               Var (Short «v151»)]; Var (Short «v83»)];
                                                         Var (Short «v94»)];
                                                      App Opapp [Var (Long «List» (Short «length»)); Var (Short «v92»)]])
                                                  [(Pcon (SOME (Short «Inld_nothing»)) [],
                                                    Con NONE
                                                      [Con (SOME (Short «::»))
                                                         [Con NONE
                                                            [Con (SOME (Long «explorerProg» (Short «App_1»)))
                                                               [Var (Short «v95»); Var (Short «v94»); Var (Short «v84»);
                                                                App Opapp
                                                                  [App Opapp
                                                                     [Var (Long «List» (Short «map»));
                                                                      Var (Short «fst»)]; Var (Short «v90»)]];
                                                             Con (SOME (Long «from_labProg» (Short «Other»))) []];
                                                          Con (SOME (Short «[]»)) []]; Var (Short «v86»)]);
                                                   (Pcon (SOME (Short «Inld_annotate»)) [Pvar «v75»],
                                                    Con NONE
                                                      [Con (SOME (Short «::»))
                                                         [Con NONE
                                                            [Con (SOME (Long «explorerProg» (Short «App_1»)))
                                                               [Var (Short «v95»);
                                                                Con (SOME (Short «Some»)) [Var (Short «v75»)];
                                                                Var (Short «v84»);
                                                                App Opapp
                                                                  [App Opapp
                                                                     [Var (Long «List» (Short «map»));
                                                                      Var (Short «fst»)]; Var (Short «v90»)]];
                                                             Con (SOME (Long «from_labProg» (Short «Other»))) []];
                                                          Con (SOME (Short «[]»)) []]; Var (Short «v86»)]);
                                                   (Pcon (SOME (Short «Inld_letinline»)) [Pvar «v82»],
                                                    Let (SOME «v81»)
                                                      (App Opapp
                                                         [App Opapp
                                                            [App Opapp
                                                               [App Opapp
                                                                  [Var (Short «clos_known_known»);
                                                                   App Opapp
                                                                     [Var (Short «clos_known_dec_inline_factor»);
                                                                      Var (Short «v151»)]];
                                                                Con (SOME (Short «::»))
                                                                  [Var (Short «v82»); Con (SOME (Short «[]»)) []]];
                                                             App Opapp
                                                               [App Opapp
                                                                  [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                                                                Var (Short «v90»)]]; Var (Short «v86»)])
                                                      (Mat (Var (Short «v81»))
                                                         [(Pcon NONE [Pvar «v80»; Pvar «v79»],
                                                           Let (SOME «v78»)
                                                             (App Opapp
                                                                [Var (Long «List» (Short «hd»)); Var (Short «v80»)])
                                                             (Mat (Var (Short «v78»))
                                                                [(Pcon NONE [Pvar «v77»; Pvar «v76»],
                                                                  If
                                                                    (App Opapp
                                                                       [Var (Short «closlang_pure»); Var (Short «v93»)])
                                                                    (Con NONE
                                                                       [Con (SOME (Short «::»))
                                                                          [Con NONE
                                                                             [Con
                                                                                (SOME
                                                                                   (Long «explorerProg» (Short «Let_3»)))
                                                                                [App Opapp
                                                                                   [App Opapp
                                                                                      [Var
                                                                                         (Short «backend_common_mk_cons»);
                                                                                       Var (Short «v95»)];
                                                                                    Lit (IntLit 0)];
                                                                                 App Opapp
                                                                                   [App Opapp
                                                                                      [Var (Long «List» (Short «map»));
                                                                                       Var (Short «fst»)];
                                                                                    Var (Short «v90»)];
                                                                                 App Opapp
                                                                                   [App Opapp
                                                                                      [App Opapp
                                                                                         [App Opapp
                                                                                            [Var
                                                                                               (Short
                                                                                                  «clos_known_mk_ticks»);
                                                                                             Var (Short «v95»)];
                                                                                          Lit (IntLit 1)];
                                                                                       App Opapp
                                                                                         [Var
                                                                                            (Long «List»
                                                                                               (Short «length»));
                                                                                          Var (Short «v92»)]];
                                                                                    Var (Short «v77»)]];
                                                                              Var (Short «v76»)];
                                                                           Con (SOME (Short «[]»)) []];
                                                                        Var (Short «v86»)])
                                                                    (Con NONE
                                                                       [Con (SOME (Short «::»))
                                                                          [Con NONE
                                                                             [Con
                                                                                (SOME
                                                                                   (Long «explorerProg» (Short «Let_3»)))
                                                                                [App Opapp
                                                                                   [App Opapp
                                                                                      [Var
                                                                                         (Short «backend_common_mk_cons»);
                                                                                       Var (Short «v95»)];
                                                                                    Lit (IntLit 0)];
                                                                                 App Opapp
                                                                                   [App Opapp
                                                                                      [Var (Long «List» (Short «snoc»));
                                                                                       Var (Short «v84»)];
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                         [Var
                                                                                            (Long «List» (Short «map»));
                                                                                          Var (Short «fst»)];
                                                                                       Var (Short «v90»)]];
                                                                                 App Opapp
                                                                                   [App Opapp
                                                                                      [App Opapp
                                                                                         [App Opapp
                                                                                            [Var
                                                                                               (Short
                                                                                                  «clos_known_mk_ticks»);
                                                                                             Var (Short «v95»)];
                                                                                          Lit (IntLit 1)];
                                                                                       App Opapp
                                                                                         [Var
                                                                                            (Long «List»
                                                                                               (Short «length»));
                                                                                          Var (Short «v92»)]];
                                                                                    Var (Short «v77»)]];
                                                                              Var (Short «v76»)];
                                                                           Con (SOME (Short «[]»)) []];
                                                                        Var (Short «v86»)]))]))]))])]))]))]));
                          (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                             [Pvar «v107»; Pvar «v106»; Pvar «v105»; Pvar «v104»; Pvar «v103»],
                           Let (SOME «v102»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                       Con (SOME (Short «::»)) [Var (Short «v103»); Con (SOME (Short «[]»)) []]];
                                    App ListAppend
                                      [App Opapp
                                         [App Opapp
                                            [Var (Long «from_bvlProg» (Short «rich_list_replicate_4»));
                                             Var (Short «v104»)]; Con (SOME (Long «from_labProg» (Short «Other»))) []];
                                       Var (Short «v153»)]]; Var (Short «v154»)])
                             (Mat (Var (Short «v102»))
                                [(Pcon NONE [Pvar «v101»; Pvar «v100»],
                                  Let (SOME «v99») (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v101»)])
                                    (Mat (Var (Short «v99»))
                                       [(Pcon NONE [Pvar «v98»; Pvar «v97»],
                                         Con NONE
                                           [Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Con (SOME (Long «explorerProg» (Short «Fn»)))
                                                    [Var (Short «v107»); Var (Short «v106»);
                                                     Con (SOME (Short «None»)) []; Var (Short «v104»);
                                                     Var (Short «v98»)];
                                                  Mat (Var (Short «v106»))
                                                    [(Pcon (SOME (Short «None»)) [],
                                                      Con (SOME (Long «from_labProg» (Short «Other»))) []);
                                                     (Pcon (SOME (Short «Some»)) [Pvar «v96»],
                                                      App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «clos_known_clos_approx»);
                                                                  App Opapp
                                                                    [Var
                                                                       (Long «from_labProg»
                                                                          (Short
                                                                             «clos_known_recordtypeconfigseldefinline_max_body_size»));
                                                                     Var (Short «v151»)]]; Var (Short «v96»)];
                                                            Var (Short «v104»)]; Var (Short «v103»)])]];
                                               Con (SOME (Short «[]»)) []]; Var (Short «v100»)])]))]));
                          (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                             [Pvar «v126»; Pvar «v125»; Pvar «v124»; Pvar «v123»; Pvar «v122»],
                           Let (SOME «v120»)
                             (Mat (Var (Short «v125»))
                                [(Pcon (SOME (Short «None»)) [],
                                  App Opapp
                                    [App Opapp
                                       [Var (Long «from_bvlProg» (Short «rich_list_replicate_4»));
                                        App Opapp [Var (Long «List» (Short «length»)); Var (Short «v123»)]];
                                     Con (SOME (Long «from_labProg» (Short «Other»))) []]);
                                 (Pcon (SOME (Short «Some»)) [Pvar «v121»],
                                  App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «clos_known_clos_gen_noinline»); Var (Short «v121»)];
                                        Lit (IntLit 0)]; Var (Short «v123»)])])
                             (Let (SOME «v114»)
                                (App Opapp
                                   [App Opapp
                                      [Var (Long «List» (Short «map»));
                                       Fun «v119»
                                         (Mat (Var (Short «v119»))
                                            [(Pcon NONE [Pvar «v118»; Pvar «v117»],
                                              Let (SOME «v116»)
                                                (App ListAppend
                                                   [App ListAppend
                                                      [App Opapp
                                                         [App Opapp
                                                            [Var (Long «from_bvlProg» (Short «rich_list_replicate_4»));
                                                             Var (Short «v118»)];
                                                          Con (SOME (Long «from_labProg» (Short «Other»))) []];
                                                       Var (Short «v120»)]; Var (Short «v153»)])
                                                (Let (SOME «v115»)
                                                   (App Opapp
                                                      [App Opapp
                                                         [App Opapp
                                                            [App Opapp
                                                               [Var (Short «clos_known_known»); Var (Short «v151»)];
                                                             Con (SOME (Short «::»))
                                                               [Var (Short «v117»); Con (SOME (Short «[]»)) []]];
                                                          Var (Short «v116»)]; Var (Short «v154»)])
                                                   (Con NONE
                                                      [Var (Short «v118»);
                                                       App Opapp
                                                         [Var (Short «fst»);
                                                          App Opapp
                                                            [Var (Long «List» (Short «hd»));
                                                             App Opapp [Var (Short «fst»); Var (Short «v115»)]]]])))])];
                                    Var (Short «v123»)])
                                (Let (SOME «v113»)
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                             Con (SOME (Short «::»)) [Var (Short «v122»); Con (SOME (Short «[]»)) []]];
                                          App ListAppend [Var (Short «v120»); Var (Short «v153»)]]; Var (Short «v154»)])
                                   (Mat (Var (Short «v113»))
                                      [(Pcon NONE [Pvar «v112»; Pvar «v111»],
                                        Let (SOME «v110»)
                                          (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v112»)])
                                          (Mat (Var (Short «v110»))
                                             [(Pcon NONE [Pvar «v109»; Pvar «v108»],
                                               Con NONE
                                                 [Con (SOME (Short «::»))
                                                    [Con NONE
                                                       [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                                                          [Var (Short «v126»); Var (Short «v125»);
                                                           Con (SOME (Short «None»)) []; Var (Short «v114»);
                                                           Var (Short «v109»)]; Var (Short «v108»)];
                                                     Con (SOME (Short «[]»)) []]; Var (Short «v111»)])]))]))));
                          (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v140»; Pvar «v139»; Pvar «v138»],
                           Let (SOME «v137»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                       Var (Short «v138»)]; Var (Short «v153»)]; Var (Short «v154»)])
                             (Mat (Var (Short «v137»))
                                [(Pcon NONE [Pvar «v136»; Pvar «v135»],
                                  Let (SOME «v134»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «clos_known_known_op»); Var (Short «v139»)];
                                           App Opapp
                                             [Var (Long «List» (Short «rev»));
                                              App Opapp
                                                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                                                 Var (Short «v136»)]]]; Var (Short «v135»)])
                                    (Mat (Var (Short «v134»))
                                       [(Pcon NONE [Pvar «v133»; Pvar «v132»],
                                         Let (SOME «v127»)
                                           (App Opapp
                                              [If (App Opapp [Var (Short «clos_known_isglobal»); Var (Short «v139»)])
                                                 (Mat
                                                    (App Opapp [Var (Short «clos_known_go_destapx»); Var (Short «v133»)])
                                                    [(Pcon (SOME (Short «Go_int»)) [Pvar «v129»],
                                                      Fun «v128»
                                                        (Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                                           [Var (Short «v140»);
                                                            Con (SOME (Long «explorerProg» (Short «Intop»)))
                                                              [Con (SOME (Long «explorerProg» (Short «Const_2»)))
                                                                 [Var (Short «v129»)]]; Var (Short «v128»)]));
                                                     (Pcon (SOME (Short «Go_nulltuple»)) [Pvar «v131»],
                                                      Fun «v130»
                                                        (Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                                           [Var (Short «v140»);
                                                            Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                                              [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                                                                 [Var (Short «v131»)]]; Var (Short «v130»)]));
                                                     (Pcon (SOME (Short «Go_none»)) [],
                                                      App Opapp
                                                        [App Opapp [Var (Short «clos_op_smartop»); Var (Short «v140»)];
                                                         Var (Short «v139»)])])
                                                 (App Opapp
                                                    [App Opapp [Var (Short «clos_op_smartop»); Var (Short «v140»)];
                                                     Var (Short «v139»)]);
                                               App Opapp
                                                 [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                                                  Var (Short «v136»)]])
                                           (Con NONE
                                              [Con (SOME (Short «::»))
                                                 [Con NONE [Var (Short «v127»); Var (Short «v133»)];
                                                  Con (SOME (Short «[]»)) []]; Var (Short «v132»)]))]))]))]);
                      (Pcon (SOME (Short «::»)) [Pvar «v148»; Pvar «v147»],
                       Let (SOME «v146»)
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                   Con (SOME (Short «::»)) [Var (Short «v150»); Con (SOME (Short «[]»)) []]];
                                Var (Short «v153»)]; Var (Short «v154»)])
                         (Mat (Var (Short «v146»))
                            [(Pcon NONE [Pvar «v145»; Pvar «v144»],
                              Let (SOME «v143»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «clos_known_known»); Var (Short «v151»)];
                                          Con (SOME (Short «::»)) [Var (Short «v148»); Var (Short «v147»)]];
                                       Var (Short «v153»)]; Var (Short «v144»)])
                                (Mat (Var (Short «v143»))
                                   [(Pcon NONE [Pvar «v142»; Pvar «v141»],
                                     Con NONE
                                       [App ListAppend [Var (Short «v145»); Var (Short «v142»)]; Var (Short «v141»)])]))]))])]))))]
    «clos_known_known» -/
def clos_known_known_v : v :=
  Recclosure (merge_env from_closProg_env_56 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_known_known"), implode (lit "v151"),
        Fun (implode (lit "v152"))
          (Fun (implode (lit "v153"))
            (Fun (implode (lit "v154"))
              (Mat (Ident («namespace».Short (implode (lit "v152"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                        Ident («namespace».Short (implode (lit "v154")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v150")), Pvar (implode (lit "v149"))],
                    Mat (Ident («namespace».Short (implode (lit "v149"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Mat (Ident («namespace».Short (implode (lit "v150"))))
                            [(Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            ast.App Opapp
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_bviProg"))
                                                            («namespace».Short (implode (lit "misc_any_el")))),
                                                        Ident («namespace».Short (implode (lit "v1")))],
                                                    Ident («namespace».Short (implode (lit "v153")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  []]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Ident («namespace».Short (implode (lit "v154")))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "If_4")))))
                                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                                    Pvar (implode (lit "v21"))],
                                ast.Let (some (implode (lit "v20")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                  Ident («namespace».Short (implode (lit "v151")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v23"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Ident («namespace».Short (implode (lit "v153")))],
                                      Ident («namespace».Short (implode (lit "v154")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v20"))))
                                    [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                        ast.Let (some (implode (lit "v17")))
                                          (ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                          Ident («namespace».Short (implode (lit "v151")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v22"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Ident («namespace».Short (implode (lit "v153")))],
                                              Ident («namespace».Short (implode (lit "v18")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v17"))))
                                            [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                                ast.Let (some (implode (lit "v14")))
                                                  (ast.App Opapp
                                                    [ast.App Opapp
                                                        [ast.App Opapp
                                                            [ast.App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "clos_known_known"))),
                                                                  Ident («namespace».Short (implode (lit "v151")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v21"))),
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]],
                                                          Ident («namespace».Short (implode (lit "v153")))],
                                                      Ident («namespace».Short (implode (lit "v15")))])
                                                  (Mat (Ident («namespace».Short (implode (lit "v14"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                                        ast.Let (some (implode (lit "v11")))
                                                          (ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "hd")))),
                                                              Ident («namespace».Short (implode (lit "v19")))])
                                                          (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v10")),
                                                                    Pvar (implode (lit "v9"))],
                                                                ast.Let (some (implode (lit "v8")))
                                                                  (ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "List"))
                                                                          («namespace».Short (implode (lit "hd")))),
                                                                      Ident («namespace».Short (implode (lit "v16")))])
                                                                  (Mat (Ident («namespace».Short (implode (lit "v8"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v7")),
                                                                            Pvar (implode (lit "v6"))],
                                                                        ast.Let (some (implode (lit "v5")))
                                                                          (ast.App Opapp
                                                                            [Ident
                                                                                («namespace».Long (implode (lit "List"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "hd")))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v13")))])
                                                                          (Mat
                                                                            (Ident
                                                                              («namespace».Short (implode (lit "v5"))))
                                                                            [(Pcon none
                                                                                  [Pvar (implode (lit "v4")),
                                                                                    Pvar (implode (lit "v3"))],
                                                                                Con none
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con none
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "explorerProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "If_4")))))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v24"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v10"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v7"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v4")))],
                                                                                            ast.App Opapp
                                                                                              [ast.App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "clos_known_merge"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v6")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v3")))]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "v12")))])]))]))]))]))]))])),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_3")))))
                                  [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                ast.Let (some (implode (lit "v33")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                  Ident («namespace».Short (implode (lit "v151")))],
                                              Ident («namespace».Short (implode (lit "v35")))],
                                          Ident («namespace».Short (implode (lit "v153")))],
                                      Ident («namespace».Short (implode (lit "v154")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v33"))))
                                    [(Pcon none [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                        ast.Let (some (implode (lit "v30")))
                                          (ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                          Ident («namespace».Short (implode (lit "v151")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v34"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  ast.App ListAppend
                                                    [ast.App Opapp
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "map")))),
                                                              Ident («namespace».Short (implode (lit "snd")))],
                                                          Ident («namespace».Short (implode (lit "v32")))],
                                                      Ident («namespace».Short (implode (lit "v153")))]],
                                              Ident («namespace».Short (implode (lit "v31")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v30"))))
                                            [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                                                ast.Let (some (implode (lit "v27")))
                                                  (ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "hd")))),
                                                      Ident («namespace».Short (implode (lit "v29")))])
                                                  (Mat (Ident («namespace».Short (implode (lit "v27"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con none
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Let_3")))))
                                                                      [Ident («namespace».Short (implode (lit "v36"))),
                                                                        ast.App Opapp
                                                                          [ast.App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "List"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "map")))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "fst")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v32")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v26")))],
                                                                    Ident («namespace».Short (implode (lit "v25")))],
                                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                                            Ident («namespace».Short (implode (lit "v28")))])]))]))])),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Raise_4")))))
                                  [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                                ast.Let (some (implode (lit "v42")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                  Ident («namespace».Short (implode (lit "v151")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v43"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Ident («namespace».Short (implode (lit "v153")))],
                                      Ident («namespace».Short (implode (lit "v154")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v42"))))
                                    [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                                        ast.Let (some (implode (lit "v39")))
                                          (ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "hd")))),
                                              Ident («namespace».Short (implode (lit "v41")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v39"))))
                                            [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Raise_4")))))
                                                              [Ident («namespace».Short (implode (lit "v44"))),
                                                                Ident («namespace».Short (implode (lit "v38")))],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short (implode (lit "Impossible")))))
                                                              []],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                                    Ident («namespace».Short (implode (lit "v40")))])]))])),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Handle_2")))))
                                  [Pvar (implode (lit "v59")), Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                                ast.Let (some (implode (lit "v56")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                  Ident («namespace».Short (implode (lit "v151")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v58"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Ident («namespace».Short (implode (lit "v153")))],
                                      Ident («namespace».Short (implode (lit "v154")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v56"))))
                                    [(Pcon none [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                                        ast.Let (some (implode (lit "v53")))
                                          (ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                          Ident («namespace».Short (implode (lit "v151")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v57"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short (implode (lit "Other")))))
                                                        [],
                                                      Ident («namespace».Short (implode (lit "v153")))]],
                                              Ident («namespace».Short (implode (lit "v54")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v53"))))
                                            [(Pcon none [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                                ast.Let (some (implode (lit "v50")))
                                                  (ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "hd")))),
                                                      Ident («namespace».Short (implode (lit "v55")))])
                                                  (Mat (Ident («namespace».Short (implode (lit "v50"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                                                        ast.Let (some (implode (lit "v47")))
                                                          (ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "hd")))),
                                                              Ident («namespace».Short (implode (lit "v52")))])
                                                          (Mat (Ident («namespace».Short (implode (lit "v47"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v46")),
                                                                    Pvar (implode (lit "v45"))],
                                                                Con none
                                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con none
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Handle_2")))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v59"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v49"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v46")))],
                                                                            ast.App Opapp
                                                                              [ast.App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "clos_known_merge"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v48")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v45")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []],
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "v51")))])]))]))]))])),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tick_4")))))
                                  [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                                ast.Let (some (implode (lit "v65")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                  Ident («namespace».Short (implode (lit "v151")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v66"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Ident («namespace».Short (implode (lit "v153")))],
                                      Ident («namespace».Short (implode (lit "v154")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v65"))))
                                    [(Pcon none [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                                        ast.Let (some (implode (lit "v62")))
                                          (ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "hd")))),
                                              Ident («namespace».Short (implode (lit "v64")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v62"))))
                                            [(Pcon none [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Tick_4")))))
                                                              [Ident («namespace».Short (implode (lit "v67"))),
                                                                Ident («namespace».Short (implode (lit "v61")))],
                                                            Ident («namespace».Short (implode (lit "v60")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                                    Ident («namespace».Short (implode (lit "v63")))])]))])),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Call_4")))))
                                  [Pvar (implode (lit "v74")), Pvar (implode (lit "v73")), Pvar (implode (lit "v72")),
                                    Pvar (implode (lit "v71"))],
                                ast.Let (some (implode (lit "v70")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                  Ident («namespace».Short (implode (lit "v151")))],
                                              Ident («namespace».Short (implode (lit "v71")))],
                                          Ident («namespace».Short (implode (lit "v153")))],
                                      Ident («namespace».Short (implode (lit "v154")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v70"))))
                                    [(Pcon none [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                                        Con none
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Call_4")))))
                                                      [Ident («namespace».Short (implode (lit "v74"))),
                                                        Ident («namespace».Short (implode (lit "v73"))),
                                                        Ident («namespace».Short (implode (lit "v72"))),
                                                        ast.App Opapp
                                                          [ast.App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "map")))),
                                                                Ident («namespace».Short (implode (lit "fst")))],
                                                            Ident («namespace».Short (implode (lit "v69")))]],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Other")))))
                                                      []],
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Ident («namespace».Short (implode (lit "v68")))])])),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "App_1")))))
                                  [Pvar (implode (lit "v95")), Pvar (implode (lit "v94")), Pvar (implode (lit "v93")),
                                    Pvar (implode (lit "v92"))],
                                ast.Let (some (implode (lit "v91")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                  Ident («namespace».Short (implode (lit "v151")))],
                                              Ident («namespace».Short (implode (lit "v92")))],
                                          Ident («namespace».Short (implode (lit "v153")))],
                                      Ident («namespace».Short (implode (lit "v154")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v91"))))
                                    [(Pcon none [Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
                                        ast.Let (some (implode (lit "v88")))
                                          (ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                          Ident («namespace».Short (implode (lit "v151")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v93"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Ident («namespace».Short (implode (lit "v153")))],
                                              Ident («namespace».Short (implode (lit "v89")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v88"))))
                                            [(Pcon none [Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                                                ast.Let (some (implode (lit "v85")))
                                                  (ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "hd")))),
                                                      Ident («namespace».Short (implode (lit "v87")))])
                                                  (Mat (Ident («namespace».Short (implode (lit "v85"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                                                        Mat
                                                          (ast.App Opapp
                                                            [ast.App Opapp
                                                                [ast.App Opapp
                                                                    [ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "clos_known_decide_inline"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v151")))],
                                                                      Ident («namespace».Short (implode (lit "v83")))],
                                                                  Ident («namespace».Short (implode (lit "v94")))],
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "length")))),
                                                                  Ident («namespace».Short (implode (lit "v92")))]])
                                                          [(Pcon
                                                                (some
                                                                  («namespace».Short (implode (lit "Inld_nothing"))))
                                                                [],
                                                              Con none
                                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con none
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "App_1")))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v95"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v94"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v84"))),
                                                                              ast.App Opapp
                                                                                [ast.App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "List"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "map")))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "fst")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v90")))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Other")))))
                                                                            []],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []],
                                                                  Ident («namespace».Short (implode (lit "v86")))]),
                                                            (Pcon
                                                                (some
                                                                  («namespace».Short (implode (lit "Inld_annotate"))))
                                                                [Pvar (implode (lit "v75"))],
                                                              Con none
                                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con none
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "App_1")))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v95"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Some"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v75")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v84"))),
                                                                              ast.App Opapp
                                                                                [ast.App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "List"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "map")))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "fst")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v90")))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Other")))))
                                                                            []],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []],
                                                                  Ident («namespace».Short (implode (lit "v86")))]),
                                                            (Pcon
                                                                (some
                                                                  («namespace».Short (implode (lit "Inld_letinline"))))
                                                                [Pvar (implode (lit "v82"))],
                                                              ast.Let (some (implode (lit "v81")))
                                                                (ast.App Opapp
                                                                  [ast.App Opapp
                                                                      [ast.App Opapp
                                                                          [ast.App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "clos_known_known"))),
                                                                                ast.App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "clos_known_dec_inline_factor"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v151")))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v82"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]],
                                                                        ast.App Opapp
                                                                          [ast.App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "List"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "map")))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "snd")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v90")))]],
                                                                    Ident («namespace».Short (implode (lit "v86")))])
                                                                (Mat (Ident («namespace».Short (implode (lit "v81"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v80")),
                                                                          Pvar (implode (lit "v79"))],
                                                                      ast.Let (some (implode (lit "v78")))
                                                                        (ast.App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "hd")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v80")))])
                                                                        (Mat
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v78"))))
                                                                          [(Pcon none
                                                                                [Pvar (implode (lit "v77")),
                                                                                  Pvar (implode (lit "v76"))],
                                                                              ast.If
                                                                                (ast.App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "closlang_pure"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v93")))])
                                                                                (Con none
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con none
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "explorerProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Let_3")))))
                                                                                              [ast.App Opapp
                                                                                                  [ast.App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "backend_common_mk_cons"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v95")))],
                                                                                                    Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num
                                                                                                          0))],
                                                                                                ast.App Opapp
                                                                                                  [ast.App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Long
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "List"))
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "map")))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "fst")))],
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v90")))],
                                                                                                ast.App Opapp
                                                                                                  [ast.App Opapp
                                                                                                      [ast.App Opapp
                                                                                                          [ast.App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "clos_known_mk_ticks"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v95")))],
                                                                                                            Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  1))],
                                                                                                        ast.App Opapp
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
                                                                                                                    "v92")))]],
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v77")))]],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v76")))],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v86")))])
                                                                                (Con none
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con none
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "explorerProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Let_3")))))
                                                                                              [ast.App Opapp
                                                                                                  [ast.App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "backend_common_mk_cons"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v95")))],
                                                                                                    Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num
                                                                                                          0))],
                                                                                                ast.App Opapp
                                                                                                  [ast.App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Long
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "List"))
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "snoc")))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v84")))],
                                                                                                    ast.App Opapp
                                                                                                      [ast.App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Long
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "List"))
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "map")))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "fst")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v90")))]],
                                                                                                ast.App Opapp
                                                                                                  [ast.App Opapp
                                                                                                      [ast.App Opapp
                                                                                                          [ast.App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "clos_known_mk_ticks"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v95")))],
                                                                                                            Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  1))],
                                                                                                        ast.App Opapp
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
                                                                                                                    "v92")))]],
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v77")))]],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v76")))],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "v86")))]))]))]))])]))]))])),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Fn")))))
                                  [Pvar (implode (lit "v107")), Pvar (implode (lit "v106")),
                                    Pvar (implode (lit "v105")), Pvar (implode (lit "v104")),
                                    Pvar (implode (lit "v103"))],
                                ast.Let (some (implode (lit "v102")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                  Ident («namespace».Short (implode (lit "v151")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v103"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          ast.App ListAppend
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_bvlProg"))
                                                          («namespace».Short (implode (lit "rich_list_replicate_4")))),
                                                      Ident («namespace».Short (implode (lit "v104")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short (implode (lit "Other")))))
                                                    []],
                                              Ident («namespace».Short (implode (lit "v153")))]],
                                      Ident («namespace».Short (implode (lit "v154")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v102"))))
                                    [(Pcon none [Pvar (implode (lit "v101")), Pvar (implode (lit "v100"))],
                                        ast.Let (some (implode (lit "v99")))
                                          (ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "hd")))),
                                              Ident («namespace».Short (implode (lit "v101")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v99"))))
                                            [(Pcon none [Pvar (implode (lit "v98")), Pvar (implode (lit "v97"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Fn")))))
                                                              [Ident («namespace».Short (implode (lit "v107"))),
                                                                Ident («namespace».Short (implode (lit "v106"))),
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  [],
                                                                Ident («namespace».Short (implode (lit "v104"))),
                                                                Ident («namespace».Short (implode (lit "v98")))],
                                                            Mat (Ident («namespace».Short (implode (lit "v106"))))
                                                              [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                    [],
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short (implode (lit "Other")))))
                                                                    []),
                                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                    [Pvar (implode (lit "v96"))],
                                                                  ast.App Opapp
                                                                    [ast.App Opapp
                                                                        [ast.App Opapp
                                                                            [ast.App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "clos_known_clos_approx"))),
                                                                                  ast.App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "from_labProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "clos_known_recordtypeconfigseldefinline_max_body_size")))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v151")))]],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v96")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v104")))],
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v103")))])]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                                    Ident («namespace».Short (implode (lit "v100")))])]))])),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Letrec_1")))))
                                  [Pvar (implode (lit "v126")), Pvar (implode (lit "v125")),
                                    Pvar (implode (lit "v124")), Pvar (implode (lit "v123")),
                                    Pvar (implode (lit "v122"))],
                                ast.Let (some (implode (lit "v120")))
                                  (Mat (Ident («namespace».Short (implode (lit "v125"))))
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_bvlProg"))
                                                    («namespace».Short (implode (lit "rich_list_replicate_4")))),
                                                ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "length")))),
                                                    Ident («namespace».Short (implode (lit "v123")))]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Other")))))
                                              []]),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v121"))],
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "clos_known_clos_gen_noinline"))),
                                                    Ident («namespace».Short (implode (lit "v121")))],
                                                Lit (IntLit (int_of_num 0))],
                                            Ident («namespace».Short (implode (lit "v123")))])])
                                  (ast.Let (some (implode (lit "v114")))
                                    (ast.App Opapp
                                      [ast.App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v119"))
                                              (Mat (Ident («namespace».Short (implode (lit "v119"))))
                                                [(Pcon none [Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                                                    ast.Let (some (implode (lit "v116")))
                                                      (ast.App ListAppend
                                                        [ast.App ListAppend
                                                            [ast.App Opapp
                                                                [ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "from_bvlProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "rich_list_replicate_4")))),
                                                                      Ident («namespace».Short (implode (lit "v118")))],
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short (implode (lit "Other")))))
                                                                    []],
                                                              Ident («namespace».Short (implode (lit "v120")))],
                                                          Ident («namespace».Short (implode (lit "v153")))])
                                                      (ast.Let (some (implode (lit "v115")))
                                                        (ast.App Opapp
                                                          [ast.App Opapp
                                                              [ast.App Opapp
                                                                  [ast.App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "clos_known_known"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v151")))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v117"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]],
                                                                Ident («namespace».Short (implode (lit "v116")))],
                                                            Ident («namespace».Short (implode (lit "v154")))])
                                                        (Con none
                                                          [Ident («namespace».Short (implode (lit "v118"))),
                                                            ast.App Opapp
                                                              [Ident («namespace».Short (implode (lit "fst"))),
                                                                ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "hd")))),
                                                                    ast.App Opapp
                                                                      [Ident («namespace».Short (implode (lit "fst"))),
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v115")))]]]])))])],
                                        Ident («namespace».Short (implode (lit "v123")))])
                                    (ast.Let (some (implode (lit "v113")))
                                      (ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                      Ident («namespace».Short (implode (lit "v151")))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v122"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              ast.App ListAppend
                                                [Ident («namespace».Short (implode (lit "v120"))),
                                                  Ident («namespace».Short (implode (lit "v153")))]],
                                          Ident («namespace».Short (implode (lit "v154")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v113"))))
                                        [(Pcon none [Pvar (implode (lit "v112")), Pvar (implode (lit "v111"))],
                                            ast.Let (some (implode (lit "v110")))
                                              (ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  Ident («namespace».Short (implode (lit "v112")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v110"))))
                                                [(Pcon none [Pvar (implode (lit "v109")), Pvar (implode (lit "v108"))],
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Letrec_1")))))
                                                                  [Ident («namespace».Short (implode (lit "v126"))),
                                                                    Ident («namespace».Short (implode (lit "v125"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "None"))))
                                                                      [],
                                                                    Ident («namespace».Short (implode (lit "v114"))),
                                                                    Ident («namespace».Short (implode (lit "v109")))],
                                                                Ident («namespace».Short (implode (lit "v108")))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Ident («namespace».Short (implode (lit "v111")))])]))])))),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Pvar (implode (lit "v140")), Pvar (implode (lit "v139")),
                                    Pvar (implode (lit "v138"))],
                                ast.Let (some (implode (lit "v137")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                  Ident («namespace».Short (implode (lit "v151")))],
                                              Ident («namespace».Short (implode (lit "v138")))],
                                          Ident («namespace».Short (implode (lit "v153")))],
                                      Ident («namespace».Short (implode (lit "v154")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v137"))))
                                    [(Pcon none [Pvar (implode (lit "v136")), Pvar (implode (lit "v135"))],
                                        ast.Let (some (implode (lit "v134")))
                                          (ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "clos_known_known_op"))),
                                                      Ident («namespace».Short (implode (lit "v139")))],
                                                  ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "rev")))),
                                                      ast.App Opapp
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "map")))),
                                                              Ident («namespace».Short (implode (lit "snd")))],
                                                          Ident («namespace».Short (implode (lit "v136")))]]],
                                              Ident («namespace».Short (implode (lit "v135")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v134"))))
                                            [(Pcon none [Pvar (implode (lit "v133")), Pvar (implode (lit "v132"))],
                                                ast.Let (some (implode (lit "v127")))
                                                  (ast.App Opapp
                                                    [ast.If
                                                        (ast.App Opapp
                                                          [Ident
                                                              («namespace».Short (implode (lit "clos_known_isglobal"))),
                                                            Ident («namespace».Short (implode (lit "v139")))])
                                                        (Mat
                                                          (ast.App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "clos_known_go_destapx"))),
                                                              Ident («namespace».Short (implode (lit "v133")))])
                                                          [(Pcon (some («namespace».Short (implode (lit "Go_int"))))
                                                                [Pvar (implode (lit "v129"))],
                                                              Fun (implode (lit "v128"))
                                                                (Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Op_2")))))
                                                                  [Ident («namespace».Short (implode (lit "v140"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Intop")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Const_2")))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v129")))]],
                                                                    Ident («namespace».Short (implode (lit "v128")))])),
                                                            (Pcon
                                                                (some
                                                                  («namespace».Short (implode (lit "Go_nulltuple"))))
                                                                [Pvar (implode (lit "v131"))],
                                                              Fun (implode (lit "v130"))
                                                                (Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Op_2")))))
                                                                  [Ident («namespace».Short (implode (lit "v140"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Blockop")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Cons_1")))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v131")))]],
                                                                    Ident («namespace».Short (implode (lit "v130")))])),
                                                            (Pcon (some («namespace».Short (implode (lit "Go_none"))))
                                                                [],
                                                              ast.App Opapp
                                                                [ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "clos_op_smartop"))),
                                                                      Ident («namespace».Short (implode (lit "v140")))],
                                                                  Ident («namespace».Short (implode (lit "v139")))])])
                                                        (ast.App Opapp
                                                          [ast.App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "clos_op_smartop"))),
                                                                Ident («namespace».Short (implode (lit "v140")))],
                                                            Ident («namespace».Short (implode (lit "v139")))]),
                                                      ast.App Opapp
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "map")))),
                                                              Ident («namespace».Short (implode (lit "fst")))],
                                                          Ident («namespace».Short (implode (lit "v136")))]])
                                                  (Con none
                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con none
                                                            [Ident («namespace».Short (implode (lit "v127"))),
                                                              Ident («namespace».Short (implode (lit "v133")))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Ident («namespace».Short (implode (lit "v132")))]))]))]))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v148")), Pvar (implode (lit "v147"))],
                          ast.Let (some (implode (lit "v146")))
                            (ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                            Ident («namespace».Short (implode (lit "v151")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v150"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Ident («namespace».Short (implode (lit "v153")))],
                                Ident («namespace».Short (implode (lit "v154")))])
                            (Mat (Ident («namespace».Short (implode (lit "v146"))))
                              [(Pcon none [Pvar (implode (lit "v145")), Pvar (implode (lit "v144"))],
                                  ast.Let (some (implode (lit "v143")))
                                    (ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                                    Ident («namespace».Short (implode (lit "v151")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v148"))),
                                                    Ident («namespace».Short (implode (lit "v147")))]],
                                            Ident («namespace».Short (implode (lit "v153")))],
                                        Ident («namespace».Short (implode (lit "v144")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v143"))))
                                      [(Pcon none [Pvar (implode (lit "v142")), Pvar (implode (lit "v141"))],
                                          Con none
                                            [ast.App ListAppend
                                                [Ident («namespace».Short (implode (lit "v145"))),
                                                  Ident («namespace».Short (implode (lit "v142")))],
                                              Ident («namespace».Short (implode (lit "v141")))])]))]))])]))))]
    (implode (lit "clos_known_known"))

/- HOL4: from_closProg_env_57 = write «clos_known_known» clos_known_known_v from_closProg_env_56 -/
def from_closProg_env_57 : sem_env v :=
  write (implode (lit "clos_known_known")) clos_known_known_v from_closProg_env_56

/- HOL4: clos_ticks_remove_ticks_v =
  Recclosure (merge_env from_closProg_env_57 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_ticks_remove_ticks»,«v46»,
      Mat (Var (Short «v46»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v45»; Pvar «v44»],
          Mat (Var (Short «v44»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v45»))
                [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «If_4»)))
                       [Var (Short «v6»);
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_ticks_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_ticks_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_ticks_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                       [Var (Short «v9»); App Opapp [Var (Short «clos_ticks_remove_ticks»); Var (Short «v8»)];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_ticks_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v11»; Pvar «v10»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                       [Var (Short «v11»);
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_ticks_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                       [Var (Short «v14»);
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_ticks_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]]];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_ticks_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v16»; Pvar «v15»],
                  App Opapp
                    [Var (Short «clos_ticks_remove_ticks»);
                     Con (SOME (Short «::»)) [Var (Short «v15»); Con (SOME (Short «[]»)) []]]);
                 (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Call_4»)))
                       [Var (Short «v20»); Lit (IntLit 0); Var (Short «v18»);
                        App Opapp [Var (Short «clos_ticks_remove_ticks»); Var (Short «v17»)]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «App_1»)))
                       [Var (Short «v24»); Var (Short «v23»);
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_ticks_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v22»); Con (SOME (Short «[]»)) []]]];
                        App Opapp [Var (Short «clos_ticks_remove_ticks»); Var (Short «v21»)]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                    [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Fn»)))
                       [Var (Short «v29»); Var (Short «v28»); Var (Short «v27»); Var (Short «v26»);
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_ticks_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v25»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                    [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»; Pvar «v34»],
                  Let (SOME «v30»)
                    (App Opapp
                       [App Opapp
                          [Var (Long «List» (Short «map»));
                           Fun «v33»
                             (Mat (Var (Short «v33»))
                                [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                                  Con NONE
                                    [Var (Short «v32»);
                                     App Opapp
                                       [Var (Long «List» (Short «hd»));
                                        App Opapp
                                          [Var (Short «clos_ticks_remove_ticks»);
                                           Con (SOME (Short «::»)) [Var (Short «v31»); Con (SOME (Short «[]»)) []]]]])])];
                        Var (Short «v35»)])
                    (Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                          [Var (Short «v38»); Var (Short «v37»); Var (Short «v36»); Var (Short «v30»);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [Var (Short «clos_ticks_remove_ticks»);
                                 Con (SOME (Short «::»)) [Var (Short «v34»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]));
                 (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v41»; Pvar «v40»; Pvar «v39»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                       [Var (Short «v41»); Var (Short «v40»);
                        App Opapp [Var (Short «clos_ticks_remove_ticks»); Var (Short «v39»)]];
                     Con (SOME (Short «[]»)) []])]);
             (Pcon (SOME (Short «::»)) [Pvar «v43»; Pvar «v42»],
              Con (SOME (Short «::»))
                [App Opapp
                   [Var (Long «List» (Short «hd»));
                    App Opapp
                      [Var (Short «clos_ticks_remove_ticks»);
                       Con (SOME (Short «::»)) [Var (Short «v45»); Con (SOME (Short «[]»)) []]]];
                 App Opapp
                   [Var (Short «clos_ticks_remove_ticks»);
                    Con (SOME (Short «::»)) [Var (Short «v43»); Var (Short «v42»)]]])])])] «clos_ticks_remove_ticks» -/
def clos_ticks_remove_ticks_v : v :=
  Recclosure (merge_env from_closProg_env_57 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_ticks_remove_ticks"), implode (lit "v46"),
        Mat (Ident («namespace».Short (implode (lit "v46"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
              Mat (Ident («namespace».Short (implode (lit "v44"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v45"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "If_4")))))
                            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                              Pvar (implode (lit "v3"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "If_4")))))
                                [Ident («namespace».Short (implode (lit "v6"))),
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v5"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_3")))))
                            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_3")))))
                                [Ident («namespace».Short (implode (lit "v9"))),
                                  ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Raise_4")))))
                            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Raise_4")))))
                                [Ident («namespace».Short (implode (lit "v11"))),
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v10"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Handle_2")))))
                            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Handle_2")))))
                                [Ident («namespace».Short (implode (lit "v14"))),
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v13"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v12"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tick_4")))))
                            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                          ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v15"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_4")))))
                            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                              Pvar (implode (lit "v17"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_4")))))
                                [Ident («namespace».Short (implode (lit "v20"))), Lit (IntLit (int_of_num 0)),
                                  Ident («namespace».Short (implode (lit "v18"))),
                                  ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                      Ident («namespace».Short (implode (lit "v17")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "App_1")))))
                            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                              Pvar (implode (lit "v21"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App_1")))))
                                [Ident («namespace».Short (implode (lit "v24"))),
                                  Ident («namespace».Short (implode (lit "v23"))),
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v22"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                      Ident («namespace».Short (implode (lit "v21")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Fn")))))
                            [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                              Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fn")))))
                                [Ident («namespace».Short (implode (lit "v29"))),
                                  Ident («namespace».Short (implode (lit "v28"))),
                                  Ident («namespace».Short (implode (lit "v27"))),
                                  Ident («namespace».Short (implode (lit "v26"))),
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v25"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Letrec_1")))))
                            [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                              Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                          ast.Let (some (implode (lit "v30")))
                            (ast.App Opapp
                              [ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Fun (implode (lit "v33"))
                                      (Mat (Ident («namespace».Short (implode (lit "v33"))))
                                        [(Pcon none [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v32"))),
                                                ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    ast.App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v31"))),
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]])])],
                                Ident («namespace».Short (implode (lit "v35")))])
                            (Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Letrec_1")))))
                                  [Ident («namespace».Short (implode (lit "v38"))),
                                    Ident («namespace».Short (implode (lit "v37"))),
                                    Ident («namespace».Short (implode (lit "v36"))),
                                    Ident («namespace».Short (implode (lit "v30"))),
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v34"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_2")))))
                            [Pvar (implode (lit "v41")), Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_2")))))
                                [Ident («namespace».Short (implode (lit "v41"))),
                                  Ident («namespace».Short (implode (lit "v40"))),
                                  ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                      Ident («namespace».Short (implode (lit "v39")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []])]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [ast.App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v45"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v43"))),
                                Ident («namespace».Short (implode (lit "v42")))]]])])])]
    (implode (lit "clos_ticks_remove_ticks"))

/- HOL4: from_closProg_env_58 = write «clos_ticks_remove_ticks» clos_ticks_remove_ticks_v from_closProg_env_57 -/
def from_closProg_env_58 : sem_env v :=
  write (implode (lit "clos_ticks_remove_ticks")) clos_ticks_remove_ticks_v from_closProg_env_57

/- HOL4: clos_letop_var_list_v =
  Recclosure (merge_env from_closProg_env_58 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_letop_var_list»,«v46»,
      Fun «v47»
        (Fun «v48»
           (Mat (Con NONE [Var (Short «v47»); Var (Short «v48»)])
              [(Pcon NONE [Pvar «v45»; Pvar «v44»],
                Mat (Var (Short «v45»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «v44»))
                      [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v43»; Pvar «v42»],
                    Mat (Var (Short «v43»))
                      [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v6»; Pvar «v5»],
                        Mat (Var (Short «v44»))
                          [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                           (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                            Log Andalso (App (Test Equal IntT) [Var (Short «v5»); Var (Short «v46»)])
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «clos_letop_var_list»);
                                        App (Arith Add IntT) [Var (Short «v46»); Lit (IntLit 1)]]; Var (Short «v42»)];
                                  Var (Short «v3»)]))]);
                       (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v15»; Pvar «v14»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v20»; Pvar «v19»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Call_4»)))
                          [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «App_1»)))
                          [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                          [Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                          [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»; Pvar «v34»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v41»; Pvar «v40»; Pvar «v39»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])])])))] «clos_letop_var_list» -/
def clos_letop_var_list_v : v :=
  Recclosure (merge_env from_closProg_env_58 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_letop_var_list"), implode (lit "v46"),
        Fun (implode (lit "v47"))
          (Fun (implode (lit "v48"))
            (Mat
              (Con none
                [Ident («namespace».Short (implode (lit "v47"))), Ident («namespace».Short (implode (lit "v48")))])
              [(Pcon none [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                  Mat (Ident («namespace».Short (implode (lit "v45"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat (Ident («namespace».Short (implode (lit "v44"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              ast.App (Test (Compare Leq) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              ast.App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                        Mat (Ident («namespace».Short (implode (lit "v43"))))
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                              Mat (Ident («namespace».Short (implode (lit "v44"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    ast.App (Test (Compare Lt) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                    Log Andalso
                                      (ast.App (Test ast.Equal IntT)
                                        [Ident («namespace».Short (implode (lit "v5"))),
                                          Ident («namespace».Short (implode (lit "v46")))])
                                      (ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_letop_var_list"))),
                                                  ast.App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v46"))),
                                                      Lit (IntLit (int_of_num 1))]],
                                              Ident («namespace».Short (implode (lit "v42")))],
                                          Ident («namespace».Short (implode (lit "v3")))]))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "If_4")))))
                                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                                  Pvar (implode (lit "v7"))],
                              ast.App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_3")))))
                                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                              ast.App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Raise_4")))))
                                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                              ast.App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Handle_2")))))
                                [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                              ast.App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tick_4")))))
                                [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                              ast.App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_4")))))
                                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                                  Pvar (implode (lit "v21"))],
                              ast.App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App_1")))))
                                [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
                                  Pvar (implode (lit "v25"))],
                              ast.App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fn")))))
                                [Pvar (implode (lit "v33")), Pvar (implode (lit "v32")), Pvar (implode (lit "v31")),
                                  Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                              ast.App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Letrec_1")))))
                                [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                                  Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                              ast.App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_2")))))
                                [Pvar (implode (lit "v41")), Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                              ast.App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])])])))]
    (implode (lit "clos_letop_var_list"))

/- HOL4: from_closProg_env_59 = write «clos_letop_var_list» clos_letop_var_list_v from_closProg_env_58 -/
def from_closProg_env_59 : sem_env v :=
  write (implode (lit "clos_letop_var_list")) clos_letop_var_list_v from_closProg_env_58

/- HOL4: clos_letop_dest_op_v =
  Closure (merge_env from_closProg_env_59 (merge_env from_bvlProg_env_167 init_env)) «v38»
    (Fun «v39»
       (Mat (Var (Short «v38»))
          [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
            Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
            Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v11»; Pvar «v10»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
            Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v16»; Pvar «v15»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
            Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
            Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Fn»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
            Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
              [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v37»; Pvar «v36»; Pvar «v35»],
            If
              (App Opapp
                 [App Opapp [App Opapp [Var (Short «clos_letop_var_list»); Lit (IntLit 0)]; Var (Short «v35»)];
                  Var (Short «v39»)]) (Con (SOME (Short «Some»)) [Var (Short «v36»)]) (Con (SOME (Short «None»)) []))])) -/
def clos_letop_dest_op_v : v :=
  Closure (merge_env from_closProg_env_59 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v38"))
    (Fun (implode (lit "v39"))
      (Mat (Ident («namespace».Short (implode (lit "v38"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
              [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                Pvar (implode (lit "v17"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                Pvar (implode (lit "v21"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
              [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
              [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
              [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
            ast.If
              (ast.App Opapp
                [ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_letop_var_list"))), Lit (IntLit (int_of_num 0))],
                      Ident («namespace».Short (implode (lit "v35")))],
                  Ident («namespace».Short (implode (lit "v39")))])
              (Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v36")))])
              (Con (some («namespace».Short (implode (lit "None")))) []))]))

/- HOL4: from_closProg_env_60 = write «clos_letop_dest_op» clos_letop_dest_op_v from_closProg_env_59 -/
def from_closProg_env_60 : sem_env v :=
  write (implode (lit "clos_letop_dest_op")) clos_letop_dest_op_v from_closProg_env_59

/- HOL4: clos_letop_let_op_v =
  Recclosure (merge_env from_closProg_env_60 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_letop_let_op»,«v49»,
      Mat (Var (Short «v49»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v48»; Pvar «v47»],
          Mat (Var (Short «v47»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v48»))
                [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «If_4»)))
                       [Var (Short «v6»);
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_letop_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_letop_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_letop_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v12»; Pvar «v11»; Pvar «v10»],
                  Let (SOME «v9») (App Opapp [Var (Short «clos_letop_let_op»); Var (Short «v11»)])
                    (Let (SOME «v8»)
                       (App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_letop_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]])
                       (Mat
                          (App Opapp [App Opapp [Var (Short «clos_letop_dest_op»); Var (Short «v8»)]; Var (Short «v9»)])
                          [(Pcon (SOME (Short «None»)) [],
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                                 [Var (Short «v12»); Var (Short «v9»); Var (Short «v8»)]; Con (SOME (Short «[]»)) []]);
                           (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                 [Var (Short «v12»); Var (Short «v7»); Var (Short «v9»)]; Con (SOME (Short «[]»)) []])])));
                 (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v14»; Pvar «v13»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                       [Var (Short «v14»);
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_letop_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                       [Var (Short «v17»);
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_letop_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]]];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_letop_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v15»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v19»; Pvar «v18»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Tick_4»)))
                       [Var (Short «v19»);
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_letop_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v18»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v23»; Pvar «v22»; Pvar «v21»; Pvar «v20»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Call_4»)))
                       [Var (Short «v23»); Var (Short «v22»); Var (Short «v21»);
                        App Opapp [Var (Short «clos_letop_let_op»); Var (Short «v20»)]]; Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v27»; Pvar «v26»; Pvar «v25»; Pvar «v24»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «App_1»)))
                       [Var (Short «v27»); Var (Short «v26»);
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_letop_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v25»); Con (SOME (Short «[]»)) []]]];
                        App Opapp [Var (Short «clos_letop_let_op»); Var (Short «v24»)]]; Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                    [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»; Pvar «v28»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Fn»)))
                       [Var (Short «v32»); Var (Short «v31»); Var (Short «v30»); Var (Short «v29»);
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «clos_letop_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v28»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                    [Pvar «v41»; Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»],
                  Let (SOME «v33»)
                    (App Opapp
                       [App Opapp
                          [Var (Long «List» (Short «map»));
                           Fun «v36»
                             (Mat (Var (Short «v36»))
                                [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                                  Con NONE
                                    [Var (Short «v35»);
                                     App Opapp
                                       [Var (Long «List» (Short «hd»));
                                        App Opapp
                                          [Var (Short «clos_letop_let_op»);
                                           Con (SOME (Short «::»)) [Var (Short «v34»); Con (SOME (Short «[]»)) []]]]])])];
                        Var (Short «v38»)])
                    (Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                          [Var (Short «v41»); Var (Short «v40»); Var (Short «v39»); Var (Short «v33»);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [Var (Short «clos_letop_let_op»);
                                 Con (SOME (Short «::»)) [Var (Short «v37»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]));
                 (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v44»; Pvar «v43»; Pvar «v42»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                       [Var (Short «v44»); Var (Short «v43»);
                        App Opapp [Var (Short «clos_letop_let_op»); Var (Short «v42»)]]; Con (SOME (Short «[]»)) []])]);
             (Pcon (SOME (Short «::»)) [Pvar «v46»; Pvar «v45»],
              Con (SOME (Short «::»))
                [App Opapp
                   [Var (Long «List» (Short «hd»));
                    App Opapp
                      [Var (Short «clos_letop_let_op»);
                       Con (SOME (Short «::»)) [Var (Short «v48»); Con (SOME (Short «[]»)) []]]];
                 App Opapp
                   [Var (Short «clos_letop_let_op»); Con (SOME (Short «::»)) [Var (Short «v46»); Var (Short «v45»)]]])])])]
    «clos_letop_let_op» -/
def clos_letop_let_op_v : v :=
  Recclosure (merge_env from_closProg_env_60 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_letop_let_op"), implode (lit "v49"),
        Mat (Ident («namespace».Short (implode (lit "v49"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
              Mat (Ident («namespace».Short (implode (lit "v47"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v48"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "If_4")))))
                            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                              Pvar (implode (lit "v3"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "If_4")))))
                                [Ident («namespace».Short (implode (lit "v6"))),
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v5"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_3")))))
                            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                          ast.Let (some (implode (lit "v9")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                Ident («namespace».Short (implode (lit "v11")))])
                            (ast.Let (some (implode (lit "v8")))
                              (ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                                  ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v10"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]])
                              (Mat
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_letop_dest_op"))),
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Ident («namespace».Short (implode (lit "v9")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Let_3")))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Ident («namespace».Short (implode (lit "v9"))),
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_2")))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Ident («namespace».Short (implode (lit "v7"))),
                                            Ident («namespace».Short (implode (lit "v9")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []])]))),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Raise_4")))))
                            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Raise_4")))))
                                [Ident («namespace».Short (implode (lit "v14"))),
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v13"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Handle_2")))))
                            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Handle_2")))))
                                [Ident («namespace».Short (implode (lit "v17"))),
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v16"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v15"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tick_4")))))
                            [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tick_4")))))
                                [Ident («namespace».Short (implode (lit "v19"))),
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v18"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_4")))))
                            [Pvar (implode (lit "v23")), Pvar (implode (lit "v22")), Pvar (implode (lit "v21")),
                              Pvar (implode (lit "v20"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_4")))))
                                [Ident («namespace».Short (implode (lit "v23"))),
                                  Ident («namespace».Short (implode (lit "v22"))),
                                  Ident («namespace».Short (implode (lit "v21"))),
                                  ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                      Ident («namespace».Short (implode (lit "v20")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "App_1")))))
                            [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25")),
                              Pvar (implode (lit "v24"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App_1")))))
                                [Ident («namespace».Short (implode (lit "v27"))),
                                  Ident («namespace».Short (implode (lit "v26"))),
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v25"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                      Ident («namespace».Short (implode (lit "v24")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Fn")))))
                            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
                              Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fn")))))
                                [Ident («namespace».Short (implode (lit "v32"))),
                                  Ident («namespace».Short (implode (lit "v31"))),
                                  Ident («namespace».Short (implode (lit "v30"))),
                                  Ident («namespace».Short (implode (lit "v29"))),
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v28"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Letrec_1")))))
                            [Pvar (implode (lit "v41")), Pvar (implode (lit "v40")), Pvar (implode (lit "v39")),
                              Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                          ast.Let (some (implode (lit "v33")))
                            (ast.App Opapp
                              [ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Fun (implode (lit "v36"))
                                      (Mat (Ident («namespace».Short (implode (lit "v36"))))
                                        [(Pcon none [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v35"))),
                                                ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v34"))),
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]])])],
                                Ident («namespace».Short (implode (lit "v38")))])
                            (Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Letrec_1")))))
                                  [Ident («namespace».Short (implode (lit "v41"))),
                                    Ident («namespace».Short (implode (lit "v40"))),
                                    Ident («namespace».Short (implode (lit "v39"))),
                                    Ident («namespace».Short (implode (lit "v33"))),
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v37"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_2")))))
                            [Pvar (implode (lit "v44")), Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_2")))))
                                [Ident («namespace».Short (implode (lit "v44"))),
                                  Ident («namespace».Short (implode (lit "v43"))),
                                  ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                      Ident («namespace».Short (implode (lit "v42")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []])]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [ast.App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v48"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v46"))),
                                Ident («namespace».Short (implode (lit "v45")))]]])])])]
    (implode (lit "clos_letop_let_op"))

/- HOL4: from_closProg_env_61 = write «clos_letop_let_op» clos_letop_let_op_v from_closProg_env_60 -/
def from_closProg_env_61 : sem_env v :=
  write (implode (lit "clos_letop_let_op")) clos_letop_let_op_v from_closProg_env_60

/- HOL4: clos_fvs_remove_fvs_v =
  Recclosure (merge_env from_closProg_env_61 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_fvs_remove_fvs»,«v54»,
      Fun «v55»
        (Mat (Var (Short «v55»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v53»; Pvar «v52»],
             Mat (Var (Short «v52»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v53»))
                   [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                     If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v54»)])
                       (Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)];
                           Con (SOME (Short «[]»)) []])
                       (Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                             [Var (Short «v2»);
                              Con (SOME (Long «explorerProg» (Short «Memop»)))
                                [Con (SOME (Long «explorerProg» (Short «El_1»))) []]; Con (SOME (Short «[]»)) []];
                           Con (SOME (Short «[]»)) []]));
                    (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «If_4»)))
                          [Var (Short «v6»);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_fvs_remove_fvs»); Var (Short «v54»)];
                                 Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_fvs_remove_fvs»); Var (Short «v54»)];
                                 Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_fvs_remove_fvs»); Var (Short «v54»)];
                                 Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v12»; Pvar «v11»; Pvar «v10»],
                     Let (SOME «v9»)
                       (App Opapp [App Opapp [Var (Short «clos_fvs_remove_fvs»); Var (Short «v54»)]; Var (Short «v11»)])
                       (Let (SOME «v8») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v9»)])
                          (Let (SOME «v7»)
                             (App Opapp
                                [Var (Long «List» (Short «hd»));
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «clos_fvs_remove_fvs»);
                                       App (Arith Add IntT) [Var (Short «v54»); Var (Short «v8»)]];
                                    Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]])
                             (Con (SOME (Short «::»))
                                [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                                   [Var (Short «v12»); Var (Short «v9»); Var (Short «v7»)]; Con (SOME (Short «[]»)) []]))));
                    (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v14»; Pvar «v13»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                          [Var (Short «v14»);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_fvs_remove_fvs»); Var (Short «v54»)];
                                 Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                          [Var (Short «v17»);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_fvs_remove_fvs»); Var (Short «v54»)];
                                 Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]]];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp
                                   [Var (Short «clos_fvs_remove_fvs»);
                                    App (Arith Add IntT) [Var (Short «v54»); Lit (IntLit 1)]];
                                 Con (SOME (Short «::»)) [Var (Short «v15»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v19»; Pvar «v18»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Tick_4»)))
                          [Var (Short «v19»);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_fvs_remove_fvs»); Var (Short «v54»)];
                                 Con (SOME (Short «::»)) [Var (Short «v18»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v23»; Pvar «v22»; Pvar «v21»; Pvar «v20»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Call_4»)))
                          [Var (Short «v23»); Var (Short «v22»); Var (Short «v21»);
                           App Opapp
                             [App Opapp [Var (Short «clos_fvs_remove_fvs»); Var (Short «v54»)]; Var (Short «v20»)]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v27»; Pvar «v26»; Pvar «v25»; Pvar «v24»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «App_1»)))
                          [Var (Short «v27»); Var (Short «v26»);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_fvs_remove_fvs»); Var (Short «v54»)];
                                 Con (SOME (Short «::»)) [Var (Short «v25»); Con (SOME (Short «[]»)) []]]];
                           App Opapp
                             [App Opapp [Var (Short «clos_fvs_remove_fvs»); Var (Short «v54»)]; Var (Short «v24»)]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                       [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»],
                     Let (SOME «v28»)
                       (Mat (Var (Short «v32»))
                          [(Pcon (SOME (Short «None»)) [],Var (Short «v54»));
                           (Pcon (SOME (Short «Some»)) [Pvar «v29»],
                            App Opapp [Var (Long «List» (Short «length»)); Var (Short «v29»)])])
                       (Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Fn»)))
                             [Var (Short «v34»); Var (Short «v33»); Var (Short «v32»); Var (Short «v31»);
                              App Opapp
                                [Var (Long «List» (Short «hd»));
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «clos_fvs_remove_fvs»);
                                       App (Arith Add IntT) [Var (Short «v31»); Var (Short «v28»)]];
                                    Con (SOME (Short «::»)) [Var (Short «v30»); Con (SOME (Short «[]»)) []]]]];
                           Con (SOME (Short «[]»)) []]));
                    (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                       [Pvar «v46»; Pvar «v45»; Pvar «v44»; Pvar «v43»; Pvar «v42»],
                     Let (SOME «v41») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v43»)])
                       (Let (SOME «v39»)
                          (Mat (Var (Short «v44»))
                             [(Pcon (SOME (Short «None»)) [],Var (Short «v54»));
                              (Pcon (SOME (Short «Some»)) [Pvar «v40»],
                               App Opapp [Var (Long «List» (Short «length»)); Var (Short «v40»)])])
                          (Let (SOME «v35»)
                             (App Opapp
                                [App Opapp
                                   [Var (Long «List» (Short «map»));
                                    Fun «v38»
                                      (Mat (Var (Short «v38»))
                                         [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                                           Con NONE
                                             [Var (Short «v37»);
                                              App Opapp
                                                [Var (Long «List» (Short «hd»));
                                                 App Opapp
                                                   [App Opapp
                                                      [Var (Short «clos_fvs_remove_fvs»);
                                                       App (Arith Add IntT)
                                                         [App (Arith Add IntT) [Var (Short «v37»); Var (Short «v41»)];
                                                          Var (Short «v39»)]];
                                                    Con (SOME (Short «::»))
                                                      [Var (Short «v36»); Con (SOME (Short «[]»)) []]]]])])];
                                 Var (Short «v43»)])
                             (Con (SOME (Short «::»))
                                [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                                   [Var (Short «v46»); Var (Short «v45»); Var (Short «v44»); Var (Short «v35»);
                                    App Opapp
                                      [Var (Long «List» (Short «hd»));
                                       App Opapp
                                         [App Opapp
                                            [Var (Short «clos_fvs_remove_fvs»);
                                             App (Arith Add IntT) [Var (Short «v41»); Var (Short «v54»)]];
                                          Con (SOME (Short «::»)) [Var (Short «v42»); Con (SOME (Short «[]»)) []]]]];
                                 Con (SOME (Short «[]»)) []]))));
                    (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v49»; Pvar «v48»; Pvar «v47»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                          [Var (Short «v49»); Var (Short «v48»);
                           App Opapp
                             [App Opapp [Var (Short «clos_fvs_remove_fvs»); Var (Short «v54»)]; Var (Short «v47»)]];
                        Con (SOME (Short «[]»)) []])]);
                (Pcon (SOME (Short «::»)) [Pvar «v51»; Pvar «v50»],
                 Con (SOME (Short «::»))
                   [App Opapp
                      [Var (Long «List» (Short «hd»));
                       App Opapp
                         [App Opapp [Var (Short «clos_fvs_remove_fvs»); Var (Short «v54»)];
                          Con (SOME (Short «::»)) [Var (Short «v53»); Con (SOME (Short «[]»)) []]]];
                    App Opapp
                      [App Opapp [Var (Short «clos_fvs_remove_fvs»); Var (Short «v54»)];
                       Con (SOME (Short «::»)) [Var (Short «v51»); Var (Short «v50»)]]])])]))] «clos_fvs_remove_fvs» -/
def clos_fvs_remove_fvs_v : v :=
  Recclosure (merge_env from_closProg_env_61 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_fvs_remove_fvs"), implode (lit "v54"),
        Fun (implode (lit "v55"))
          (Mat (Ident («namespace».Short (implode (lit "v55"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                Mat (Ident («namespace».Short (implode (lit "v52"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v53"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_3")))))
                              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            ast.If
                              (ast.App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "v1"))),
                                  Ident («namespace».Short (implode (lit "v54")))])
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_3")))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []])
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_2")))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Memop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "El_1")))))
                                            []],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "[]")))) []])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "If_4")))))
                              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                                Pvar (implode (lit "v3"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "If_4")))))
                                  [Ident («namespace».Short (implode (lit "v6"))),
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                                Ident («namespace».Short (implode (lit "v54")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v5"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                                Ident («namespace».Short (implode (lit "v54")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                                Ident («namespace».Short (implode (lit "v54")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v3"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_3")))))
                              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                            ast.Let (some (implode (lit "v9")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                      Ident («namespace».Short (implode (lit "v54")))],
                                  Ident («namespace».Short (implode (lit "v11")))])
                              (ast.Let (some (implode (lit "v8")))
                                (ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "length")))),
                                    Ident («namespace».Short (implode (lit "v9")))])
                                (ast.Let (some (implode (lit "v7")))
                                  (ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                              ast.App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v54"))),
                                                  Ident («namespace».Short (implode (lit "v8")))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v10"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                  (Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_3")))))
                                        [Ident («namespace».Short (implode (lit "v12"))),
                                          Ident («namespace».Short (implode (lit "v9"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []])))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Raise_4")))))
                                  [Ident («namespace».Short (implode (lit "v14"))),
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                                Ident («namespace».Short (implode (lit "v54")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v13"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Handle_2")))))
                              [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Handle_2")))))
                                  [Ident («namespace».Short (implode (lit "v17"))),
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                                Ident («namespace».Short (implode (lit "v54")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v16"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                                ast.App (Arith ast.Add IntT)
                                                  [Ident («namespace».Short (implode (lit "v54"))),
                                                    Lit (IntLit (int_of_num 1))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v15"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tick_4")))))
                              [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tick_4")))))
                                  [Ident («namespace».Short (implode (lit "v19"))),
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                                Ident («namespace».Short (implode (lit "v54")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v18"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Call_4")))))
                              [Pvar (implode (lit "v23")), Pvar (implode (lit "v22")), Pvar (implode (lit "v21")),
                                Pvar (implode (lit "v20"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Call_4")))))
                                  [Ident («namespace».Short (implode (lit "v23"))),
                                    Ident («namespace».Short (implode (lit "v22"))),
                                    Ident («namespace».Short (implode (lit "v21"))),
                                    ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                            Ident («namespace».Short (implode (lit "v54")))],
                                        Ident («namespace».Short (implode (lit "v20")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "App_1")))))
                              [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25")),
                                Pvar (implode (lit "v24"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "App_1")))))
                                  [Ident («namespace».Short (implode (lit "v27"))),
                                    Ident («namespace».Short (implode (lit "v26"))),
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                                Ident («namespace».Short (implode (lit "v54")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v25"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                            Ident («namespace».Short (implode (lit "v54")))],
                                        Ident («namespace».Short (implode (lit "v24")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Fn")))))
                              [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                                Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                            ast.Let (some (implode (lit "v28")))
                              (Mat (Ident («namespace».Short (implode (lit "v32"))))
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Ident («namespace».Short (implode (lit "v54")))),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v29"))],
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "length")))),
                                        Ident («namespace».Short (implode (lit "v29")))])])
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Fn")))))
                                    [Ident («namespace».Short (implode (lit "v34"))),
                                      Ident («namespace».Short (implode (lit "v33"))),
                                      Ident («namespace».Short (implode (lit "v32"))),
                                      Ident («namespace».Short (implode (lit "v31"))),
                                      ast.App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "hd")))),
                                          ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                                  ast.App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v31"))),
                                                      Ident («namespace».Short (implode (lit "v28")))]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v30"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Letrec_1")))))
                              [Pvar (implode (lit "v46")), Pvar (implode (lit "v45")), Pvar (implode (lit "v44")),
                                Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                            ast.Let (some (implode (lit "v41")))
                              (ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "length")))),
                                  Ident («namespace».Short (implode (lit "v43")))])
                              (ast.Let (some (implode (lit "v39")))
                                (Mat (Ident («namespace».Short (implode (lit "v44"))))
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Ident («namespace».Short (implode (lit "v54")))),
                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                        [Pvar (implode (lit "v40"))],
                                      ast.App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "length")))),
                                          Ident («namespace».Short (implode (lit "v40")))])])
                                (ast.Let (some (implode (lit "v35")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          Fun (implode (lit "v38"))
                                            (Mat (Ident («namespace».Short (implode (lit "v38"))))
                                              [(Pcon none [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v37"))),
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          ast.App Opapp
                                                            [ast.App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "clos_fvs_remove_fvs"))),
                                                                  ast.App (Arith ast.Add IntT)
                                                                    [ast.App (Arith ast.Add IntT)
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v37"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v41")))],
                                                                      Ident («namespace».Short (implode (lit "v39")))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v36"))),
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]])])],
                                      Ident («namespace».Short (implode (lit "v43")))])
                                  (Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Letrec_1")))))
                                        [Ident («namespace».Short (implode (lit "v46"))),
                                          Ident («namespace».Short (implode (lit "v45"))),
                                          Ident («namespace».Short (implode (lit "v44"))),
                                          Ident («namespace».Short (implode (lit "v35"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "hd")))),
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                                      ast.App (Arith ast.Add IntT)
                                                        [Ident («namespace».Short (implode (lit "v41"))),
                                                          Ident («namespace».Short (implode (lit "v54")))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v42"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []])))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Pvar (implode (lit "v49")), Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v49"))),
                                    Ident («namespace».Short (implode (lit "v48"))),
                                    ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                            Ident («namespace».Short (implode (lit "v54")))],
                                        Ident («namespace».Short (implode (lit "v47")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                              ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                      Ident («namespace».Short (implode (lit "v54")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v53"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))),
                                  Ident («namespace».Short (implode (lit "v54")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v51"))),
                                  Ident («namespace».Short (implode (lit "v50")))]]])])]))]
    (implode (lit "clos_fvs_remove_fvs"))

/- HOL4: from_closProg_env_62 = write «clos_fvs_remove_fvs» clos_fvs_remove_fvs_v from_closProg_env_61 -/
def from_closProg_env_62 : sem_env v :=
  write (implode (lit "clos_fvs_remove_fvs")) clos_fvs_remove_fvs_v from_closProg_env_61

/- HOL4: clos_fvs_compile_v =
  Closure (merge_env from_closProg_env_62 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (App Opapp [App Opapp [Var (Short «clos_fvs_remove_fvs»); Lit (IntLit 0)]; Var (Short «v1»)]) -/
def clos_fvs_compile_v : v :=
  Closure (merge_env from_closProg_env_62 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (ast.App Opapp
      [ast.App Opapp [Ident («namespace».Short (implode (lit "clos_fvs_remove_fvs"))), Lit (IntLit (int_of_num 0))],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_closProg_env_63 = write «clos_fvs_compile» clos_fvs_compile_v from_closProg_env_62 -/
def from_closProg_env_63 : sem_env v :=
  write (implode (lit "clos_fvs_compile")) clos_fvs_compile_v from_closProg_env_62

/- HOL4: clos_known_compile_v =
  Closure (merge_env from_closProg_env_63 (merge_env from_bvlProg_env_167 init_env)) «v9»
    (Fun «v8»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «None»)) [],Con NONE [Con (SOME (Short «None»)) []; Var (Short «v8»)]);
           (Pcon (SOME (Short «Some»)) [Pvar «v7»],
            Let (SOME «v6») (App Opapp [Var (Short «clos_fvs_compile»); Var (Short «v8»)])
              (Let (SOME «v5»)
                 (App Opapp
                    [App Opapp
                       [App Opapp [App Opapp [Var (Short «clos_known_known»); Var (Short «v7»)]; Var (Short «v6»)];
                        Con (SOME (Short «[]»)) []]; Con (SOME (Short «Ln»)) []])
                 (Mat (Var (Short «v5»))
                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                      Let (SOME «v2»)
                        (App Opapp
                           [Var (Short «clos_ticks_remove_ticks»);
                            App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v4»)]])
                        (Let (SOME «v1») (App Opapp [Var (Short «clos_letop_let_op»); Var (Short «v2»)])
                           (Con NONE
                              [Con (SOME (Short «Some»))
                                 [App Opapp
                                    [App Opapp
                                       [Var
                                          (Long «from_labProg»
                                             (Short «clos_known_recordtypeconfigseldefval_approx_spt_fupd»));
                                        App Opapp [Var (Short «const»); Var (Short «v3»)]]; Var (Short «v7»)]];
                               Var (Short «v1»)])))])))])) -/
def clos_known_compile_v : v :=
  Closure (merge_env from_closProg_env_63 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con none
              [Con (some («namespace».Short (implode (lit "None")))) [],
                Ident («namespace».Short (implode (lit "v8")))]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
            ast.Let (some (implode (lit "v6")))
              (ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_fvs_compile"))),
                  Ident («namespace».Short (implode (lit "v8")))])
              (ast.Let (some (implode (lit "v5")))
                (ast.App Opapp
                  [ast.App Opapp
                      [ast.App Opapp
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v6")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con (some («namespace».Short (implode (lit "Ln")))) []])
                (Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      ast.Let (some (implode (lit "v2")))
                        (ast.App Opapp
                          [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Ident («namespace».Short (implode (lit "fst")))],
                                Ident («namespace».Short (implode (lit "v4")))]])
                        (ast.Let (some (implode (lit "v1")))
                          (ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                              Ident («namespace».Short (implode (lit "v2")))])
                          (Con none
                            [Con (some («namespace».Short (implode (lit "Some"))))
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode
                                                  (lit "clos_known_recordtypeconfigseldefval_approx_spt_fupd")))),
                                          ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "const"))),
                                              Ident («namespace».Short (implode (lit "v3")))]],
                                      Ident («namespace».Short (implode (lit "v7")))]],
                              Ident («namespace».Short (implode (lit "v1")))])))])))]))

/- HOL4: from_closProg_env_64 = write «clos_known_compile» clos_known_compile_v from_closProg_env_63 -/
def from_closProg_env_64 : sem_env v :=
  write (implode (lit "clos_known_compile")) clos_known_compile_v from_closProg_env_63

/- HOL4: clos_known_reset_inline_factor_v =
  Closure (merge_env from_closProg_env_64 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (App Opapp
       [App Opapp
          [Var (Long «from_labProg» (Short «clos_known_recordtypeconfigseldefinline_factor_fupd»));
           App Opapp
             [Var (Short «const»);
              App Opapp
                [Var (Long «from_labProg» (Short «clos_known_recordtypeconfigseldefinitial_inline_factor»));
                 Var (Short «v1»)]]]; Var (Short «v1»)]) -/
def clos_known_reset_inline_factor_v : v :=
  Closure (merge_env from_closProg_env_64 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (ast.App Opapp
      [ast.App Opapp
          [Ident
              («namespace».Long (implode (lit "from_labProg"))
                («namespace».Short (implode (lit "clos_known_recordtypeconfigseldefinline_factor_fupd")))),
            ast.App Opapp
              [Ident («namespace».Short (implode (lit "const"))),
                ast.App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "clos_known_recordtypeconfigseldefinitial_inline_factor")))),
                    Ident («namespace».Short (implode (lit "v1")))]]],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_closProg_env_65 =
  write «clos_known_reset_inline_factor» clos_known_reset_inline_factor_v from_closProg_env_64 -/
def from_closProg_env_65 : sem_env v :=
  write (implode (lit "clos_known_reset_inline_factor")) clos_known_reset_inline_factor_v from_closProg_env_64

/- HOL4: clos_known_compile_inc_v =
  Closure (merge_env from_closProg_env_65 (merge_env from_bvlProg_env_167 init_env)) «v6»
    (Fun «v7»
       (Fun «v8»
          (Mat (Var (Short «v8»))
             [(Pcon NONE [Pvar «v5»; Pvar «v4»],
               Let (SOME «v3»)
                 (App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp
                             [Var (Short «clos_known_known»);
                              App Opapp [Var (Short «clos_known_reset_inline_factor»); Var (Short «v6»)]];
                           Var (Short «v5»)]; Con (SOME (Short «[]»)) []]; Var (Short «v7»)])
                 (Mat (Var (Short «v3»))
                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                      Con NONE
                        [Var (Short «v1»);
                         Con NONE
                           [App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v2»)];
                            Var (Short «v4»)]])]))]))) -/
def clos_known_compile_inc_v : v :=
  Closure (merge_env from_closProg_env_65 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              ast.Let (some (implode (lit "v3")))
                (ast.App Opapp
                  [ast.App Opapp
                      [ast.App Opapp
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_known"))),
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_known_reset_inline_factor"))),
                                    Ident («namespace».Short (implode (lit "v6")))]],
                            Ident («namespace».Short (implode (lit "v5")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Ident («namespace».Short (implode (lit "v7")))])
                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con none
                        [Ident («namespace».Short (implode (lit "v1"))),
                          Con none
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Ident («namespace».Short (implode (lit "fst")))],
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Ident («namespace».Short (implode (lit "v4")))]])]))])))

/- HOL4: from_closProg_env_66 = write «clos_known_compile_inc» clos_known_compile_inc_v from_closProg_env_65 -/
def from_closProg_env_66 : sem_env v :=
  write (implode (lit "clos_known_compile_inc")) clos_known_compile_inc_v from_closProg_env_65

/- HOL4: clos_fvs_compile_inc_v =
  Closure (merge_env from_closProg_env_66 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
         Con NONE [App Opapp [Var (Short «clos_fvs_compile»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []])]) -/
def clos_fvs_compile_inc_v : v :=
  Closure (merge_env from_closProg_env_66 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con none
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_fvs_compile"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Con (some («namespace».Short (implode (lit "[]")))) []])])

/- HOL4: from_closProg_env_67 = write «clos_fvs_compile_inc» clos_fvs_compile_inc_v from_closProg_env_66 -/
def from_closProg_env_67 : sem_env v :=
  write (implode (lit "clos_fvs_compile_inc")) clos_fvs_compile_inc_v from_closProg_env_66

/- HOL4: clos_ticks_compile_inc_v =
  Closure (merge_env from_closProg_env_67 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
         Con NONE [App Opapp [Var (Short «clos_ticks_remove_ticks»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []])]) -/
def clos_ticks_compile_inc_v : v :=
  Closure (merge_env from_closProg_env_67 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con none
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Con (some («namespace».Short (implode (lit "[]")))) []])])

/- HOL4: from_closProg_env_68 = write «clos_ticks_compile_inc» clos_ticks_compile_inc_v from_closProg_env_67 -/
def from_closProg_env_68 : sem_env v :=
  write (implode (lit "clos_ticks_compile_inc")) clos_ticks_compile_inc_v from_closProg_env_67

/- HOL4: clos_letop_compile_inc_v =
  Closure (merge_env from_closProg_env_68 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
         Con NONE [App Opapp [Var (Short «clos_letop_let_op»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []])]) -/
def clos_letop_compile_inc_v : v :=
  Closure (merge_env from_closProg_env_68 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con none
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Con (some («namespace».Short (implode (lit "[]")))) []])])

/- HOL4: from_closProg_env_69 = write «clos_letop_compile_inc» clos_letop_compile_inc_v from_closProg_env_68 -/
def from_closProg_env_69 : sem_env v :=
  write (implode (lit "clos_letop_compile_inc")) clos_letop_compile_inc_v from_closProg_env_68

/- HOL4: clos_known_known_compile_inc_v =
  Closure (merge_env from_closProg_env_69 (merge_env from_bvlProg_env_167 init_env)) «v8»
    (Fun «v10»
       (Fun «v9»
          (Mat (Var (Short «v8»))
             [(Pcon (SOME (Short «None»)) [],Con NONE [Var (Short «v10»); Var (Short «v9»)]);
              (Pcon (SOME (Short «Some»)) [Pvar «v7»],
               Let (SOME «v6») (App Opapp [Var (Short «clos_fvs_compile_inc»); Var (Short «v9»)])
                 (Let (SOME «v5»)
                    (App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «clos_known_compile_inc»); Var (Short «v7»)]; Var (Short «v10»)];
                        Var (Short «v6»)])
                    (Mat (Var (Short «v5»))
                       [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                         Let (SOME «v2») (App Opapp [Var (Short «clos_ticks_compile_inc»); Var (Short «v3»)])
                           (Let (SOME «v1») (App Opapp [Var (Short «clos_letop_compile_inc»); Var (Short «v2»)])
                              (Con NONE [Var (Short «v4»); Var (Short «v1»)])))])))]))) -/
def clos_known_known_compile_inc_v : v :=
  Closure (merge_env from_closProg_env_69 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v10"))
      (Fun (implode (lit "v9"))
        (Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con none
                [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9")))]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
              ast.Let (some (implode (lit "v6")))
                (ast.App Opapp
                  [Ident («namespace».Short (implode (lit "clos_fvs_compile_inc"))),
                    Ident («namespace».Short (implode (lit "v9")))])
                (ast.Let (some (implode (lit "v5")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_known_compile_inc"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        ast.Let (some (implode (lit "v2")))
                          (ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_ticks_compile_inc"))),
                              Ident («namespace».Short (implode (lit "v3")))])
                          (ast.Let (some (implode (lit "v1")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_letop_compile_inc"))),
                                Ident («namespace».Short (implode (lit "v2")))])
                            (Con none
                              [Ident («namespace».Short (implode (lit "v4"))),
                                Ident («namespace».Short (implode (lit "v1")))])))])))])))

/- HOL4: from_closProg_env_70 = write «clos_known_known_compile_inc» clos_known_known_compile_inc_v from_closProg_env_69 -/
def from_closProg_env_70 : sem_env v :=
  write (implode (lit "clos_known_known_compile_inc")) clos_known_known_compile_inc_v from_closProg_env_69

/- HOL4: clos_known_option_val_approx_spt_v =
  Closure (merge_env from_closProg_env_70 (merge_env from_bvlProg_env_167 init_env)) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Ln»)) []);
        (Pcon (SOME (Short «Some»)) [Pvar «v1»],
         App Opapp
           [Var (Long «from_labProg» (Short «clos_known_recordtypeconfigseldefval_approx_spt»)); Var (Short «v1»)])]) -/
def clos_known_option_val_approx_spt_v : v :=
  Closure (merge_env from_closProg_env_70 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
          Con (some («namespace».Short (implode (lit "Ln")))) []),
        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
          ast.App Opapp
            [Ident
                («namespace».Long (implode (lit "from_labProg"))
                  («namespace».Short (implode (lit "clos_known_recordtypeconfigseldefval_approx_spt")))),
              Ident («namespace».Short (implode (lit "v1")))])])

/- HOL4: from_closProg_env_71 =
  write «clos_known_option_val_approx_spt» clos_known_option_val_approx_spt_v from_closProg_env_70 -/
def from_closProg_env_71 : sem_env v :=
  write (implode (lit "clos_known_option_val_approx_spt")) clos_known_option_val_approx_spt_v from_closProg_env_70

/- HOL4: clos_known_option_upd_val_spt_v =
  Closure (merge_env from_closProg_env_71 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Fun «v2»
       (Mat (Var (Short «v2»))
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],
            Con (SOME (Short «Some»))
              [App Opapp
                 [App Opapp
                    [Var (Long «from_labProg» (Short «clos_known_recordtypeconfigseldefval_approx_spt_fupd»));
                     App Opapp [Var (Short «const»); Var (Short «v3»)]]; Var (Short «v1»)]])])) -/
def clos_known_option_upd_val_spt_v : v :=
  Closure (merge_env from_closProg_env_71 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Mat (Ident («namespace».Short (implode (lit "v2"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Some"))))
              [ast.App Opapp
                  [ast.App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "clos_known_recordtypeconfigseldefval_approx_spt_fupd")))),
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "const"))),
                            Ident («namespace».Short (implode (lit "v3")))]],
                    Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_closProg_env_72 =
  write «clos_known_option_upd_val_spt» clos_known_option_upd_val_spt_v from_closProg_env_71 -/
def from_closProg_env_72 : sem_env v :=
  write (implode (lit "clos_known_option_upd_val_spt")) clos_known_option_upd_val_spt_v from_closProg_env_71

/- HOL4: clos_known_known_static_conf_v =
  Closure (merge_env from_closProg_env_72 (merge_env from_bvlProg_env_167 init_env)) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Some»)) [Pvar «v1»],
         Con (SOME (Short «Some»))
           [App Opapp
              [App Opapp
                 [Var (Long «from_labProg» (Short «clos_known_recordtypeconfigseldefval_approx_spt_fupd»));
                  App Opapp [Var (Short «const»); Con (SOME (Short «Ln»)) []]];
               App Opapp [Var (Short «clos_known_reset_inline_factor»); Var (Short «v1»)]]])]) -/
def clos_known_known_static_conf_v : v :=
  Closure (merge_env from_closProg_env_72 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Some"))))
            [ast.App Opapp
                [ast.App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "clos_known_recordtypeconfigseldefval_approx_spt_fupd")))),
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "const"))),
                          Con (some («namespace».Short (implode (lit "Ln")))) []]],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_known_reset_inline_factor"))),
                      Ident («namespace».Short (implode (lit "v1")))]]])])

/- HOL4: from_closProg_env_73 = write «clos_known_known_static_conf» clos_known_known_static_conf_v from_closProg_env_72 -/
def from_closProg_env_73 : sem_env v :=
  write (implode (lit "clos_known_known_static_conf")) clos_known_known_static_conf_v from_closProg_env_72

/- HOL4: clos_call_genlist_var_v =
  Recclosure (merge_env from_closProg_env_73 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_call_genlist_var»,«v3»,
      Fun «v1»
        (Fun «v2»
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
              (App ListAppend
                 [App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «clos_call_genlist_var»); Var (Short «v3»)];
                        App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]];
                     App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                       [Var (Short «v3»); App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                     Con (SOME (Short «[]»)) []]]))))] «clos_call_genlist_var» -/
def clos_call_genlist_var_v : v :=
  Recclosure (merge_env from_closProg_env_73 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_call_genlist_var"), implode (lit "v3"),
        Fun (implode (lit "v1"))
          (Fun (implode (lit "v2"))
            (ast.If
              (ast.App (Test ast.Equal IntT)
                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
              (Con (some («namespace».Short (implode (lit "[]")))) [])
              (ast.App ListAppend
                [ast.App Opapp
                    [ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_call_genlist_var"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          ast.App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))]],
                      ast.App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                        [Ident («namespace».Short (implode (lit "v3"))),
                          ast.App (Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]))))]
    (implode (lit "clos_call_genlist_var"))

/- HOL4: from_closProg_env_74 = write «clos_call_genlist_var» clos_call_genlist_var_v from_closProg_env_73 -/
def from_closProg_env_74 : sem_env v :=
  write (implode (lit "clos_call_genlist_var")) clos_call_genlist_var_v from_closProg_env_73

/- HOL4: clos_call_insert_each_v =
  Recclosure (merge_env from_closProg_env_74 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_call_insert_each»,«v3»,
      Fun «v4»
        (Fun «v5»
           (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Var (Short «v5»))
              (Mat (Var (Short «v5»))
                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «clos_call_insert_each»);
                            App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 2)]];
                         App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]];
                      Con NONE
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v3»)]; Con NONE []];
                            Var (Short «v2»)]; Var (Short «v1»)]])]))))] «clos_call_insert_each» -/
def clos_call_insert_each_v : v :=
  Recclosure (merge_env from_closProg_env_74 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_call_insert_each"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (ast.If
              (ast.App (Test ast.Equal IntT)
                [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 0))])
              (Ident («namespace».Short (implode (lit "v5"))))
              (Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    ast.App Opapp
                      [ast.App Opapp
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_call_insert_each"))),
                                ast.App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 2))]],
                            ast.App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 1))]],
                        Con none
                          [ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Con none []],
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v1")))]])]))))]
    (implode (lit "clos_call_insert_each"))

/- HOL4: from_closProg_env_75 = write «clos_call_insert_each» clos_call_insert_each_v from_closProg_env_74 -/
def from_closProg_env_75 : sem_env v :=
  write (implode (lit "clos_call_insert_each")) clos_call_insert_each_v from_closProg_env_74

/- HOL4: clos_call_free_v =
  Recclosure (merge_env from_closProg_env_75 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_call_free»,«v104»,
      Mat (Var (Short «v104»))
        [(Pcon (SOME (Short «[]»)) [],
          Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Long «from_bvlProg» (Short «Empty»))) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v103»; Pvar «v102»],
          Mat (Var (Short «v102»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v103»))
                [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                  Con NONE
                    [Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)];
                        Con (SOME (Short «[]»)) []];
                     Con (SOME (Long «from_bvlProg» (Short «Var_1»))) [Var (Short «v1»)]]);
                 (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],
                  Let (SOME «v11»)
                    (App Opapp
                       [Var (Short «clos_call_free»);
                        Con (SOME (Short «::»)) [Var (Short «v14»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v11»))
                       [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                         Let (SOME «v8»)
                           (App Opapp
                              [Var (Short «clos_call_free»);
                               Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]])
                           (Mat (Var (Short «v8»))
                              [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                Let (SOME «v5»)
                                  (App Opapp
                                     [Var (Short «clos_call_free»);
                                      Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]])
                                  (Mat (Var (Short «v5»))
                                     [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                       Con NONE
                                         [Con (SOME (Short «::»))
                                            [Con (SOME (Long «explorerProg» (Short «If_4»)))
                                               [Var (Short «v15»);
                                                App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v10»)];
                                                App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v7»)];
                                                App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v4»)]];
                                             Con (SOME (Short «[]»)) []];
                                          App Opapp
                                            [App Opapp
                                               [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v9»)];
                                             App Opapp
                                               [App Opapp
                                                  [Var (Long «from_bvlProg» (Short «db_vars_mk_union»));
                                                   Var (Short «v6»)]; Var (Short «v3»)]]])]))]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
                  Let (SOME «v21») (App Opapp [Var (Short «clos_call_free»); Var (Short «v23»)])
                    (Mat (Var (Short «v21»))
                       [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                         Let (SOME «v18»)
                           (App Opapp
                              [Var (Short «clos_call_free»);
                               Con (SOME (Short «::»)) [Var (Short «v22»); Con (SOME (Short «[]»)) []]])
                           (Mat (Var (Short «v18»))
                              [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                Con NONE
                                  [Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                                        [Var (Short «v24»); Var (Short «v20»);
                                         App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v17»)]];
                                      Con (SOME (Short «[]»)) []];
                                   App Opapp
                                     [App Opapp
                                        [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v19»)];
                                      Con (SOME (Long «from_bvlProg» (Short «Shift_2»)))
                                        [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v23»)];
                                         Var (Short «v16»)]]])]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v29»; Pvar «v28»],
                  Let (SOME «v27»)
                    (App Opapp
                       [Var (Short «clos_call_free»);
                        Con (SOME (Short «::»)) [Var (Short «v28»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v27»))
                       [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                         Con NONE
                           [Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                                 [Var (Short «v29»); App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v26»)]];
                               Con (SOME (Short «[]»)) []]; Var (Short «v25»)])]));
                 (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
                  Let (SOME «v35»)
                    (App Opapp
                       [Var (Short «clos_call_free»);
                        Con (SOME (Short «::»)) [Var (Short «v37»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v35»))
                       [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                         Let (SOME «v32»)
                           (App Opapp
                              [Var (Short «clos_call_free»);
                               Con (SOME (Short «::»)) [Var (Short «v36»); Con (SOME (Short «[]»)) []]])
                           (Mat (Var (Short «v32»))
                              [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                                Con NONE
                                  [Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                                        [Var (Short «v38»);
                                         App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v34»)];
                                         App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v31»)]];
                                      Con (SOME (Short «[]»)) []];
                                   App Opapp
                                     [App Opapp
                                        [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v33»)];
                                      Con (SOME (Long «from_bvlProg» (Short «Shift_2»)))
                                        [Lit (IntLit 1); Var (Short «v30»)]]])]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v43»; Pvar «v42»],
                  Let (SOME «v41»)
                    (App Opapp
                       [Var (Short «clos_call_free»);
                        Con (SOME (Short «::»)) [Var (Short «v42»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v41»))
                       [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                         Con NONE
                           [Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Tick_4»)))
                                 [Var (Short «v43»); App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v40»)]];
                               Con (SOME (Short «[]»)) []]; Var (Short «v39»)])]));
                 (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v50»; Pvar «v49»; Pvar «v48»; Pvar «v47»],
                  Let (SOME «v46») (App Opapp [Var (Short «clos_call_free»); Var (Short «v47»)])
                    (Mat (Var (Short «v46»))
                       [(Pcon NONE [Pvar «v45»; Pvar «v44»],
                         Con NONE
                           [Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Call_4»)))
                                 [Var (Short «v50»); Var (Short «v49»); Var (Short «v48»); Var (Short «v45»)];
                               Con (SOME (Short «[]»)) []]; Var (Short «v44»)])]));
                 (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»],
                  Let (SOME «v56»)
                    (App Opapp
                       [Var (Short «clos_call_free»);
                        Con (SOME (Short «::»)) [Var (Short «v58»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v56»))
                       [(Pcon NONE [Pvar «v55»; Pvar «v54»],
                         Let (SOME «v53») (App Opapp [Var (Short «clos_call_free»); Var (Short «v57»)])
                           (Mat (Var (Short «v53»))
                              [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                                Con NONE
                                  [Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «App_1»)))
                                        [Var (Short «v60»); Var (Short «v59»);
                                         App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v55»)];
                                         Var (Short «v52»)]; Con (SOME (Short «[]»)) []];
                                   App Opapp
                                     [App Opapp
                                        [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v54»)];
                                      Var (Short «v51»)]])]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                    [Pvar «v69»; Pvar «v68»; Pvar «v67»; Pvar «v66»; Pvar «v65»],
                  Let (SOME «v64»)
                    (App Opapp
                       [Var (Short «clos_call_free»);
                        Con (SOME (Short «::»)) [Var (Short «v65»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v64»))
                       [(Pcon NONE [Pvar «v63»; Pvar «v62»],
                         Let (SOME «v61»)
                           (Con (SOME (Long «from_bvlProg» (Short «Shift_2»))) [Var (Short «v66»); Var (Short «v62»)])
                           (Con NONE
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Fn»)))
                                    [Var (Short «v69»); Var (Short «v68»);
                                     Con (SOME (Short «Some»))
                                       [App Opapp [Var (Short «db_vars_vars_to_list»); Var (Short «v61»)]];
                                     Var (Short «v66»); App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v63»)]];
                                  Con (SOME (Short «[]»)) []]; Var (Short «v61»)]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                    [Pvar «v87»; Pvar «v86»; Pvar «v85»; Pvar «v84»; Pvar «v83»],
                  Let (SOME «v82») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v84»)])
                    (Let (SOME «v75»)
                       (App Opapp
                          [App Opapp
                             [Var (Long «List» (Short «map»));
                              Fun «v81»
                                (Mat (Var (Short «v81»))
                                   [(Pcon NONE [Pvar «v80»; Pvar «v79»],
                                     Let (SOME «v78»)
                                       (App Opapp
                                          [Var (Short «clos_call_free»);
                                           Con (SOME (Short «::»)) [Var (Short «v79»); Con (SOME (Short «[]»)) []]])
                                       (Mat (Var (Short «v78»))
                                          [(Pcon NONE [Pvar «v77»; Pvar «v76»],
                                            Con NONE
                                              [Con NONE
                                                 [Var (Short «v80»);
                                                  App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v77»)]];
                                               Con (SOME (Long «from_bvlProg» (Short «Shift_2»)))
                                                 [App (Arith Add IntT) [Var (Short «v80»); Var (Short «v82»)];
                                                  Var (Short «v76»)]])]))])]; Var (Short «v84»)])
                       (Let (SOME «v74»)
                          (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v75»)])
                          (Let (SOME «v73»)
                             (App Opapp
                                [Var (Short «db_vars_list_mk_union»);
                                 App Opapp
                                   [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v75»)]])
                             (Let (SOME «v72»)
                                (App Opapp
                                   [Var (Short «clos_call_free»);
                                    Con (SOME (Short «::»)) [Var (Short «v83»); Con (SOME (Short «[]»)) []]])
                                (Mat (Var (Short «v72»))
                                   [(Pcon NONE [Pvar «v71»; Pvar «v70»],
                                     Con NONE
                                       [Con (SOME (Short «::»))
                                          [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                                             [Var (Short «v87»); Var (Short «v86»);
                                              Con (SOME (Short «Some»))
                                                [App Opapp [Var (Short «db_vars_vars_to_list»); Var (Short «v73»)]];
                                              Var (Short «v74»);
                                              App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v71»)]];
                                           Con (SOME (Short «[]»)) []];
                                        App Opapp
                                          [App Opapp
                                             [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v73»)];
                                           Con (SOME (Long «from_bvlProg» (Short «Shift_2»)))
                                             [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v84»)];
                                              Var (Short «v70»)]]])]))))));
                 (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v93»; Pvar «v92»; Pvar «v91»],
                  Let (SOME «v90») (App Opapp [Var (Short «clos_call_free»); Var (Short «v91»)])
                    (Mat (Var (Short «v90»))
                       [(Pcon NONE [Pvar «v89»; Pvar «v88»],
                         Con NONE
                           [Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                 [Var (Short «v93»); Var (Short «v92»); Var (Short «v89»)]; Con (SOME (Short «[]»)) []];
                            Var (Short «v88»)])]))]);
             (Pcon (SOME (Short «::»)) [Pvar «v101»; Pvar «v100»],
              Let (SOME «v99»)
                (App Opapp
                   [Var (Short «clos_call_free»);
                    Con (SOME (Short «::»)) [Var (Short «v103»); Con (SOME (Short «[]»)) []]])
                (Mat (Var (Short «v99»))
                   [(Pcon NONE [Pvar «v98»; Pvar «v97»],
                     Let (SOME «v96»)
                       (App Opapp
                          [Var (Short «clos_call_free»);
                           Con (SOME (Short «::»)) [Var (Short «v101»); Var (Short «v100»)]])
                       (Mat (Var (Short «v96»))
                          [(Pcon NONE [Pvar «v95»; Pvar «v94»],
                            Con NONE
                              [App ListAppend [Var (Short «v98»); Var (Short «v95»)];
                               App Opapp
                                 [App Opapp [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v97»)];
                                  Var (Short «v94»)]])]))]))])])] «clos_call_free» -/
def clos_call_free_v : v :=
  Recclosure (merge_env from_closProg_env_75 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_call_free"), implode (lit "v104"),
        Mat (Ident («namespace».Short (implode (lit "v104"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con none
                [Con (some («namespace».Short (implode (lit "[]")))) [],
                  Con
                    (some («namespace».Long (implode (lit "from_bvlProg")) («namespace».Short (implode (lit "Empty")))))
                    []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v103")), Pvar (implode (lit "v102"))],
              Mat (Ident («namespace».Short (implode (lit "v102"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v103"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_3")))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_bvlProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Ident («namespace».Short (implode (lit "v1")))]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "If_4")))))
                            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                              Pvar (implode (lit "v12"))],
                          ast.Let (some (implode (lit "v11")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v14"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v11"))))
                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                  ast.Let (some (implode (lit "v8")))
                                    (ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v13"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Mat (Ident («namespace».Short (implode (lit "v8"))))
                                      [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                          ast.Let (some (implode (lit "v5")))
                                            (ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v12"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                                            (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "If_4")))))
                                                            [Ident («namespace».Short (implode (lit "v15"))),
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "hd")))),
                                                                  Ident («namespace».Short (implode (lit "v10")))],
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "hd")))),
                                                                  Ident («namespace».Short (implode (lit "v7")))],
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "hd")))),
                                                                  Ident («namespace».Short (implode (lit "v4")))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      ast.App Opapp
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_bvlProg"))
                                                                  («namespace».Short
                                                                    (implode (lit "db_vars_mk_union")))),
                                                              Ident («namespace».Short (implode (lit "v9")))],
                                                          ast.App Opapp
                                                            [ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_bvlProg"))
                                                                      («namespace».Short
                                                                        (implode (lit "db_vars_mk_union")))),
                                                                  Ident («namespace».Short (implode (lit "v6")))],
                                                              Ident
                                                                («namespace».Short (implode (lit "v3")))]]])]))]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_3")))))
                            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                          ast.Let (some (implode (lit "v21")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                Ident («namespace».Short (implode (lit "v23")))])
                            (Mat (Ident («namespace».Short (implode (lit "v21"))))
                              [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                  ast.Let (some (implode (lit "v18")))
                                    (ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v22"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Mat (Ident («namespace».Short (implode (lit "v18"))))
                                      [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Let_3")))))
                                                    [Ident («namespace».Short (implode (lit "v24"))),
                                                      Ident («namespace».Short (implode (lit "v20"))),
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v17")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_bvlProg"))
                                                          («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                      Ident («namespace».Short (implode (lit "v19")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_bvlProg"))
                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "length")))),
                                                          Ident («namespace».Short (implode (lit "v23")))],
                                                      Ident («namespace».Short (implode (lit "v16")))]]])]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Raise_4")))))
                            [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                          ast.Let (some (implode (lit "v27")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v28"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v27"))))
                              [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Raise_4")))))
                                            [Ident («namespace».Short (implode (lit "v29"))),
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  Ident («namespace».Short (implode (lit "v26")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Ident («namespace».Short (implode (lit "v25")))])])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Handle_2")))))
                            [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                          ast.Let (some (implode (lit "v35")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v37"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v35"))))
                              [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                  ast.Let (some (implode (lit "v32")))
                                    (ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v36"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Mat (Ident («namespace».Short (implode (lit "v32"))))
                                      [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Handle_2")))))
                                                    [Ident («namespace».Short (implode (lit "v38"))),
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v34")))],
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v31")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_bvlProg"))
                                                          («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                      Ident («namespace».Short (implode (lit "v33")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_bvlProg"))
                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                    [Lit (IntLit (int_of_num 1)),
                                                      Ident («namespace».Short (implode (lit "v30")))]]])]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tick_4")))))
                            [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                          ast.Let (some (implode (lit "v41")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v42"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v41"))))
                              [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Tick_4")))))
                                            [Ident («namespace».Short (implode (lit "v43"))),
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  Ident («namespace».Short (implode (lit "v40")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Ident («namespace».Short (implode (lit "v39")))])])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_4")))))
                            [Pvar (implode (lit "v50")), Pvar (implode (lit "v49")), Pvar (implode (lit "v48")),
                              Pvar (implode (lit "v47"))],
                          ast.Let (some (implode (lit "v46")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                Ident («namespace».Short (implode (lit "v47")))])
                            (Mat (Ident («namespace».Short (implode (lit "v46"))))
                              [(Pcon none [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Call_4")))))
                                            [Ident («namespace».Short (implode (lit "v50"))),
                                              Ident («namespace».Short (implode (lit "v49"))),
                                              Ident («namespace».Short (implode (lit "v48"))),
                                              Ident («namespace».Short (implode (lit "v45")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Ident («namespace».Short (implode (lit "v44")))])])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "App_1")))))
                            [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58")),
                              Pvar (implode (lit "v57"))],
                          ast.Let (some (implode (lit "v56")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v58"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v56"))))
                              [(Pcon none [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                                  ast.Let (some (implode (lit "v53")))
                                    (ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                        Ident («namespace».Short (implode (lit "v57")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v53"))))
                                      [(Pcon none [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "App_1")))))
                                                    [Ident («namespace».Short (implode (lit "v60"))),
                                                      Ident («namespace».Short (implode (lit "v59"))),
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v55")))],
                                                      Ident («namespace».Short (implode (lit "v52")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_bvlProg"))
                                                          («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                      Ident («namespace».Short (implode (lit "v54")))],
                                                  Ident («namespace».Short (implode (lit "v51")))]])]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Fn")))))
                            [Pvar (implode (lit "v69")), Pvar (implode (lit "v68")), Pvar (implode (lit "v67")),
                              Pvar (implode (lit "v66")), Pvar (implode (lit "v65"))],
                          ast.Let (some (implode (lit "v64")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v65"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v64"))))
                              [(Pcon none [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                                  ast.Let (some (implode (lit "v61")))
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "from_bvlProg"))
                                          («namespace».Short (implode (lit "Shift_2")))))
                                      [Ident («namespace».Short (implode (lit "v66"))),
                                        Ident («namespace».Short (implode (lit "v62")))])
                                    (Con none
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Fn")))))
                                              [Ident («namespace».Short (implode (lit "v69"))),
                                                Ident («namespace».Short (implode (lit "v68"))),
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "db_vars_vars_to_list"))),
                                                        Ident («namespace».Short (implode (lit "v61")))]],
                                                Ident («namespace».Short (implode (lit "v66"))),
                                                ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    Ident («namespace».Short (implode (lit "v63")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Ident («namespace».Short (implode (lit "v61")))]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Letrec_1")))))
                            [Pvar (implode (lit "v87")), Pvar (implode (lit "v86")), Pvar (implode (lit "v85")),
                              Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                          ast.Let (some (implode (lit "v82")))
                            (ast.App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "length")))),
                                Ident («namespace».Short (implode (lit "v84")))])
                            (ast.Let (some (implode (lit "v75")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Fun (implode (lit "v81"))
                                        (Mat (Ident («namespace».Short (implode (lit "v81"))))
                                          [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                                              ast.Let (some (implode (lit "v78")))
                                                (ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v79"))),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                (Mat (Ident («namespace».Short (implode (lit "v78"))))
                                                  [(Pcon none [Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                                                      Con none
                                                        [Con none
                                                            [Ident («namespace».Short (implode (lit "v80"))),
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "hd")))),
                                                                  Ident («namespace».Short (implode (lit "v77")))]],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_bvlProg"))
                                                                («namespace».Short (implode (lit "Shift_2")))))
                                                            [ast.App (Arith ast.Add IntT)
                                                                [Ident («namespace».Short (implode (lit "v80"))),
                                                                  Ident («namespace».Short (implode (lit "v82")))],
                                                              Ident («namespace».Short (implode (lit "v76")))]])]))])],
                                  Ident («namespace».Short (implode (lit "v84")))])
                              (ast.Let (some (implode (lit "v74")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Ident («namespace».Short (implode (lit "fst")))],
                                    Ident («namespace».Short (implode (lit "v75")))])
                                (ast.Let (some (implode (lit "v73")))
                                  (ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "db_vars_list_mk_union"))),
                                      ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Ident («namespace».Short (implode (lit "snd")))],
                                          Ident («namespace».Short (implode (lit "v75")))]])
                                  (ast.Let (some (implode (lit "v72")))
                                    (ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v83"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Mat (Ident («namespace».Short (implode (lit "v72"))))
                                      [(Pcon none [Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Letrec_1")))))
                                                    [Ident («namespace».Short (implode (lit "v87"))),
                                                      Ident («namespace».Short (implode (lit "v86"))),
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "db_vars_vars_to_list"))),
                                                              Ident («namespace».Short (implode (lit "v73")))]],
                                                      Ident («namespace».Short (implode (lit "v74"))),
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v71")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_bvlProg"))
                                                          («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                      Ident («namespace».Short (implode (lit "v73")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_bvlProg"))
                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "length")))),
                                                          Ident («namespace».Short (implode (lit "v84")))],
                                                      Ident («namespace».Short (implode (lit "v70")))]]])])))))),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_2")))))
                            [Pvar (implode (lit "v93")), Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                          ast.Let (some (implode (lit "v90")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                Ident («namespace».Short (implode (lit "v91")))])
                            (Mat (Ident («namespace».Short (implode (lit "v90"))))
                              [(Pcon none [Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Op_2")))))
                                            [Ident («namespace».Short (implode (lit "v93"))),
                                              Ident («namespace».Short (implode (lit "v92"))),
                                              Ident («namespace».Short (implode (lit "v89")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Ident («namespace».Short (implode (lit "v88")))])]))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v101")), Pvar (implode (lit "v100"))],
                    ast.Let (some (implode (lit "v99")))
                      (ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_call_free"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v103"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                      (Mat (Ident («namespace».Short (implode (lit "v99"))))
                        [(Pcon none [Pvar (implode (lit "v98")), Pvar (implode (lit "v97"))],
                            ast.Let (some (implode (lit "v96")))
                              (ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_call_free"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v101"))),
                                      Ident («namespace».Short (implode (lit "v100")))]])
                              (Mat (Ident («namespace».Short (implode (lit "v96"))))
                                [(Pcon none [Pvar (implode (lit "v95")), Pvar (implode (lit "v94"))],
                                    Con none
                                      [ast.App ListAppend
                                          [Ident («namespace».Short (implode (lit "v98"))),
                                            Ident («namespace».Short (implode (lit "v95")))],
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_bvlProg"))
                                                    («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                Ident («namespace».Short (implode (lit "v97")))],
                                            Ident («namespace».Short (implode (lit "v94")))]])]))]))])])]
    (implode (lit "clos_call_free"))

/- HOL4: from_closProg_env_76 = write «clos_call_free» clos_call_free_v from_closProg_env_75 -/
def from_closProg_env_76 : sem_env v :=
  write (implode (lit "clos_call_free")) clos_call_free_v from_closProg_env_75

/- HOL4: clos_call_closed_v =
  Closure (merge_env from_closProg_env_76 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (App Equality
       [App Opapp
          [Var (Long «from_bvlProg» (Short «db_vars_db_to_set»));
           App Opapp
             [Var (Short «snd»);
              App Opapp
                [Var (Short «clos_call_free»); Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]]];
        Con (SOME (Short «Ln»)) []]) -/
def clos_call_closed_v : v :=
  Closure (merge_env from_closProg_env_76 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (ast.App Equality
      [ast.App Opapp
          [Ident
              («namespace».Long (implode (lit "from_bvlProg")) («namespace».Short (implode (lit "db_vars_db_to_set")))),
            ast.App Opapp
              [Ident («namespace».Short (implode (lit "snd"))),
                ast.App Opapp
                  [Ident («namespace».Short (implode (lit "clos_call_free"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v1"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
        Con (some («namespace».Short (implode (lit "Ln")))) []])

/- HOL4: from_closProg_env_77 = write «clos_call_closed» clos_call_closed_v from_closProg_env_76 -/
def from_closProg_env_77 : sem_env v :=
  write (implode (lit "clos_call_closed")) clos_call_closed_v from_closProg_env_76

/- HOL4: list_list_rel_v =
  Recclosure (merge_env from_closProg_env_77 (merge_env from_bvlProg_env_167 init_env))
    [(«list_list_rel»,«v7»,
      Fun «v9»
        (Fun «v8»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «v8»))
                  [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
               (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v8»))
                  [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                    Log Andalso (App Opapp [App Opapp [Var (Short «v7»); Var (Short «v6»)]; Var (Short «v4»)])
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «list_list_rel»); Var (Short «v7»)]; Var (Short «v5»)];
                          Var (Short «v3»)]))])])))] «list_list_rel» -/
def list_list_rel_v : v :=
  Recclosure (merge_env from_closProg_env_77 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "list_list_rel"), implode (lit "v7"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v8"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Log Andalso
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Ident («namespace».Short (implode (lit "v6")))],
                              Ident («namespace».Short (implode (lit "v4")))])
                          (ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "list_list_rel"))),
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "v3")))]))])])))]
    (implode (lit "list_list_rel"))

/- HOL4: from_closProg_env_78 = write «list_list_rel» list_list_rel_v from_closProg_env_77 -/
def from_closProg_env_78 : sem_env v :=
  write (implode (lit "list_list_rel")) list_list_rel_v from_closProg_env_77

/- HOL4: clos_call_code_list_v =
  Recclosure (merge_env from_closProg_env_78 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_call_code_list»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v9»));
               (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v6»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v9»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        App Opapp
                          [App Opapp
                             [App Opapp
                                [Var (Short «clos_call_code_list»);
                                 App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 2)]]; Var (Short «v5»)];
                           Con NONE
                             [Var (Short «v2»);
                              Con (SOME (Short «::»))
                                [Con NONE
                                   [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 1)];
                                    Con NONE [Var (Short «v4»); Var (Short «v3»)]]; Var (Short «v1»)]]])])])])))]
    «clos_call_code_list» -/
def clos_call_code_list_v : v :=
  Recclosure (merge_env from_closProg_env_78 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_call_code_list"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v9")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v9"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_call_code_list"))),
                                          ast.App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Lit (IntLit (int_of_num 2))]],
                                      Ident («namespace».Short (implode (lit "v5")))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [ast.App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v7"))),
                                                  Lit (IntLit (int_of_num 1))],
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                  Ident («namespace».Short (implode (lit "v3")))]],
                                          Ident («namespace».Short (implode (lit "v1")))]]])])])])))]
    (implode (lit "clos_call_code_list"))

/- HOL4: from_closProg_env_79 = write «clos_call_code_list» clos_call_code_list_v from_closProg_env_78 -/
def from_closProg_env_79 : sem_env v :=
  write (implode (lit "clos_call_code_list")) clos_call_code_list_v from_closProg_env_78

/- HOL4: clos_call_calls_list_v =
  Recclosure (merge_env from_closProg_env_79 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_call_calls_list»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Fun «v8»
              (Mat (Var (Short «v8»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                   Mat (Var (Short «v4»))
                     [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                       Con (SOME (Short «::»))
                         [Con NONE
                            [Var (Short «v2»);
                             Con (SOME (Long «explorerProg» (Short «Call_4»)))
                               [Var (Short «v5»); Lit (IntLit 0);
                                App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 1)];
                                App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «clos_call_genlist_var»); Var (Short «v5»)]; Lit (IntLit 1)];
                                   Var (Short «v2»)]]];
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «clos_call_calls_list»); Var (Short «v5»)];
                                   App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)]];
                                App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 2)]]; Var (Short «v3»)]])])]))))]
    «clos_call_calls_list» -/
def clos_call_calls_list_v : v :=
  Recclosure (merge_env from_closProg_env_79 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_call_calls_list"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v8"))
              (Mat (Ident («namespace».Short (implode (lit "v8"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "[]")))) []),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat (Ident («namespace».Short (implode (lit "v4"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Call_4")))))
                                    [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 0)),
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))],
                                      ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_call_genlist_var"))),
                                                  Ident («namespace».Short (implode (lit "v5")))],
                                              Lit (IntLit (int_of_num 1))],
                                          Ident («namespace».Short (implode (lit "v2")))]]],
                              ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_call_calls_list"))),
                                              Ident («namespace».Short (implode (lit "v5")))],
                                          ast.App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v6"))),
                                              Lit (IntLit (int_of_num 1))]],
                                      ast.App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 2))]],
                                  Ident («namespace».Short (implode (lit "v3")))]])])]))))]
    (implode (lit "clos_call_calls_list"))

/- HOL4: from_closProg_env_80 = write «clos_call_calls_list» clos_call_calls_list_v from_closProg_env_79 -/
def from_closProg_env_80 : sem_env v :=
  write (implode (lit "clos_call_calls_list")) clos_call_calls_list_v from_closProg_env_79

/- HOL4: clos_call_calls_v =
  Recclosure (merge_env from_closProg_env_80 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_call_calls»,«v128»,
      Fun «v129»
        (Mat (Var (Short «v128»))
           [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v129»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v127»; Pvar «v126»],
             Mat (Var (Short «v126»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v127»))
                   [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                     Con NONE
                       [Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)];
                           Con (SOME (Short «[]»)) []]; Var (Short «v129»)]);
                    (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»; Pvar «v15»],
                     Let (SOME «v14»)
                       (App Opapp
                          [App Opapp
                             [Var (Short «clos_call_calls»);
                              Con (SOME (Short «::»)) [Var (Short «v17»); Con (SOME (Short «[]»)) []]];
                           Var (Short «v129»)])
                       (Mat (Var (Short «v14»))
                          [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                            Let (SOME «v11»)
                              (App Opapp
                                 [App Opapp
                                    [Var (Short «clos_call_calls»);
                                     Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]];
                                  Var (Short «v12»)])
                              (Mat (Var (Short «v11»))
                                 [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                   Let (SOME «v8»)
                                     (App Opapp
                                        [App Opapp
                                           [Var (Short «clos_call_calls»);
                                            Con (SOME (Short «::»)) [Var (Short «v15»); Con (SOME (Short «[]»)) []]];
                                         Var (Short «v9»)])
                                     (Mat (Var (Short «v8»))
                                        [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                          Let (SOME «v5»)
                                            (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v13»)])
                                            (Let (SOME «v4»)
                                               (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v10»)])
                                               (Let (SOME «v3»)
                                                  (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v7»)])
                                                  (Con NONE
                                                     [Con (SOME (Short «::»))
                                                        [Con (SOME (Long «explorerProg» (Short «If_4»)))
                                                           [Var (Short «v18»); Var (Short «v5»); Var (Short «v4»);
                                                            Var (Short «v3»)]; Con (SOME (Short «[]»)) []];
                                                      Var (Short «v6»)]))))]))]))]));
                    (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v28»; Pvar «v27»; Pvar «v26»],
                     Let (SOME «v25»)
                       (App Opapp [App Opapp [Var (Short «clos_call_calls»); Var (Short «v27»)]; Var (Short «v129»)])
                       (Mat (Var (Short «v25»))
                          [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                            Let (SOME «v22»)
                              (App Opapp
                                 [App Opapp
                                    [Var (Short «clos_call_calls»);
                                     Con (SOME (Short «::»)) [Var (Short «v26»); Con (SOME (Short «[]»)) []]];
                                  Var (Short «v23»)])
                              (Mat (Var (Short «v22»))
                                 [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                   Let (SOME «v19») (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v21»)])
                                     (Con NONE
                                        [Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                                              [Var (Short «v28»); Var (Short «v24»); Var (Short «v19»)];
                                            Con (SOME (Short «[]»)) []]; Var (Short «v20»)]))]))]));
                    (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v34»; Pvar «v33»],
                     Let (SOME «v32»)
                       (App Opapp
                          [App Opapp
                             [Var (Short «clos_call_calls»);
                              Con (SOME (Short «::»)) [Var (Short «v33»); Con (SOME (Short «[]»)) []]];
                           Var (Short «v129»)])
                       (Mat (Var (Short «v32»))
                          [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                            Let (SOME «v29») (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v31»)])
                              (Con NONE
                                 [Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                                       [Var (Short «v34»); Var (Short «v29»)]; Con (SOME (Short «[]»)) []];
                                  Var (Short «v30»)]))]));
                    (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v45»; Pvar «v44»; Pvar «v43»],
                     Let (SOME «v42»)
                       (App Opapp
                          [App Opapp
                             [Var (Short «clos_call_calls»);
                              Con (SOME (Short «::»)) [Var (Short «v44»); Con (SOME (Short «[]»)) []]];
                           Var (Short «v129»)])
                       (Mat (Var (Short «v42»))
                          [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                            Let (SOME «v39»)
                              (App Opapp
                                 [App Opapp
                                    [Var (Short «clos_call_calls»);
                                     Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]];
                                  Var (Short «v40»)])
                              (Mat (Var (Short «v39»))
                                 [(Pcon NONE [Pvar «v38»; Pvar «v37»],
                                   Let (SOME «v36») (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v41»)])
                                     (Let (SOME «v35») (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v38»)])
                                        (Con NONE
                                           [Con (SOME (Short «::»))
                                              [Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                                                 [Var (Short «v45»); Var (Short «v36»); Var (Short «v35»)];
                                               Con (SOME (Short «[]»)) []]; Var (Short «v37»)])))]))]));
                    (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v51»; Pvar «v50»],
                     Let (SOME «v49»)
                       (App Opapp
                          [App Opapp
                             [Var (Short «clos_call_calls»);
                              Con (SOME (Short «::»)) [Var (Short «v50»); Con (SOME (Short «[]»)) []]];
                           Var (Short «v129»)])
                       (Mat (Var (Short «v49»))
                          [(Pcon NONE [Pvar «v48»; Pvar «v47»],
                            Let (SOME «v46») (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v48»)])
                              (Con NONE
                                 [Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Tick_4»)))
                                       [Var (Short «v51»); Var (Short «v46»)]; Con (SOME (Short «[]»)) []];
                                  Var (Short «v47»)]))]));
                    (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v58»; Pvar «v57»; Pvar «v56»; Pvar «v55»],
                     Let (SOME «v54»)
                       (App Opapp [App Opapp [Var (Short «clos_call_calls»); Var (Short «v55»)]; Var (Short «v129»)])
                       (Mat (Var (Short «v54»))
                          [(Pcon NONE [Pvar «v53»; Pvar «v52»],
                            Con NONE
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Call_4»)))
                                    [Var (Short «v58»); Var (Short «v57»); Var (Short «v56»); Var (Short «v53»)];
                                  Con (SOME (Short «[]»)) []]; Var (Short «v52»)])]));
                    (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v71»; Pvar «v70»; Pvar «v69»; Pvar «v68»],
                     Let (SOME «v67»)
                       (App Opapp [App Opapp [Var (Short «clos_call_calls»); Var (Short «v68»)]; Var (Short «v129»)])
                       (Mat (Var (Short «v67»))
                          [(Pcon NONE [Pvar «v66»; Pvar «v65»],
                            Let (SOME «v64»)
                              (App Opapp
                                 [App Opapp
                                    [Var (Short «clos_call_calls»);
                                     Con (SOME (Short «::»)) [Var (Short «v69»); Con (SOME (Short «[]»)) []]];
                                  Var (Short «v65»)])
                              (Mat (Var (Short «v64»))
                                 [(Pcon NONE [Pvar «v63»; Pvar «v62»],
                                   Let (SOME «v61») (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v63»)])
                                     (Let (SOME «v59»)
                                        (Mat (Var (Short «v70»))
                                           [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0));
                                            (Pcon (SOME (Short «Some»)) [Pvar «v60»],Var (Short «v60»))])
                                        (If
                                           (Log Andalso
                                              (App Opapp [Var (Long «Option» (Short «isSome»)); Var (Short «v70»)])
                                              (App Opapp
                                                 [Var (Long «Option» (Short «isSome»));
                                                  App Opapp
                                                    [App Opapp [Var (Short «sptree_lookup»); Var (Short «v59»)];
                                                     App Opapp [Var (Short «fst»); Var (Short «v62»)]]]))
                                           (If (App Opapp [Var (Short «closlang_pure»); Var (Short «v69»)])
                                              (Con NONE
                                                 [Con (SOME (Short «::»))
                                                    [Con (SOME (Long «explorerProg» (Short «Call_4»)))
                                                       [Var (Short «v71»);
                                                        App Opapp
                                                          [Var (Long «List» (Short «length»)); Var (Short «v66»)];
                                                        App (Arith Add IntT) [Var (Short «v59»); Lit (IntLit 1)];
                                                        Var (Short «v66»)]; Con (SOME (Short «[]»)) []];
                                                  Var (Short «v62»)])
                                              (Con NONE
                                                 [Con (SOME (Short «::»))
                                                    [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                                                       [App Opapp
                                                          [App Opapp
                                                             [Var (Short «backend_common_mk_cons»); Var (Short «v71»)];
                                                           Lit (IntLit 0)];
                                                        App Opapp
                                                          [App Opapp
                                                             [Var (Long «List» (Short «snoc»)); Var (Short «v61»)];
                                                           Var (Short «v66»)];
                                                        Con (SOME (Long «explorerProg» (Short «Call_4»)))
                                                          [App Opapp
                                                             [App Opapp
                                                                [Var (Short «backend_common_mk_cons»);
                                                                 Var (Short «v71»)]; Lit (IntLit 1)];
                                                           App Opapp
                                                             [Var (Long «List» (Short «length»)); Var (Short «v66»)];
                                                           App (Arith Add IntT) [Var (Short «v59»); Lit (IntLit 1)];
                                                           App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [Var (Short «clos_call_genlist_var»);
                                                                    Con (SOME (Long «explorerProg» (Short «None_1»))) []];
                                                                 Lit (IntLit 2)];
                                                              App Opapp
                                                                [Var (Long «List» (Short «length»)); Var (Short «v66»)]]]];
                                                     Con (SOME (Short «[]»)) []]; Var (Short «v62»)]))
                                           (Con NONE
                                              [Con (SOME (Short «::»))
                                                 [Con (SOME (Long «explorerProg» (Short «App_1»)))
                                                    [Var (Short «v71»); Var (Short «v70»); Var (Short «v61»);
                                                     Var (Short «v66»)]; Con (SOME (Short «[]»)) []]; Var (Short «v62»)]))))]))]));
                    (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                       [Pvar «v86»; Pvar «v85»; Pvar «v84»; Pvar «v83»; Pvar «v82»],
                     Let (SOME «v80»)
                       (Mat (Var (Short «v85»))
                          [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0));
                           (Pcon (SOME (Short «Some»)) [Pvar «v81»],Var (Short «v81»))])
                       (Let (SOME «v79»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «clos_call_insert_each»); Var (Short «v80»)]; Lit (IntLit 1)];
                              Var (Short «v129»)])
                          (Let (SOME «v78»)
                             (App Opapp
                                [App Opapp
                                   [Var (Short «clos_call_calls»);
                                    Con (SOME (Short «::»)) [Var (Short «v82»); Con (SOME (Short «[]»)) []]];
                                 Var (Short «v79»)])
                             (Mat (Var (Short «v78»))
                                [(Pcon NONE [Pvar «v77»; Pvar «v76»],
                                  Let (SOME «v75»)
                                    (Con NONE
                                       [App Opapp [Var (Short «fst»); Var (Short «v76»)];
                                        Con (SOME (Short «::»))
                                          [Con NONE
                                             [App (Arith Add IntT) [Var (Short «v80»); Lit (IntLit 1)];
                                              Con NONE
                                                [Var (Short «v83»);
                                                 App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v77»)]]];
                                           App Opapp [Var (Short «snd»); Var (Short «v76»)]]])
                                    (If
                                       (App Opapp
                                          [Var (Short «clos_call_closed»);
                                           Con (SOME (Long «explorerProg» (Short «Fn»)))
                                             [Var (Short «v86»); Var (Short «v85»); Var (Short «v84»);
                                              Var (Short «v83»);
                                              App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v77»)]]])
                                       (Con NONE
                                          [Con (SOME (Short «::»))
                                             [Con (SOME (Long «explorerProg» (Short «Fn»)))
                                                [Var (Short «v86»); Var (Short «v85»); Var (Short «v84»);
                                                 Var (Short «v83»);
                                                 Con (SOME (Long «explorerProg» (Short «Call_4»)))
                                                   [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                                                    Lit (IntLit 0);
                                                    App (Arith Add IntT) [Var (Short «v80»); Lit (IntLit 1)];
                                                    App Opapp
                                                      [App Opapp
                                                         [App Opapp
                                                            [Var (Short «clos_call_genlist_var»);
                                                             Con (SOME (Long «explorerProg» (Short «None_1»))) []];
                                                          Lit (IntLit 1)]; Var (Short «v83»)]]];
                                              Con (SOME (Short «[]»)) []]; Var (Short «v75»)])
                                       (Let (SOME «v74»)
                                          (App Opapp
                                             [App Opapp
                                                [Var (Short «clos_call_calls»);
                                                 Con (SOME (Short «::»)) [Var (Short «v82»); Con (SOME (Short «[]»)) []]];
                                              Var (Short «v129»)])
                                          (Mat (Var (Short «v74»))
                                             [(Pcon NONE [Pvar «v73»; Pvar «v72»],
                                               Con NONE
                                                 [Con (SOME (Short «::»))
                                                    [Con (SOME (Long «explorerProg» (Short «Fn»)))
                                                       [Var (Short «v86»); Var (Short «v85»); Var (Short «v84»);
                                                        Var (Short «v83»);
                                                        App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v73»)]];
                                                     Con (SOME (Short «[]»)) []]; Var (Short «v72»)])]))))]))));
                    (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                       [Pvar «v111»; Pvar «v110»; Pvar «v109»; Pvar «v108»; Pvar «v107»],
                     Let (SOME «v105»)
                       (Mat (Var (Short «v110»))
                          [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0));
                           (Pcon (SOME (Short «Some»)) [Pvar «v106»],Var (Short «v106»))])
                       (Let (SOME «v104»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «clos_call_insert_each»); Var (Short «v105»)];
                                 App Opapp [Var (Long «List» (Short «length»)); Var (Short «v108»)]];
                              Var (Short «v129»)])
                          (Let (SOME «v103»)
                             (App Opapp
                                [App Opapp
                                   [Var (Short «clos_call_calls»);
                                    App Opapp
                                      [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                                       Var (Short «v108»)]]; Var (Short «v104»)])
                             (Mat (Var (Short «v103»))
                                [(Pcon NONE [Pvar «v102»; Pvar «v101»],
                                  If
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [Var (Short «list_list_rel»);
                                              Fun «v90»
                                                (Mat (Var (Short «v90»))
                                                   [(Pcon NONE [Pvar «v89»; Pvar «v88»],
                                                     Fun «v87»
                                                       (App Opapp
                                                          [Var (Short «clos_call_closed»);
                                                           Con (SOME (Long «explorerProg» (Short «Fn»)))
                                                             [Lit (StrLit «»); Con (SOME (Short «None»)) [];
                                                              Con (SOME (Short «None»)) []; Var (Short «v89»);
                                                              Var (Short «v87»)]]))])]; Var (Short «v108»)];
                                        Var (Short «v102»)])
                                    (Let (SOME «v94»)
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «clos_call_code_list»); Var (Short «v105»)];
                                              App Opapp
                                                [Var (Long «List» (Short «zip»));
                                                 Con NONE
                                                   [App Opapp
                                                      [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                                                       Var (Short «v108»)]; Var (Short «v102»)]]]; Var (Short «v101»)])
                                       (Let (SOME «v93»)
                                          (App Opapp
                                             [App Opapp
                                                [Var (Short «clos_call_calls»);
                                                 Con (SOME (Short «::»))
                                                   [Var (Short «v107»); Con (SOME (Short «[]»)) []]]; Var (Short «v94»)])
                                          (Mat (Var (Short «v93»))
                                             [(Pcon NONE [Pvar «v92»; Pvar «v91»],
                                               Con NONE
                                                 [Con (SOME (Short «::»))
                                                    [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                                                       [Var (Short «v111»); Var (Short «v110»); Var (Short «v109»);
                                                        App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [Var (Short «clos_call_calls_list»);
                                                                    Con (SOME (Long «explorerProg» (Short «None_1»))) []];
                                                                 Lit (IntLit 1)]; Var (Short «v105»)];
                                                           Var (Short «v108»)];
                                                        App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v92»)]];
                                                     Con (SOME (Short «[]»)) []]; Var (Short «v91»)])])))
                                    (Let (SOME «v100»)
                                       (App Opapp
                                          [App Opapp
                                             [Var (Short «clos_call_calls»);
                                              App Opapp
                                                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                                                 Var (Short «v108»)]]; Var (Short «v129»)])
                                       (Mat (Var (Short «v100»))
                                          [(Pcon NONE [Pvar «v99»; Pvar «v98»],
                                            Let (SOME «v97»)
                                              (App Opapp
                                                 [App Opapp
                                                    [Var (Short «clos_call_calls»);
                                                     Con (SOME (Short «::»))
                                                       [Var (Short «v107»); Con (SOME (Short «[]»)) []]];
                                                  Var (Short «v98»)])
                                              (Mat (Var (Short «v97»))
                                                 [(Pcon NONE [Pvar «v96»; Pvar «v95»],
                                                   Con NONE
                                                     [Con (SOME (Short «::»))
                                                        [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                                                           [Var (Short «v111»); Var (Short «v110»); Var (Short «v109»);
                                                            App Opapp
                                                              [Var (Long «List» (Short «zip»));
                                                               Con NONE
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [Var (Long «List» (Short «map»));
                                                                        Var (Short «fst»)]; Var (Short «v108»)];
                                                                  Var (Short «v99»)]];
                                                            App Opapp
                                                              [Var (Long «List» (Short «hd»)); Var (Short «v96»)]];
                                                         Con (SOME (Short «[]»)) []]; Var (Short «v95»)])]))])))]))));
                    (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v117»; Pvar «v116»; Pvar «v115»],
                     Let (SOME «v114»)
                       (App Opapp [App Opapp [Var (Short «clos_call_calls»); Var (Short «v115»)]; Var (Short «v129»)])
                       (Mat (Var (Short «v114»))
                          [(Pcon NONE [Pvar «v113»; Pvar «v112»],
                            Con NONE
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                    [Var (Short «v117»); Var (Short «v116»); Var (Short «v113»)];
                                  Con (SOME (Short «[]»)) []]; Var (Short «v112»)])]))]);
                (Pcon (SOME (Short «::»)) [Pvar «v125»; Pvar «v124»],
                 Let (SOME «v123»)
                   (App Opapp
                      [App Opapp
                         [Var (Short «clos_call_calls»);
                          Con (SOME (Short «::»)) [Var (Short «v127»); Con (SOME (Short «[]»)) []]]; Var (Short «v129»)])
                   (Mat (Var (Short «v123»))
                      [(Pcon NONE [Pvar «v122»; Pvar «v121»],
                        Let (SOME «v120»)
                          (App Opapp
                             [App Opapp
                                [Var (Short «clos_call_calls»);
                                 Con (SOME (Short «::»)) [Var (Short «v125»); Var (Short «v124»)]]; Var (Short «v121»)])
                          (Mat (Var (Short «v120»))
                             [(Pcon NONE [Pvar «v119»; Pvar «v118»],
                               Con NONE [App ListAppend [Var (Short «v122»); Var (Short «v119»)]; Var (Short «v118»)])]))]))])]))]
    «clos_call_calls» -/
def clos_call_calls_v : v :=
  Recclosure (merge_env from_closProg_env_80 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_call_calls"), implode (lit "v128"),
        Fun (implode (lit "v129"))
          (Mat (Ident («namespace».Short (implode (lit "v128"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Ident («namespace».Short (implode (lit "v129")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v127")), Pvar (implode (lit "v126"))],
                Mat (Ident («namespace».Short (implode (lit "v126"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v127"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_3")))))
                              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con none
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v2"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Ident («namespace».Short (implode (lit "v129")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "If_4")))))
                              [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16")),
                                Pvar (implode (lit "v15"))],
                            ast.Let (some (implode (lit "v14")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v17"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Ident («namespace».Short (implode (lit "v129")))])
                              (Mat (Ident («namespace».Short (implode (lit "v14"))))
                                [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                    ast.Let (some (implode (lit "v11")))
                                      (ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v16"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Ident («namespace».Short (implode (lit "v12")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                        [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                            ast.Let (some (implode (lit "v8")))
                                              (ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v15"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Ident («namespace».Short (implode (lit "v9")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v8"))))
                                                [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                                    ast.Let (some (implode (lit "v5")))
                                                      (ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v13")))])
                                                      (ast.Let (some (implode (lit "v4")))
                                                        (ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "hd")))),
                                                            Ident («namespace».Short (implode (lit "v10")))])
                                                        (ast.Let (some (implode (lit "v3")))
                                                          (ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "hd")))),
                                                              Ident («namespace».Short (implode (lit "v7")))])
                                                          (Con none
                                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "If_4")))))
                                                                    [Ident («namespace».Short (implode (lit "v18"))),
                                                                      Ident («namespace».Short (implode (lit "v5"))),
                                                                      Ident («namespace».Short (implode (lit "v4"))),
                                                                      Ident («namespace».Short (implode (lit "v3")))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Ident
                                                                («namespace».Short (implode (lit "v6")))]))))]))]))])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_3")))))
                              [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                            ast.Let (some (implode (lit "v25")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  Ident («namespace».Short (implode (lit "v129")))])
                              (Mat (Ident («namespace».Short (implode (lit "v25"))))
                                [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                    ast.Let (some (implode (lit "v22")))
                                      (ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v26"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Ident («namespace».Short (implode (lit "v23")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v22"))))
                                        [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                            ast.Let (some (implode (lit "v19")))
                                              (ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  Ident («namespace».Short (implode (lit "v21")))])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Let_3")))))
                                                        [Ident («namespace».Short (implode (lit "v28"))),
                                                          Ident («namespace».Short (implode (lit "v24"))),
                                                          Ident («namespace».Short (implode (lit "v19")))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Ident («namespace».Short (implode (lit "v20")))]))]))])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                            ast.Let (some (implode (lit "v32")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v33"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Ident («namespace».Short (implode (lit "v129")))])
                              (Mat (Ident («namespace».Short (implode (lit "v32"))))
                                [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                    ast.Let (some (implode (lit "v29")))
                                      (ast.App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "hd")))),
                                          Ident («namespace».Short (implode (lit "v31")))])
                                      (Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Raise_4")))))
                                                [Ident («namespace».Short (implode (lit "v34"))),
                                                  Ident («namespace».Short (implode (lit "v29")))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Ident («namespace».Short (implode (lit "v30")))]))])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Handle_2")))))
                              [Pvar (implode (lit "v45")), Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                            ast.Let (some (implode (lit "v42")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v44"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Ident («namespace».Short (implode (lit "v129")))])
                              (Mat (Ident («namespace».Short (implode (lit "v42"))))
                                [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                                    ast.Let (some (implode (lit "v39")))
                                      (ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v43"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Ident («namespace».Short (implode (lit "v40")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v39"))))
                                        [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                            ast.Let (some (implode (lit "v36")))
                                              (ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  Ident («namespace».Short (implode (lit "v41")))])
                                              (ast.Let (some (implode (lit "v35")))
                                                (ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    Ident («namespace».Short (implode (lit "v38")))])
                                                (Con none
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Handle_2")))))
                                                          [Ident («namespace».Short (implode (lit "v45"))),
                                                            Ident («namespace».Short (implode (lit "v36"))),
                                                            Ident («namespace».Short (implode (lit "v35")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                                    Ident («namespace».Short (implode (lit "v37")))])))]))])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tick_4")))))
                              [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                            ast.Let (some (implode (lit "v49")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v50"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Ident («namespace».Short (implode (lit "v129")))])
                              (Mat (Ident («namespace».Short (implode (lit "v49"))))
                                [(Pcon none [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                                    ast.Let (some (implode (lit "v46")))
                                      (ast.App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "hd")))),
                                          Ident («namespace».Short (implode (lit "v48")))])
                                      (Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Tick_4")))))
                                                [Ident («namespace».Short (implode (lit "v51"))),
                                                  Ident («namespace».Short (implode (lit "v46")))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Ident («namespace».Short (implode (lit "v47")))]))])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Call_4")))))
                              [Pvar (implode (lit "v58")), Pvar (implode (lit "v57")), Pvar (implode (lit "v56")),
                                Pvar (implode (lit "v55"))],
                            ast.Let (some (implode (lit "v54")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                      Ident («namespace».Short (implode (lit "v55")))],
                                  Ident («namespace».Short (implode (lit "v129")))])
                              (Mat (Ident («namespace».Short (implode (lit "v54"))))
                                [(Pcon none [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Call_4")))))
                                              [Ident («namespace».Short (implode (lit "v58"))),
                                                Ident («namespace».Short (implode (lit "v57"))),
                                                Ident («namespace».Short (implode (lit "v56"))),
                                                Ident («namespace».Short (implode (lit "v53")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Ident («namespace».Short (implode (lit "v52")))])])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "App_1")))))
                              [Pvar (implode (lit "v71")), Pvar (implode (lit "v70")), Pvar (implode (lit "v69")),
                                Pvar (implode (lit "v68"))],
                            ast.Let (some (implode (lit "v67")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                      Ident («namespace».Short (implode (lit "v68")))],
                                  Ident («namespace».Short (implode (lit "v129")))])
                              (Mat (Ident («namespace».Short (implode (lit "v67"))))
                                [(Pcon none [Pvar (implode (lit "v66")), Pvar (implode (lit "v65"))],
                                    ast.Let (some (implode (lit "v64")))
                                      (ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v69"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Ident («namespace».Short (implode (lit "v65")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v64"))))
                                        [(Pcon none [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                                            ast.Let (some (implode (lit "v61")))
                                              (ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  Ident («namespace».Short (implode (lit "v63")))])
                                              (ast.Let (some (implode (lit "v59")))
                                                (Mat (Ident («namespace».Short (implode (lit "v70"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Lit (IntLit (int_of_num 0))),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v60"))],
                                                      Ident («namespace».Short (implode (lit "v60"))))])
                                                (ast.If
                                                  (Log Andalso
                                                    (ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "Option"))
                                                            («namespace».Short (implode (lit "isSome")))),
                                                        Ident («namespace».Short (implode (lit "v70")))])
                                                    (ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "Option"))
                                                            («namespace».Short (implode (lit "isSome")))),
                                                        ast.App Opapp
                                                          [ast.App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "sptree_lookup"))),
                                                                Ident («namespace».Short (implode (lit "v59")))],
                                                            ast.App Opapp
                                                              [Ident («namespace».Short (implode (lit "fst"))),
                                                                Ident («namespace».Short (implode (lit "v62")))]]]))
                                                  (ast.If
                                                    (ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "closlang_pure"))),
                                                        Ident («namespace».Short (implode (lit "v69")))])
                                                    (Con none
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Call_4")))))
                                                              [Ident («namespace».Short (implode (lit "v71"))),
                                                                ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "length")))),
                                                                    Ident («namespace».Short (implode (lit "v66")))],
                                                                ast.App (Arith ast.Add IntT)
                                                                  [Ident («namespace».Short (implode (lit "v59"))),
                                                                    Lit (IntLit (int_of_num 1))],
                                                                Ident («namespace».Short (implode (lit "v66")))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Ident («namespace».Short (implode (lit "v62")))])
                                                    (Con none
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Let_3")))))
                                                              [ast.App Opapp
                                                                  [ast.App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "backend_common_mk_cons"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v71")))],
                                                                    Lit (IntLit (int_of_num 0))],
                                                                ast.App Opapp
                                                                  [ast.App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "List"))
                                                                            («namespace».Short (implode (lit "snoc")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v61")))],
                                                                    Ident («namespace».Short (implode (lit "v66")))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Call_4")))))
                                                                  [ast.App Opapp
                                                                      [ast.App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "backend_common_mk_cons"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v71")))],
                                                                        Lit (IntLit (int_of_num 1))],
                                                                    ast.App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "List"))
                                                                            («namespace».Short
                                                                              (implode (lit "length")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v66")))],
                                                                    ast.App (Arith ast.Add IntT)
                                                                      [Ident («namespace».Short (implode (lit "v59"))),
                                                                        Lit (IntLit (int_of_num 1))],
                                                                    ast.App Opapp
                                                                      [ast.App Opapp
                                                                          [ast.App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "clos_call_genlist_var"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "None_1")))))
                                                                                  []],
                                                                            Lit (IntLit (int_of_num 2))],
                                                                        ast.App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "length")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v66")))]]]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Ident («namespace».Short (implode (lit "v62")))]))
                                                  (Con none
                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "App_1")))))
                                                            [Ident («namespace».Short (implode (lit "v71"))),
                                                              Ident («namespace».Short (implode (lit "v70"))),
                                                              Ident («namespace».Short (implode (lit "v61"))),
                                                              Ident («namespace».Short (implode (lit "v66")))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Ident («namespace».Short (implode (lit "v62")))]))))]))])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Fn")))))
                              [Pvar (implode (lit "v86")), Pvar (implode (lit "v85")), Pvar (implode (lit "v84")),
                                Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                            ast.Let (some (implode (lit "v80")))
                              (Mat (Ident («namespace».Short (implode (lit "v85"))))
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Lit (IntLit (int_of_num 0))),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v81"))],
                                    Ident («namespace».Short (implode (lit "v81"))))])
                              (ast.Let (some (implode (lit "v79")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_call_insert_each"))),
                                            Ident («namespace».Short (implode (lit "v80")))],
                                        Lit (IntLit (int_of_num 1))],
                                    Ident («namespace».Short (implode (lit "v129")))])
                                (ast.Let (some (implode (lit "v78")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v82"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                      Ident («namespace».Short (implode (lit "v79")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v78"))))
                                    [(Pcon none [Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                                        ast.Let (some (implode (lit "v75")))
                                          (Con none
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "fst"))),
                                                  Ident («namespace».Short (implode (lit "v76")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [ast.App (Arith ast.Add IntT)
                                                        [Ident («namespace».Short (implode (lit "v80"))),
                                                          Lit (IntLit (int_of_num 1))],
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v83"))),
                                                          ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "hd")))),
                                                              Ident («namespace».Short (implode (lit "v77")))]]],
                                                  ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "snd"))),
                                                      Ident («namespace».Short (implode (lit "v76")))]]])
                                          (ast.If
                                            (ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_call_closed"))),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Fn")))))
                                                  [Ident («namespace».Short (implode (lit "v86"))),
                                                    Ident («namespace».Short (implode (lit "v85"))),
                                                    Ident («namespace».Short (implode (lit "v84"))),
                                                    Ident («namespace».Short (implode (lit "v83"))),
                                                    ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "hd")))),
                                                        Ident («namespace».Short (implode (lit "v77")))]]])
                                            (Con none
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Fn")))))
                                                      [Ident («namespace».Short (implode (lit "v86"))),
                                                        Ident («namespace».Short (implode (lit "v85"))),
                                                        Ident («namespace».Short (implode (lit "v84"))),
                                                        Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Call_4")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Lit (IntLit (int_of_num 0)),
                                                            ast.App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v80"))),
                                                                Lit (IntLit (int_of_num 1))],
                                                            ast.App Opapp
                                                              [ast.App Opapp
                                                                  [ast.App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "clos_call_genlist_var"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "None_1")))))
                                                                          []],
                                                                    Lit (IntLit (int_of_num 1))],
                                                                Ident («namespace».Short (implode (lit "v83")))]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Ident («namespace».Short (implode (lit "v75")))])
                                            (ast.Let (some (implode (lit "v74")))
                                              (ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v82"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Ident («namespace».Short (implode (lit "v129")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v74"))))
                                                [(Pcon none [Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Fn")))))
                                                              [Ident («namespace».Short (implode (lit "v86"))),
                                                                Ident («namespace».Short (implode (lit "v85"))),
                                                                Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v83"))),
                                                                ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "hd")))),
                                                                    Ident («namespace».Short (implode (lit "v73")))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Ident («namespace».Short (implode (lit "v72")))])]))))])))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Letrec_1")))))
                              [Pvar (implode (lit "v111")), Pvar (implode (lit "v110")), Pvar (implode (lit "v109")),
                                Pvar (implode (lit "v108")), Pvar (implode (lit "v107"))],
                            ast.Let (some (implode (lit "v105")))
                              (Mat (Ident («namespace».Short (implode (lit "v110"))))
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Lit (IntLit (int_of_num 0))),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v106"))],
                                    Ident («namespace».Short (implode (lit "v106"))))])
                              (ast.Let (some (implode (lit "v104")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_call_insert_each"))),
                                            Ident («namespace».Short (implode (lit "v105")))],
                                        ast.App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "length")))),
                                            Ident («namespace».Short (implode (lit "v108")))]],
                                    Ident («namespace».Short (implode (lit "v129")))])
                                (ast.Let (some (implode (lit "v103")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                          ast.App Opapp
                                            [ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "map")))),
                                                  Ident («namespace».Short (implode (lit "snd")))],
                                              Ident («namespace».Short (implode (lit "v108")))]],
                                      Ident («namespace».Short (implode (lit "v104")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v103"))))
                                    [(Pcon none [Pvar (implode (lit "v102")), Pvar (implode (lit "v101"))],
                                        ast.If
                                          (ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "list_list_rel"))),
                                                      Fun (implode (lit "v90"))
                                                        (Mat (Ident («namespace».Short (implode (lit "v90"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v89")),
                                                                  Pvar (implode (lit "v88"))],
                                                              Fun (implode (lit "v87"))
                                                                (ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "clos_call_closed"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Fn")))))
                                                                      [Lit (StrLit (implode [])),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "None"))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "None"))))
                                                                          [],
                                                                        Ident («namespace».Short (implode (lit "v89"))),
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v87")))]]))])],
                                                  Ident («namespace».Short (implode (lit "v108")))],
                                              Ident («namespace».Short (implode (lit "v102")))])
                                          (ast.Let (some (implode (lit "v94")))
                                            (ast.App Opapp
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "clos_call_code_list"))),
                                                        Ident («namespace».Short (implode (lit "v105")))],
                                                    ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "zip")))),
                                                        Con none
                                                          [ast.App Opapp
                                                              [ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "map")))),
                                                                    Ident («namespace».Short (implode (lit "fst")))],
                                                                Ident («namespace».Short (implode (lit "v108")))],
                                                            Ident («namespace».Short (implode (lit "v102")))]]],
                                                Ident («namespace».Short (implode (lit "v101")))])
                                            (ast.Let (some (implode (lit "v93")))
                                              (ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v107"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Ident («namespace».Short (implode (lit "v94")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v93"))))
                                                [(Pcon none [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Letrec_1")))))
                                                              [Ident («namespace».Short (implode (lit "v111"))),
                                                                Ident («namespace».Short (implode (lit "v110"))),
                                                                Ident («namespace».Short (implode (lit "v109"))),
                                                                ast.App Opapp
                                                                  [ast.App Opapp
                                                                      [ast.App Opapp
                                                                          [ast.App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "clos_call_calls_list"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "None_1")))))
                                                                                  []],
                                                                            Lit (IntLit (int_of_num 1))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v105")))],
                                                                    Ident («namespace».Short (implode (lit "v108")))],
                                                                ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "hd")))),
                                                                    Ident («namespace».Short (implode (lit "v92")))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Ident («namespace».Short (implode (lit "v91")))])])))
                                          (ast.Let (some (implode (lit "v100")))
                                            (ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                                    ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "snd")))],
                                                        Ident («namespace».Short (implode (lit "v108")))]],
                                                Ident («namespace».Short (implode (lit "v129")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v100"))))
                                              [(Pcon none [Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                                                  ast.Let (some (implode (lit "v97")))
                                                    (ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v107"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Ident («namespace».Short (implode (lit "v98")))])
                                                    (Mat (Ident («namespace».Short (implode (lit "v97"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v96")), Pvar (implode (lit "v95"))],
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Letrec_1")))))
                                                                    [Ident («namespace».Short (implode (lit "v111"))),
                                                                      Ident («namespace».Short (implode (lit "v110"))),
                                                                      Ident («namespace».Short (implode (lit "v109"))),
                                                                      ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "zip")))),
                                                                          Con none
                                                                            [ast.App Opapp
                                                                                [ast.App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "List"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "map")))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "fst")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v108")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v99")))]],
                                                                      ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short (implode (lit "hd")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v96")))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Ident
                                                                («namespace».Short (implode (lit "v95")))])]))])))])))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Pvar (implode (lit "v117")), Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                            ast.Let (some (implode (lit "v114")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                      Ident («namespace».Short (implode (lit "v115")))],
                                  Ident («namespace».Short (implode (lit "v129")))])
                              (Mat (Ident («namespace».Short (implode (lit "v114"))))
                                [(Pcon none [Pvar (implode (lit "v113")), Pvar (implode (lit "v112"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Op_2")))))
                                              [Ident («namespace».Short (implode (lit "v117"))),
                                                Ident («namespace».Short (implode (lit "v116"))),
                                                Ident («namespace».Short (implode (lit "v113")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Ident («namespace».Short (implode (lit "v112")))])]))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v125")), Pvar (implode (lit "v124"))],
                      ast.Let (some (implode (lit "v123")))
                        (ast.App Opapp
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v127"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Ident («namespace».Short (implode (lit "v129")))])
                        (Mat (Ident («namespace».Short (implode (lit "v123"))))
                          [(Pcon none [Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))],
                              ast.Let (some (implode (lit "v120")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v125"))),
                                            Ident («namespace».Short (implode (lit "v124")))]],
                                    Ident («namespace».Short (implode (lit "v121")))])
                                (Mat (Ident («namespace».Short (implode (lit "v120"))))
                                  [(Pcon none [Pvar (implode (lit "v119")), Pvar (implode (lit "v118"))],
                                      Con none
                                        [ast.App ListAppend
                                            [Ident («namespace».Short (implode (lit "v122"))),
                                              Ident («namespace».Short (implode (lit "v119")))],
                                          Ident («namespace».Short (implode (lit "v118")))])]))]))])]))]
    (implode (lit "clos_call_calls"))

/- HOL4: from_closProg_env_81 = write «clos_call_calls» clos_call_calls_v from_closProg_env_80 -/
def from_closProg_env_81 : sem_env v :=
  write (implode (lit "clos_call_calls")) clos_call_calls_v from_closProg_env_80

/- HOL4: clos_call_compile_v =
  Closure (merge_env from_closProg_env_81 (merge_env from_bvlProg_env_167 init_env)) «v4»
    (Fun «v5»
       (If (Var (Short «v4»))
          (Let (SOME «v3»)
             (App Opapp
                [App Opapp [Var (Short «clos_call_calls»); Var (Short «v5»)];
                 Con NONE [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []]])
             (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Con NONE [Var (Short «v2»); Var (Short «v1»)])]))
          (Con NONE [Var (Short «v5»); Con NONE [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []]]))) -/
def clos_call_compile_v : v :=
  Closure (merge_env from_closProg_env_81 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (ast.If (Ident («namespace».Short (implode (lit "v4"))))
        (ast.Let (some (implode (lit "v3")))
          (ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                  Ident («namespace».Short (implode (lit "v5")))],
              Con none
                [Con (some («namespace».Short (implode (lit "Ln")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []]])
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))
        (Con none
          [Ident («namespace».Short (implode (lit "v5"))),
            Con none
              [Con (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []]])))

/- HOL4: from_closProg_env_82 = write «clos_call_compile» clos_call_compile_v from_closProg_env_81 -/
def from_closProg_env_82 : sem_env v :=
  write (implode (lit "clos_call_compile")) clos_call_compile_v from_closProg_env_81

/- HOL4: BACKEND_COMMON_METADATA_TYPE empty_metadata backend_common_empty_metadata_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_closProg_env_82 (merge_env from_bvlProg_env_167 init_env))
      (Con (SOME (Long «explorerProg» (Short «Metadata»))) [Lit (StrLit «»); Con (SOME (Short «[]»)) []])
      (build_state (refs ++ refs') po') backend_common_empty_metadata_v ∧
    (no_change_refs (Con (SOME (Long «explorerProg» (Short «Metadata»))) [Lit (StrLit «»); Con (SOME (Short «[]»)) []]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_empty_metadata_v : v := (HOL.Aux.specPick fun x => BACKEND_COMMON_METADATA_TYPE empty_metadata x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_closProg_env_82 (merge_env from_bvlProg_env_167 init_env))
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Metadata")))))
            [Lit (StrLit (implode [])), Con (some («namespace».Short (implode (lit "[]")))) []])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con
              (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Metadata")))))
              [Lit (StrLit (implode [])), Con (some («namespace».Short (implode (lit "[]")))) []]) →
          refs' = [])).val

/- HOL4: from_closProg_env_83 =
  write «backend_common_empty_metadata» backend_common_empty_metadata_v from_closProg_env_82 -/
def from_closProg_env_83 : sem_env v :=
  write (implode (lit "backend_common_empty_metadata")) backend_common_empty_metadata_v from_closProg_env_82

/- HOL4: clos_call_compile_inc_v =
  Closure (merge_env from_closProg_env_83 (merge_env from_bvlProg_env_167 init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon NONE [Pvar «v7»; Pvar «v6»],
            Let (SOME «v5»)
              (App Opapp
                 [App Opapp [Var (Short «clos_call_calls»); Var (Short «v7»)];
                  Con NONE [Var (Short «v8»); Con (SOME (Short «[]»)) []]])
              (Mat (Var (Short «v5»))
                 [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                   Mat (Var (Short «v3»))
                     [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                       Con NONE
                         [Var (Short «v2»);
                          Con NONE
                            [Var (Short «v4»);
                             App Opapp
                               [App Opapp
                                  [Var (Long «from_bvlProg» (Short «backend_common_add_metadata»));
                                   Var (Short «backend_common_empty_metadata»)]; Var (Short «v1»)]]])])]))])) -/
def clos_call_compile_inc_v : v :=
  Closure (merge_env from_closProg_env_83 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
            ast.Let (some (implode (lit "v5")))
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_call_calls"))),
                      Ident («namespace».Short (implode (lit "v7")))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v8"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]])
              (Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con none
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Con none
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  ast.App Opapp
                                    [ast.App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_bvlProg"))
                                              («namespace».Short (implode (lit "backend_common_add_metadata")))),
                                          Ident («namespace».Short (implode (lit "backend_common_empty_metadata")))],
                                      Ident («namespace».Short (implode (lit "v1")))]]])])]))]))

/- HOL4: from_closProg_env_84 = write «clos_call_compile_inc» clos_call_compile_inc_v from_closProg_env_83 -/
def from_closProg_env_84 : sem_env v :=
  write (implode (lit "clos_call_compile_inc")) clos_call_compile_inc_v from_closProg_env_83

/- HOL4: clos_call_cond_call_compile_inc_v =
  Closure (merge_env from_closProg_env_84 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (If (Var (Short «v1»)) (Var (Short «clos_call_compile_inc»)) (App Opapp [Var (Short «curry»); Var (Short «id»)])) -/
def clos_call_cond_call_compile_inc_v : v :=
  Closure (merge_env from_closProg_env_84 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (ast.If (Ident («namespace».Short (implode (lit "v1"))))
      (Ident («namespace».Short (implode (lit "clos_call_compile_inc"))))
      (ast.App Opapp
        [Ident («namespace».Short (implode (lit "curry"))), Ident («namespace».Short (implode (lit "id")))]))

/- HOL4: from_closProg_env_85 =
  write «clos_call_cond_call_compile_inc» clos_call_cond_call_compile_inc_v from_closProg_env_84 -/
def from_closProg_env_85 : sem_env v :=
  write (implode (lit "clos_call_cond_call_compile_inc")) clos_call_cond_call_compile_inc_v from_closProg_env_84

/- HOL4: misc_zlookup_v =
  Closure (merge_env from_closProg_env_85 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Fun «v2»
       (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v2»)]; Var (Short «v3»)])
          [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0)); (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))])) -/
def misc_zlookup_v : v :=
  Closure (merge_env from_closProg_env_85 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Mat
        (ast.App Opapp
          [ast.App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v2")))],
            Ident («namespace».Short (implode (lit "v3")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "v1"))))]))

/- HOL4: from_closProg_env_86 = write «misc_zlookup» misc_zlookup_v from_closProg_env_85 -/
def from_closProg_env_86 : sem_env v :=
  write (implode (lit "misc_zlookup")) misc_zlookup_v from_closProg_env_85

/- HOL4: clos_annotate_get_var_v =
  Closure (merge_env from_closProg_env_86 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Fun «v2»
       (Fun «v1»
          (Fun «v4»
             (If (App (Test (Compare Lt) IntT) [Var (Short «v4»); Var (Short «v2»)]) (Var (Short «v4»))
                (App (Arith Add IntT)
                   [Var (Short «v2»);
                    App Opapp
                      [App Opapp [Var (Short «misc_zlookup»); Var (Short «v1»)];
                       App (Arith Sub IntT) [Var (Short «v4»); Var (Short «v2»)]]]))))) -/
def clos_annotate_get_var_v : v :=
  Closure (merge_env from_closProg_env_86 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v1"))
        (Fun (implode (lit "v4"))
          (ast.If
            (ast.App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v2")))])
            (Ident («namespace».Short (implode (lit "v4"))))
            (ast.App (Arith ast.Add IntT)
              [Ident («namespace».Short (implode (lit "v2"))),
                ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "misc_zlookup"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    ast.App (Arith ast.Sub IntT)
                      [Ident («namespace».Short (implode (lit "v4"))),
                        Ident («namespace».Short (implode (lit "v2")))]]])))))

/- HOL4: from_closProg_env_87 = write «clos_annotate_get_var» clos_annotate_get_var_v from_closProg_env_86 -/
def from_closProg_env_87 : sem_env v :=
  write (implode (lit "clos_annotate_get_var")) clos_annotate_get_var_v from_closProg_env_86

/- HOL4: clos_annotate_shifted_env_v =
  Recclosure (merge_env from_closProg_env_87 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_annotate_shifted_env»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ln»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v2»)]; Var (Short «v3»)];
                App Opapp
                  [App Opapp
                     [Var (Short «clos_annotate_shifted_env»); App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                   Var (Short «v1»)]])]))] «clos_annotate_shifted_env» -/
def clos_annotate_shifted_env_v : v :=
  Recclosure (merge_env from_closProg_env_87 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_annotate_shifted_env"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Ln")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                ast.App Opapp
                  [ast.App Opapp
                      [ast.App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v3")))],
                    ast.App Opapp
                      [ast.App Opapp
                          [Ident («namespace».Short (implode (lit "clos_annotate_shifted_env"))),
                            ast.App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "clos_annotate_shifted_env"))

/- HOL4: from_closProg_env_88 = write «clos_annotate_shifted_env» clos_annotate_shifted_env_v from_closProg_env_87 -/
def from_closProg_env_88 : sem_env v :=
  write (implode (lit "clos_annotate_shifted_env")) clos_annotate_shifted_env_v from_closProg_env_87

/- HOL4: clos_annotate_shift_v =
  Recclosure (merge_env from_closProg_env_88 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_annotate_shift»,«v78»,
      Fun «v79»
        (Fun «v80»
           (Fun «v81»
              (Mat (Var (Short «v78»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v77»; Pvar «v76»],
                   Mat (Var (Short «v76»))
                     [(Pcon (SOME (Short «[]»)) [],
                       Mat (Var (Short «v77»))
                         [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                [Var (Short «v2»);
                                 App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «clos_annotate_get_var»); Var (Short «v79»)];
                                          Var (Short «v80»)]; Var (Short «v81»)]; Var (Short «v1»)]];
                              Con (SOME (Short «[]»)) []]);
                          (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
                           Let (SOME «v5»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [Var (Short «clos_annotate_shift»);
                                          Con (SOME (Short «::»)) [Var (Short «v8»); Con (SOME (Short «[]»)) []]];
                                       Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v81»)])
                             (Let (SOME «v4»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [Var (Short «clos_annotate_shift»);
                                             Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]];
                                          Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v81»)])
                                (Let (SOME «v3»)
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «clos_annotate_shift»);
                                                Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]];
                                             Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v81»)])
                                   (Con (SOME (Short «::»))
                                      [Con (SOME (Long «explorerProg» (Short «If_4»)))
                                         [Var (Short «v9»);
                                          App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v5»)];
                                          App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v4»)];
                                          App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v3»)]];
                                       Con (SOME (Short «[]»)) []]))));
                          (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                           Let (SOME «v11»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «clos_annotate_shift»); Var (Short «v13»)];
                                       Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v81»)])
                             (Let (SOME «v10»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [Var (Short «clos_annotate_shift»);
                                             Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]];
                                          Var (Short «v79»)];
                                       App (Arith Add IntT)
                                         [Var (Short «v80»);
                                          App Opapp [Var (Long «List» (Short «length»)); Var (Short «v13»)]]];
                                    Var (Short «v81»)])
                                (Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                                      [Var (Short «v14»); Var (Short «v11»);
                                       App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v10»)]];
                                    Con (SOME (Short «[]»)) []])));
                          (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v17»; Pvar «v16»],
                           Let (SOME «v15»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [Var (Short «clos_annotate_shift»);
                                          Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]];
                                       Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v81»)])
                             (Con (SOME (Short «::»))
                                [Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                                   [Var (Short «v17»); App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v15»)]];
                                 Con (SOME (Short «[]»)) []]));
                          (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
                           Let (SOME «v19»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [Var (Short «clos_annotate_shift»);
                                          Con (SOME (Short «::»)) [Var (Short «v21»); Con (SOME (Short «[]»)) []]];
                                       Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v81»)])
                             (Let (SOME «v18»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [Var (Short «clos_annotate_shift»);
                                             Con (SOME (Short «::»)) [Var (Short «v20»); Con (SOME (Short «[]»)) []]];
                                          Var (Short «v79»)]; App (Arith Add IntT) [Var (Short «v80»); Lit (IntLit 1)]];
                                    Var (Short «v81»)])
                                (Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                                      [Var (Short «v22»); App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v19»)];
                                       App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v18»)]];
                                    Con (SOME (Short «[]»)) []])));
                          (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v25»; Pvar «v24»],
                           Let (SOME «v23»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [Var (Short «clos_annotate_shift»);
                                          Con (SOME (Short «::»)) [Var (Short «v24»); Con (SOME (Short «[]»)) []]];
                                       Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v81»)])
                             (Con (SOME (Short «::»))
                                [Con (SOME (Long «explorerProg» (Short «Tick_4»)))
                                   [Var (Short «v25»); App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v23»)]];
                                 Con (SOME (Short «[]»)) []]));
                          (Pcon (SOME (Long «explorerProg» (Short «Call_4»)))
                             [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                           Let (SOME «v26»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «clos_annotate_shift»); Var (Short «v27»)];
                                       Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v81»)])
                             (Con (SOME (Short «::»))
                                [Con (SOME (Long «explorerProg» (Short «Call_4»)))
                                   [Var (Short «v30»); Var (Short «v29»); Var (Short «v28»); Var (Short «v26»)];
                                 Con (SOME (Short «[]»)) []]));
                          (Pcon (SOME (Long «explorerProg» (Short «App_1»)))
                             [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»],
                           Let (SOME «v32»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [Var (Short «clos_annotate_shift»);
                                          Con (SOME (Short «::»)) [Var (Short «v34»); Con (SOME (Short «[]»)) []]];
                                       Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v81»)])
                             (Let (SOME «v31»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «clos_annotate_shift»); Var (Short «v33»)];
                                          Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v81»)])
                                (Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «App_1»)))
                                      [Var (Short «v36»); Var (Short «v35»);
                                       App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v32»)]; Var (Short «v31»)];
                                    Con (SOME (Short «[]»)) []])));
                          (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                             [Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»; Pvar «v44»],
                           Let (SOME «v43») (App (Arith Add IntT) [Var (Short «v79»); Var (Short «v80»)])
                             (Let (SOME «v41»)
                                (Mat (Var (Short «v46»))
                                   [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
                                    (Pcon (SOME (Short «Some»)) [Pvar «v42»],Var (Short «v42»))])
                                (Let (SOME «v39»)
                                   (App Opapp
                                      [App Opapp
                                         [Var (Long «List» (Short «filter»));
                                          Fun «v40»
                                            (App (Test (Compare Lt) IntT) [Var (Short «v40»); Var (Short «v43»)])];
                                       Var (Short «v41»)])
                                   (Let (SOME «v38»)
                                      (App Opapp
                                         [App Opapp
                                            [Var (Long «List» (Short «map»));
                                             App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «clos_annotate_get_var»); Var (Short «v79»)];
                                                   Var (Short «v80»)]; Var (Short «v81»)]]; Var (Short «v39»)])
                                      (Let (SOME «v37»)
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Short «clos_annotate_shift»);
                                                      Con (SOME (Short «::»))
                                                        [Var (Short «v44»); Con (SOME (Short «[]»)) []]];
                                                   Var (Short «v43»)]; Var (Short «v45»)];
                                             App Opapp
                                               [App Opapp [Var (Short «clos_annotate_shifted_env»); Lit (IntLit 0)];
                                                Var (Short «v39»)]])
                                         (Con (SOME (Short «::»))
                                            [Con (SOME (Long «explorerProg» (Short «Fn»)))
                                               [Var (Short «v48»); Var (Short «v47»);
                                                Con (SOME (Short «Some»)) [Var (Short «v38»)]; Var (Short «v45»);
                                                App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v37»)]];
                                             Con (SOME (Short «[]»)) []]))))));
                          (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                             [Pvar «v67»; Pvar «v66»; Pvar «v65»; Pvar «v64»; Pvar «v63»],
                           Let (SOME «v61»)
                             (Mat (Var (Short «v65»))
                                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
                                 (Pcon (SOME (Short «Some»)) [Pvar «v62»],Var (Short «v62»))])
                             (Let (SOME «v60») (App (Arith Add IntT) [Var (Short «v79»); Var (Short «v80»)])
                                (Let (SOME «v58»)
                                   (App Opapp
                                      [App Opapp
                                         [Var (Long «List» (Short «filter»));
                                          Fun «v59»
                                            (App (Test (Compare Lt) IntT) [Var (Short «v59»); Var (Short «v60»)])];
                                       Var (Short «v61»)])
                                   (Let (SOME «v57»)
                                      (App Opapp
                                         [App Opapp
                                            [Var (Long «List» (Short «map»));
                                             App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «clos_annotate_get_var»); Var (Short «v79»)];
                                                   Var (Short «v80»)]; Var (Short «v81»)]]; Var (Short «v58»)])
                                      (Let (SOME «v56»)
                                         (App Opapp
                                            [App Opapp [Var (Short «clos_annotate_shifted_env»); Lit (IntLit 0)];
                                             Var (Short «v58»)])
                                         (Let (SOME «v55»)
                                            (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v64»)])
                                            (Let (SOME «v50»)
                                               (App Opapp
                                                  [App Opapp
                                                     [Var (Long «List» (Short «map»));
                                                      Fun «v54»
                                                        (Mat (Var (Short «v54»))
                                                           [(Pcon NONE [Pvar «v53»; Pvar «v52»],
                                                             Let (SOME «v51»)
                                                               (App Opapp
                                                                  [App Opapp
                                                                     [App Opapp
                                                                        [App Opapp
                                                                           [Var (Short «clos_annotate_shift»);
                                                                            Con (SOME (Short «::»))
                                                                              [Var (Short «v52»);
                                                                               Con (SOME (Short «[]»)) []]];
                                                                         Var (Short «v60»)];
                                                                      App (Arith Add IntT)
                                                                        [Var (Short «v53»); Var (Short «v55»)]];
                                                                   Var (Short «v56»)])
                                                               (Con NONE
                                                                  [Var (Short «v53»);
                                                                   App Opapp
                                                                     [Var (Long «List» (Short «hd»)); Var (Short «v51»)]]))])];
                                                   Var (Short «v64»)])
                                               (Let (SOME «v49»)
                                                  (App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «clos_annotate_shift»);
                                                               Con (SOME (Short «::»))
                                                                 [Var (Short «v63»); Con (SOME (Short «[]»)) []]];
                                                            Var (Short «v79»)];
                                                         App (Arith Add IntT)
                                                           [Var (Short «v80»);
                                                            App Opapp
                                                              [Var (Long «List» (Short «length»)); Var (Short «v64»)]]];
                                                      Var (Short «v81»)])
                                                  (Con (SOME (Short «::»))
                                                     [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                                                        [Var (Short «v67»); Var (Short «v66»);
                                                         Con (SOME (Short «Some»)) [Var (Short «v57»)];
                                                         Var (Short «v50»);
                                                         App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v49»)]];
                                                      Con (SOME (Short «[]»)) []])))))))));
                          (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v71»; Pvar «v70»; Pvar «v69»],
                           Let (SOME «v68»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «clos_annotate_shift»); Var (Short «v69»)];
                                       Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v81»)])
                             (Con (SOME (Short «::»))
                                [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                   [Var (Short «v71»); Var (Short «v70»); Var (Short «v68»)];
                                 Con (SOME (Short «[]»)) []]))]);
                      (Pcon (SOME (Short «::»)) [Pvar «v75»; Pvar «v74»],
                       Let (SOME «v73»)
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [Var (Short «clos_annotate_shift»);
                                      Con (SOME (Short «::»)) [Var (Short «v77»); Con (SOME (Short «[]»)) []]];
                                   Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v81»)])
                         (Let (SOME «v72»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «clos_annotate_shift»);
                                         Con (SOME (Short «::»)) [Var (Short «v75»); Var (Short «v74»)]];
                                      Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v81»)])
                            (App ListAppend [Var (Short «v73»); Var (Short «v72»)])))])]))))] «clos_annotate_shift» -/
def clos_annotate_shift_v : v :=
  Recclosure (merge_env from_closProg_env_88 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_annotate_shift"), implode (lit "v78"),
        Fun (implode (lit "v79"))
          (Fun (implode (lit "v80"))
            (Fun (implode (lit "v81"))
              (Mat (Ident («namespace».Short (implode (lit "v78"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "[]")))) []),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                    Mat (Ident («namespace».Short (implode (lit "v76"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Mat (Ident («namespace».Short (implode (lit "v77"))))
                            [(Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v2"))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "clos_annotate_get_var"))),
                                                        Ident («namespace».Short (implode (lit "v79")))],
                                                    Ident («namespace».Short (implode (lit "v80")))],
                                                Ident («namespace».Short (implode (lit "v81")))],
                                            Ident («namespace».Short (implode (lit "v1")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "If_4")))))
                                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                                    Pvar (implode (lit "v6"))],
                                ast.Let (some (implode (lit "v5")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v8"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Ident («namespace».Short (implode (lit "v79")))],
                                          Ident («namespace».Short (implode (lit "v80")))],
                                      Ident («namespace».Short (implode (lit "v81")))])
                                  (ast.Let (some (implode (lit "v4")))
                                    (ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v7"))),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Ident («namespace».Short (implode (lit "v79")))],
                                            Ident («namespace».Short (implode (lit "v80")))],
                                        Ident («namespace».Short (implode (lit "v81")))])
                                    (ast.Let (some (implode (lit "v3")))
                                      (ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v6"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Ident («namespace».Short (implode (lit "v79")))],
                                              Ident («namespace».Short (implode (lit "v80")))],
                                          Ident («namespace».Short (implode (lit "v81")))])
                                      (Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "If_4")))))
                                            [Ident («namespace».Short (implode (lit "v9"))),
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  Ident («namespace».Short (implode (lit "v5")))],
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  Ident («namespace».Short (implode (lit "v4")))],
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  Ident («namespace».Short (implode (lit "v3")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []])))),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_3")))))
                                  [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                ast.Let (some (implode (lit "v11")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                  Ident («namespace».Short (implode (lit "v13")))],
                                              Ident («namespace».Short (implode (lit "v79")))],
                                          Ident («namespace».Short (implode (lit "v80")))],
                                      Ident («namespace».Short (implode (lit "v81")))])
                                  (ast.Let (some (implode (lit "v10")))
                                    (ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v12"))),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Ident («namespace».Short (implode (lit "v79")))],
                                            ast.App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v80"))),
                                                ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "length")))),
                                                    Ident («namespace».Short (implode (lit "v13")))]]],
                                        Ident («namespace».Short (implode (lit "v81")))])
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Let_3")))))
                                          [Ident («namespace».Short (implode (lit "v14"))),
                                            Ident («namespace».Short (implode (lit "v11"))),
                                            ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "hd")))),
                                                Ident («namespace».Short (implode (lit "v10")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]))),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Raise_4")))))
                                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                ast.Let (some (implode (lit "v15")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v16"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Ident («namespace».Short (implode (lit "v79")))],
                                          Ident («namespace».Short (implode (lit "v80")))],
                                      Ident («namespace».Short (implode (lit "v81")))])
                                  (Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Raise_4")))))
                                        [Ident («namespace».Short (implode (lit "v17"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "hd")))),
                                              Ident («namespace».Short (implode (lit "v15")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []])),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Handle_2")))))
                                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                ast.Let (some (implode (lit "v19")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v21"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Ident («namespace».Short (implode (lit "v79")))],
                                          Ident («namespace».Short (implode (lit "v80")))],
                                      Ident («namespace».Short (implode (lit "v81")))])
                                  (ast.Let (some (implode (lit "v18")))
                                    (ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v20"))),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Ident («namespace».Short (implode (lit "v79")))],
                                            ast.App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v80"))),
                                                Lit (IntLit (int_of_num 1))]],
                                        Ident («namespace».Short (implode (lit "v81")))])
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Handle_2")))))
                                          [Ident («namespace».Short (implode (lit "v22"))),
                                            ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "hd")))),
                                                Ident («namespace».Short (implode (lit "v19")))],
                                            ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "hd")))),
                                                Ident («namespace».Short (implode (lit "v18")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]))),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tick_4")))))
                                  [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                ast.Let (some (implode (lit "v23")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v24"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Ident («namespace».Short (implode (lit "v79")))],
                                          Ident («namespace».Short (implode (lit "v80")))],
                                      Ident («namespace».Short (implode (lit "v81")))])
                                  (Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Tick_4")))))
                                        [Ident («namespace».Short (implode (lit "v25"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "hd")))),
                                              Ident («namespace».Short (implode (lit "v23")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []])),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Call_4")))))
                                  [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                                    Pvar (implode (lit "v27"))],
                                ast.Let (some (implode (lit "v26")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                  Ident («namespace».Short (implode (lit "v27")))],
                                              Ident («namespace».Short (implode (lit "v79")))],
                                          Ident («namespace».Short (implode (lit "v80")))],
                                      Ident («namespace».Short (implode (lit "v81")))])
                                  (Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Call_4")))))
                                        [Ident («namespace».Short (implode (lit "v30"))),
                                          Ident («namespace».Short (implode (lit "v29"))),
                                          Ident («namespace».Short (implode (lit "v28"))),
                                          Ident («namespace».Short (implode (lit "v26")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []])),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "App_1")))))
                                  [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
                                    Pvar (implode (lit "v33"))],
                                ast.Let (some (implode (lit "v32")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v34"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Ident («namespace».Short (implode (lit "v79")))],
                                          Ident («namespace».Short (implode (lit "v80")))],
                                      Ident («namespace».Short (implode (lit "v81")))])
                                  (ast.Let (some (implode (lit "v31")))
                                    (ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                    Ident («namespace».Short (implode (lit "v33")))],
                                                Ident («namespace».Short (implode (lit "v79")))],
                                            Ident («namespace».Short (implode (lit "v80")))],
                                        Ident («namespace».Short (implode (lit "v81")))])
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "App_1")))))
                                          [Ident («namespace».Short (implode (lit "v36"))),
                                            Ident («namespace».Short (implode (lit "v35"))),
                                            ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "hd")))),
                                                Ident («namespace».Short (implode (lit "v32")))],
                                            Ident («namespace».Short (implode (lit "v31")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]))),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Fn")))))
                                  [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46")),
                                    Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                ast.Let (some (implode (lit "v43")))
                                  (ast.App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v79"))),
                                      Ident («namespace».Short (implode (lit "v80")))])
                                  (ast.Let (some (implode (lit "v41")))
                                    (Mat (Ident («namespace».Short (implode (lit "v46"))))
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Con (some («namespace».Short (implode (lit "[]")))) []),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v42"))],
                                          Ident («namespace».Short (implode (lit "v42"))))])
                                    (ast.Let (some (implode (lit "v39")))
                                      (ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "filter")))),
                                              Fun (implode (lit "v40"))
                                                (ast.App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v40"))),
                                                    Ident («namespace».Short (implode (lit "v43")))])],
                                          Ident («namespace».Short (implode (lit "v41")))])
                                      (ast.Let (some (implode (lit "v38")))
                                        (ast.App Opapp
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "map")))),
                                                ast.App Opapp
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "clos_annotate_get_var"))),
                                                            Ident («namespace».Short (implode (lit "v79")))],
                                                        Ident («namespace».Short (implode (lit "v80")))],
                                                    Ident («namespace».Short (implode (lit "v81")))]],
                                            Ident («namespace».Short (implode (lit "v39")))])
                                        (ast.Let (some (implode (lit "v37")))
                                          (ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v44"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                      Ident («namespace».Short (implode (lit "v43")))],
                                                  Ident («namespace».Short (implode (lit "v45")))],
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "clos_annotate_shifted_env"))),
                                                      Lit (IntLit (int_of_num 0))],
                                                  Ident («namespace».Short (implode (lit "v39")))]])
                                          (Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Fn")))))
                                                [Ident («namespace».Short (implode (lit "v48"))),
                                                  Ident («namespace».Short (implode (lit "v47"))),
                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Ident («namespace».Short (implode (lit "v38")))],
                                                  Ident («namespace».Short (implode (lit "v45"))),
                                                  ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "hd")))),
                                                      Ident («namespace».Short (implode (lit "v37")))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []])))))),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Letrec_1")))))
                                  [Pvar (implode (lit "v67")), Pvar (implode (lit "v66")), Pvar (implode (lit "v65")),
                                    Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                                ast.Let (some (implode (lit "v61")))
                                  (Mat (Ident («namespace».Short (implode (lit "v65"))))
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "[]")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v62"))],
                                        Ident («namespace».Short (implode (lit "v62"))))])
                                  (ast.Let (some (implode (lit "v60")))
                                    (ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v79"))),
                                        Ident («namespace».Short (implode (lit "v80")))])
                                    (ast.Let (some (implode (lit "v58")))
                                      (ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "filter")))),
                                              Fun (implode (lit "v59"))
                                                (ast.App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "v59"))),
                                                    Ident («namespace».Short (implode (lit "v60")))])],
                                          Ident («namespace».Short (implode (lit "v61")))])
                                      (ast.Let (some (implode (lit "v57")))
                                        (ast.App Opapp
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "map")))),
                                                ast.App Opapp
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "clos_annotate_get_var"))),
                                                            Ident («namespace».Short (implode (lit "v79")))],
                                                        Ident («namespace».Short (implode (lit "v80")))],
                                                    Ident («namespace».Short (implode (lit "v81")))]],
                                            Ident («namespace».Short (implode (lit "v58")))])
                                        (ast.Let (some (implode (lit "v56")))
                                          (ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_annotate_shifted_env"))),
                                                  Lit (IntLit (int_of_num 0))],
                                              Ident («namespace».Short (implode (lit "v58")))])
                                          (ast.Let (some (implode (lit "v55")))
                                            (ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "length")))),
                                                Ident («namespace».Short (implode (lit "v64")))])
                                            (ast.Let (some (implode (lit "v50")))
                                              (ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "map")))),
                                                      Fun (implode (lit "v54"))
                                                        (Mat (Ident («namespace».Short (implode (lit "v54"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v53")),
                                                                  Pvar (implode (lit "v52"))],
                                                              ast.Let (some (implode (lit "v51")))
                                                                (ast.App Opapp
                                                                  [ast.App Opapp
                                                                      [ast.App Opapp
                                                                          [ast.App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "clos_annotate_shift"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v52"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v60")))],
                                                                        ast.App (Arith ast.Add IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v53"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v55")))]],
                                                                    Ident («namespace».Short (implode (lit "v56")))])
                                                                (Con none
                                                                  [Ident («namespace».Short (implode (lit "v53"))),
                                                                    ast.App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "List"))
                                                                            («namespace».Short (implode (lit "hd")))),
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v51")))]]))])],
                                                  Ident («namespace».Short (implode (lit "v64")))])
                                              (ast.Let (some (implode (lit "v49")))
                                                (ast.App Opapp
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [ast.App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "clos_annotate_shift"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v63"))),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]],
                                                            Ident («namespace».Short (implode (lit "v79")))],
                                                        ast.App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v80"))),
                                                            ast.App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "length")))),
                                                                Ident («namespace».Short (implode (lit "v64")))]]],
                                                    Ident («namespace».Short (implode (lit "v81")))])
                                                (Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Letrec_1")))))
                                                      [Ident («namespace».Short (implode (lit "v67"))),
                                                        Ident («namespace».Short (implode (lit "v66"))),
                                                        Con (some («namespace».Short (implode (lit "Some"))))
                                                          [Ident («namespace».Short (implode (lit "v57")))],
                                                        Ident («namespace».Short (implode (lit "v50"))),
                                                        ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "hd")))),
                                                            Ident («namespace».Short (implode (lit "v49")))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]))))))))),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Pvar (implode (lit "v71")), Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                ast.Let (some (implode (lit "v68")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                                  Ident («namespace».Short (implode (lit "v69")))],
                                              Ident («namespace».Short (implode (lit "v79")))],
                                          Ident («namespace».Short (implode (lit "v80")))],
                                      Ident («namespace».Short (implode (lit "v81")))])
                                  (Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_2")))))
                                        [Ident («namespace».Short (implode (lit "v71"))),
                                          Ident («namespace».Short (implode (lit "v70"))),
                                          Ident («namespace».Short (implode (lit "v68")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                          ast.Let (some (implode (lit "v73")))
                            (ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v77"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Ident («namespace».Short (implode (lit "v79")))],
                                    Ident («namespace».Short (implode (lit "v80")))],
                                Ident («namespace».Short (implode (lit "v81")))])
                            (ast.Let (some (implode (lit "v72")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v75"))),
                                                  Ident («namespace».Short (implode (lit "v74")))]],
                                          Ident («namespace».Short (implode (lit "v79")))],
                                      Ident («namespace».Short (implode (lit "v80")))],
                                  Ident («namespace».Short (implode (lit "v81")))])
                              (ast.App ListAppend
                                [Ident («namespace».Short (implode (lit "v73"))),
                                  Ident («namespace».Short (implode (lit "v72")))])))])]))))]
    (implode (lit "clos_annotate_shift"))

/- HOL4: from_closProg_env_89 = write «clos_annotate_shift» clos_annotate_shift_v from_closProg_env_88 -/
def from_closProg_env_89 : sem_env v :=
  write (implode (lit "clos_annotate_shift")) clos_annotate_shift_v from_closProg_env_88

/- HOL4: db_vars_has_var_v =
  Recclosure (merge_env from_closProg_env_89 (merge_env from_bvlProg_env_167 init_env))
    [(«db_vars_has_var»,«v6»,
      Fun «v7»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Long «from_bvlProg» (Short «Empty»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «from_bvlProg» (Short «Var_1»))) [Pvar «v1»],
             App (Test Equal IntT) [Var (Short «v6»); Var (Short «v1»)]);
            (Pcon (SOME (Long «from_bvlProg» (Short «Shift_2»))) [Pvar «v3»; Pvar «v2»],
             App Opapp
               [App Opapp [Var (Short «db_vars_has_var»); App (Arith Add IntT) [Var (Short «v6»); Var (Short «v3»)]];
                Var (Short «v2»)]);
            (Pcon (SOME (Long «from_bvlProg» (Short «Union»))) [Pvar «v5»; Pvar «v4»],
             Log Orelse (App Opapp [App Opapp [Var (Short «db_vars_has_var»); Var (Short «v6»)]; Var (Short «v5»)])
               (App Opapp [App Opapp [Var (Short «db_vars_has_var»); Var (Short «v6»)]; Var (Short «v4»)]))]))]
    «db_vars_has_var» -/
def db_vars_has_var_v : v :=
  Recclosure (merge_env from_closProg_env_89 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "db_vars_has_var"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon (some («namespace».Long (implode (lit "from_bvlProg")) («namespace».Short (implode (lit "Empty")))))
                  [],
                ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "from_bvlProg")) («namespace».Short (implode (lit "Var_1")))))
                  [Pvar (implode (lit "v1"))],
                ast.App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v1")))]),
              (Pcon
                  (some («namespace».Long (implode (lit "from_bvlProg")) («namespace».Short (implode (lit "Shift_2")))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "db_vars_has_var"))),
                        ast.App (Arith ast.Add IntT)
                          [Ident («namespace».Short (implode (lit "v6"))),
                            Ident («namespace».Short (implode (lit "v3")))]],
                    Ident («namespace».Short (implode (lit "v2")))]),
              (Pcon (some («namespace».Long (implode (lit "from_bvlProg")) («namespace».Short (implode (lit "Union")))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Log Orelse
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "db_vars_has_var"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      Ident («namespace».Short (implode (lit "v5")))])
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "db_vars_has_var"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      Ident («namespace».Short (implode (lit "v4")))]))]))]
    (implode (lit "db_vars_has_var"))

/- HOL4: from_closProg_env_90 = write «db_vars_has_var» db_vars_has_var_v from_closProg_env_89 -/
def from_closProg_env_90 : sem_env v :=
  write (implode (lit "db_vars_has_var")) db_vars_has_var_v from_closProg_env_89

/- HOL4: clos_annotate_no_overlap_v =
  Recclosure (merge_env from_closProg_env_90 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_annotate_no_overlap»,«v2»,
      Fun «v1»
        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
           (If
              (App Opapp
                 [App Opapp [Var (Short «db_vars_has_var»); App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                  Var (Short «v1»)]) (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
              (App Opapp
                 [App Opapp
                    [Var (Short «clos_annotate_no_overlap»); App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                  Var (Short «v1»)]))))] «clos_annotate_no_overlap» -/
def clos_annotate_no_overlap_v : v :=
  Recclosure (merge_env from_closProg_env_90 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_annotate_no_overlap"), implode (lit "v2"),
        Fun (implode (lit "v1"))
          (ast.If
            (ast.App (Test ast.Equal IntT)
              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
            (ast.If
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "db_vars_has_var"))),
                      ast.App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))]],
                  Ident («namespace».Short (implode (lit "v1")))])
              (ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_annotate_no_overlap"))),
                      ast.App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))]],
                  Ident («namespace».Short (implode (lit "v1")))]))))]
    (implode (lit "clos_annotate_no_overlap"))

/- HOL4: from_closProg_env_91 = write «clos_annotate_no_overlap» clos_annotate_no_overlap_v from_closProg_env_90 -/
def from_closProg_env_91 : sem_env v :=
  write (implode (lit "clos_annotate_no_overlap")) clos_annotate_no_overlap_v from_closProg_env_90

/- HOL4: clos_annotate_const_0_v =
  Closure (merge_env from_closProg_env_91 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Con (SOME (Long «explorerProg» (Short «Op_2»)))
       [Var (Short «v1»);
        Con (SOME (Long «explorerProg» (Short «Intop»)))
          [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []]) -/
def clos_annotate_const_0_v : v :=
  Closure (merge_env from_closProg_env_91 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
      [Ident («namespace».Short (implode (lit "v1"))),
        Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
          [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
              [Lit (IntLit (int_of_num 0))]],
        Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: from_closProg_env_92 = write «clos_annotate_const_0» clos_annotate_const_0_v from_closProg_env_91 -/
def from_closProg_env_92 : sem_env v :=
  write (implode (lit "clos_annotate_const_0")) clos_annotate_const_0_v from_closProg_env_91

/- HOL4: clos_annotate_alt_free_v =
  Recclosure (merge_env from_closProg_env_92 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_annotate_alt_free»,«v105»,
      Mat (Var (Short «v105»))
        [(Pcon (SOME (Short «[]»)) [],
          Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Long «from_bvlProg» (Short «Empty»))) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v104»; Pvar «v103»],
          Mat (Var (Short «v103»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v104»))
                [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                  Con NONE
                    [Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)];
                        Con (SOME (Short «[]»)) []];
                     Con (SOME (Long «from_bvlProg» (Short «Var_1»))) [Var (Short «v1»)]]);
                 (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],
                  Let (SOME «v11»)
                    (App Opapp
                       [Var (Short «clos_annotate_alt_free»);
                        Con (SOME (Short «::»)) [Var (Short «v14»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v11»))
                       [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                         Let (SOME «v8»)
                           (App Opapp
                              [Var (Short «clos_annotate_alt_free»);
                               Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]])
                           (Mat (Var (Short «v8»))
                              [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                Let (SOME «v5»)
                                  (App Opapp
                                     [Var (Short «clos_annotate_alt_free»);
                                      Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]])
                                  (Mat (Var (Short «v5»))
                                     [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                       Con NONE
                                         [Con (SOME (Short «::»))
                                            [Con (SOME (Long «explorerProg» (Short «If_4»)))
                                               [Var (Short «v15»);
                                                App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v10»)];
                                                App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v7»)];
                                                App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v4»)]];
                                             Con (SOME (Short «[]»)) []];
                                          App Opapp
                                            [App Opapp
                                               [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v9»)];
                                             App Opapp
                                               [App Opapp
                                                  [Var (Long «from_bvlProg» (Short «db_vars_mk_union»));
                                                   Var (Short «v6»)]; Var (Short «v3»)]]])]))]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
                  Let (SOME «v22») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v24»)])
                    (Let (SOME «v21»)
                       (App Opapp
                          [Var (Short «clos_annotate_alt_free»);
                           Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]])
                       (Mat (Var (Short «v21»))
                          [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                            If
                              (Log Andalso
                                 (App Opapp
                                    [App Opapp [Var (Short «clos_annotate_no_overlap»); Var (Short «v22»)];
                                     Var (Short «v19»)])
                                 (App Opapp
                                    [App Opapp [Var (Long «List» (Short «all»)); Var (Short «closlang_pure»)];
                                     Var (Short «v24»)]))
                              (Con NONE
                                 [Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                                       [Var (Short «v25»);
                                        App Opapp
                                          [App Opapp
                                             [Var (Long «from_bvlProg» (Short «rich_list_replicate_4»));
                                              Var (Short «v22»)];
                                           App Opapp [Var (Short «clos_annotate_const_0»); Var (Short «v25»)]];
                                        App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v20»)]];
                                     Con (SOME (Short «[]»)) []];
                                  Con (SOME (Long «from_bvlProg» (Short «Shift_2»)))
                                    [Var (Short «v22»); Var (Short «v19»)]])
                              (Let (SOME «v18») (App Opapp [Var (Short «clos_annotate_alt_free»); Var (Short «v24»)])
                                 (Mat (Var (Short «v18»))
                                    [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                      Con NONE
                                        [Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                                              [Var (Short «v25»); Var (Short «v17»);
                                               App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v20»)]];
                                            Con (SOME (Short «[]»)) []];
                                         App Opapp
                                           [App Opapp
                                              [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v16»)];
                                            Con (SOME (Long «from_bvlProg» (Short «Shift_2»)))
                                              [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v24»)];
                                               Var (Short «v19»)]]])])))])));
                 (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v30»; Pvar «v29»],
                  Let (SOME «v28»)
                    (App Opapp
                       [Var (Short «clos_annotate_alt_free»);
                        Con (SOME (Short «::»)) [Var (Short «v29»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v28»))
                       [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                         Con NONE
                           [Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                                 [Var (Short «v30»); App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v27»)]];
                               Con (SOME (Short «[]»)) []]; Var (Short «v26»)])]));
                 (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v39»; Pvar «v38»; Pvar «v37»],
                  Let (SOME «v36»)
                    (App Opapp
                       [Var (Short «clos_annotate_alt_free»);
                        Con (SOME (Short «::»)) [Var (Short «v38»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v36»))
                       [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                         Let (SOME «v33»)
                           (App Opapp
                              [Var (Short «clos_annotate_alt_free»);
                               Con (SOME (Short «::»)) [Var (Short «v37»); Con (SOME (Short «[]»)) []]])
                           (Mat (Var (Short «v33»))
                              [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                                Con NONE
                                  [Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                                        [Var (Short «v39»);
                                         App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v35»)];
                                         App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v32»)]];
                                      Con (SOME (Short «[]»)) []];
                                   App Opapp
                                     [App Opapp
                                        [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v34»)];
                                      Con (SOME (Long «from_bvlProg» (Short «Shift_2»)))
                                        [Lit (IntLit 1); Var (Short «v31»)]]])]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v44»; Pvar «v43»],
                  Let (SOME «v42»)
                    (App Opapp
                       [Var (Short «clos_annotate_alt_free»);
                        Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v42»))
                       [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                         Con NONE
                           [Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Tick_4»)))
                                 [Var (Short «v44»); App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v41»)]];
                               Con (SOME (Short «[]»)) []]; Var (Short «v40»)])]));
                 (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v51»; Pvar «v50»; Pvar «v49»; Pvar «v48»],
                  Let (SOME «v47») (App Opapp [Var (Short «clos_annotate_alt_free»); Var (Short «v48»)])
                    (Mat (Var (Short «v47»))
                       [(Pcon NONE [Pvar «v46»; Pvar «v45»],
                         Con NONE
                           [Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Call_4»)))
                                 [Var (Short «v51»); Var (Short «v50»); Var (Short «v49»); Var (Short «v46»)];
                               Con (SOME (Short «[]»)) []]; Var (Short «v45»)])]));
                 (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v61»; Pvar «v60»; Pvar «v59»; Pvar «v58»],
                  Let (SOME «v57»)
                    (App Opapp
                       [Var (Short «clos_annotate_alt_free»);
                        Con (SOME (Short «::»)) [Var (Short «v59»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v57»))
                       [(Pcon NONE [Pvar «v56»; Pvar «v55»],
                         Let (SOME «v54») (App Opapp [Var (Short «clos_annotate_alt_free»); Var (Short «v58»)])
                           (Mat (Var (Short «v54»))
                              [(Pcon NONE [Pvar «v53»; Pvar «v52»],
                                Con NONE
                                  [Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «App_1»)))
                                        [Var (Short «v61»); Var (Short «v60»);
                                         App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v56»)];
                                         Var (Short «v53»)]; Con (SOME (Short «[]»)) []];
                                   App Opapp
                                     [App Opapp
                                        [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v55»)];
                                      Var (Short «v52»)]])]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                    [Pvar «v70»; Pvar «v69»; Pvar «v68»; Pvar «v67»; Pvar «v66»],
                  Let (SOME «v65»)
                    (App Opapp
                       [Var (Short «clos_annotate_alt_free»);
                        Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v65»))
                       [(Pcon NONE [Pvar «v64»; Pvar «v63»],
                         Let (SOME «v62»)
                           (Con (SOME (Long «from_bvlProg» (Short «Shift_2»))) [Var (Short «v67»); Var (Short «v63»)])
                           (Con NONE
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Fn»)))
                                    [Var (Short «v70»); Var (Short «v69»);
                                     Con (SOME (Short «Some»))
                                       [App Opapp [Var (Short «db_vars_vars_to_list»); Var (Short «v62»)]];
                                     Var (Short «v67»); App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v64»)]];
                                  Con (SOME (Short «[]»)) []]; Var (Short «v62»)]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                    [Pvar «v88»; Pvar «v87»; Pvar «v86»; Pvar «v85»; Pvar «v84»],
                  Let (SOME «v83») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v85»)])
                    (Let (SOME «v82»)
                       (App Opapp
                          [Var (Short «clos_annotate_alt_free»);
                           Con (SOME (Short «::»)) [Var (Short «v84»); Con (SOME (Short «[]»)) []]])
                       (Mat (Var (Short «v82»))
                          [(Pcon NONE [Pvar «v81»; Pvar «v80»],
                            Let (SOME «v73»)
                              (App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     Fun «v79»
                                       (Mat (Var (Short «v79»))
                                          [(Pcon NONE [Pvar «v78»; Pvar «v77»],
                                            Let (SOME «v76»)
                                              (App Opapp
                                                 [Var (Short «clos_annotate_alt_free»);
                                                  Con (SOME (Short «::»))
                                                    [Var (Short «v77»); Con (SOME (Short «[]»)) []]])
                                              (Mat (Var (Short «v76»))
                                                 [(Pcon NONE [Pvar «v75»; Pvar «v74»],
                                                   Con NONE
                                                     [Con NONE
                                                        [Var (Short «v78»);
                                                         App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v75»)]];
                                                      Con (SOME (Long «from_bvlProg» (Short «Shift_2»)))
                                                        [App (Arith Add IntT) [Var (Short «v78»); Var (Short «v83»)];
                                                         Var (Short «v74»)]])]))])]; Var (Short «v85»)])
                              (Let (SOME «v72»)
                                 (App Opapp
                                    [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v73»)])
                                 (Let (SOME «v71»)
                                    (App Opapp
                                       [Var (Short «db_vars_list_mk_union»);
                                        App Opapp
                                          [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                                           Var (Short «v73»)]])
                                    (Con NONE
                                       [Con (SOME (Short «::»))
                                          [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                                             [Var (Short «v88»); Var (Short «v87»);
                                              Con (SOME (Short «Some»))
                                                [App Opapp [Var (Short «db_vars_vars_to_list»); Var (Short «v71»)]];
                                              Var (Short «v72»);
                                              App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v81»)]];
                                           Con (SOME (Short «[]»)) []];
                                        App Opapp
                                          [App Opapp
                                             [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v71»)];
                                           Con (SOME (Long «from_bvlProg» (Short «Shift_2»)))
                                             [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v85»)];
                                              Var (Short «v80»)]]]))))])));
                 (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v94»; Pvar «v93»; Pvar «v92»],
                  Let (SOME «v91») (App Opapp [Var (Short «clos_annotate_alt_free»); Var (Short «v92»)])
                    (Mat (Var (Short «v91»))
                       [(Pcon NONE [Pvar «v90»; Pvar «v89»],
                         Con NONE
                           [Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                 [Var (Short «v94»); Var (Short «v93»); Var (Short «v90»)]; Con (SOME (Short «[]»)) []];
                            Var (Short «v89»)])]))]);
             (Pcon (SOME (Short «::»)) [Pvar «v102»; Pvar «v101»],
              Let (SOME «v100»)
                (App Opapp
                   [Var (Short «clos_annotate_alt_free»);
                    Con (SOME (Short «::»)) [Var (Short «v104»); Con (SOME (Short «[]»)) []]])
                (Mat (Var (Short «v100»))
                   [(Pcon NONE [Pvar «v99»; Pvar «v98»],
                     Let (SOME «v97»)
                       (App Opapp
                          [Var (Short «clos_annotate_alt_free»);
                           Con (SOME (Short «::»)) [Var (Short «v102»); Var (Short «v101»)]])
                       (Mat (Var (Short «v97»))
                          [(Pcon NONE [Pvar «v96»; Pvar «v95»],
                            Con NONE
                              [App ListAppend [Var (Short «v99»); Var (Short «v96»)];
                               App Opapp
                                 [App Opapp [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v98»)];
                                  Var (Short «v95»)]])]))]))])])] «clos_annotate_alt_free» -/
def clos_annotate_alt_free_v : v :=
  Recclosure (merge_env from_closProg_env_92 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_annotate_alt_free"), implode (lit "v105"),
        Mat (Ident («namespace».Short (implode (lit "v105"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con none
                [Con (some («namespace».Short (implode (lit "[]")))) [],
                  Con
                    (some («namespace».Long (implode (lit "from_bvlProg")) («namespace».Short (implode (lit "Empty")))))
                    []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v104")), Pvar (implode (lit "v103"))],
              Mat (Ident («namespace».Short (implode (lit "v103"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v104"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_3")))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_bvlProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Ident («namespace».Short (implode (lit "v1")))]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "If_4")))))
                            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                              Pvar (implode (lit "v12"))],
                          ast.Let (some (implode (lit "v11")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v14"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v11"))))
                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                  ast.Let (some (implode (lit "v8")))
                                    (ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v13"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Mat (Ident («namespace».Short (implode (lit "v8"))))
                                      [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                          ast.Let (some (implode (lit "v5")))
                                            (ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v12"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                                            (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "If_4")))))
                                                            [Ident («namespace».Short (implode (lit "v15"))),
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "hd")))),
                                                                  Ident («namespace».Short (implode (lit "v10")))],
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "hd")))),
                                                                  Ident («namespace».Short (implode (lit "v7")))],
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "hd")))),
                                                                  Ident («namespace».Short (implode (lit "v4")))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      ast.App Opapp
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_bvlProg"))
                                                                  («namespace».Short
                                                                    (implode (lit "db_vars_mk_union")))),
                                                              Ident («namespace».Short (implode (lit "v9")))],
                                                          ast.App Opapp
                                                            [ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_bvlProg"))
                                                                      («namespace».Short
                                                                        (implode (lit "db_vars_mk_union")))),
                                                                  Ident («namespace».Short (implode (lit "v6")))],
                                                              Ident
                                                                («namespace».Short (implode (lit "v3")))]]])]))]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_3")))))
                            [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                          ast.Let (some (implode (lit "v22")))
                            (ast.App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "length")))),
                                Ident («namespace».Short (implode (lit "v24")))])
                            (ast.Let (some (implode (lit "v21")))
                              (ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v23"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (Mat (Ident («namespace».Short (implode (lit "v21"))))
                                [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                    ast.If
                                      (Log Andalso
                                        (ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_annotate_no_overlap"))),
                                                Ident («namespace».Short (implode (lit "v22")))],
                                            Ident («namespace».Short (implode (lit "v19")))])
                                        (ast.App Opapp
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "all")))),
                                                Ident («namespace».Short (implode (lit "closlang_pure")))],
                                            Ident («namespace».Short (implode (lit "v24")))]))
                                      (Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Let_3")))))
                                                [Ident («namespace».Short (implode (lit "v25"))),
                                                  ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_bvlProg"))
                                                              («namespace».Short
                                                                (implode (lit "rich_list_replicate_4")))),
                                                          Ident («namespace».Short (implode (lit "v22")))],
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "clos_annotate_const_0"))),
                                                          Ident («namespace».Short (implode (lit "v25")))]],
                                                  ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "hd")))),
                                                      Ident («namespace».Short (implode (lit "v20")))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_bvlProg"))
                                                («namespace».Short (implode (lit "Shift_2")))))
                                            [Ident («namespace».Short (implode (lit "v22"))),
                                              Ident («namespace».Short (implode (lit "v19")))]])
                                      (ast.Let (some (implode (lit "v18")))
                                        (ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                            Ident («namespace».Short (implode (lit "v24")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v18"))))
                                          [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Let_3")))))
                                                        [Ident («namespace».Short (implode (lit "v25"))),
                                                          Ident («namespace».Short (implode (lit "v17"))),
                                                          ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "hd")))),
                                                              Ident («namespace».Short (implode (lit "v20")))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_bvlProg"))
                                                              («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                          Ident («namespace».Short (implode (lit "v16")))],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_bvlProg"))
                                                            («namespace».Short (implode (lit "Shift_2")))))
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "length")))),
                                                              Ident («namespace».Short (implode (lit "v24")))],
                                                          Ident («namespace».Short (implode (lit "v19")))]]])])))]))),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Raise_4")))))
                            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                          ast.Let (some (implode (lit "v28")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v29"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v28"))))
                              [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Raise_4")))))
                                            [Ident («namespace».Short (implode (lit "v30"))),
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  Ident («namespace».Short (implode (lit "v27")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Ident («namespace».Short (implode (lit "v26")))])])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Handle_2")))))
                            [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                          ast.Let (some (implode (lit "v36")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v38"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v36"))))
                              [(Pcon none [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                  ast.Let (some (implode (lit "v33")))
                                    (ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v37"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Mat (Ident («namespace».Short (implode (lit "v33"))))
                                      [(Pcon none [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Handle_2")))))
                                                    [Ident («namespace».Short (implode (lit "v39"))),
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v35")))],
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v32")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_bvlProg"))
                                                          («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                      Ident («namespace».Short (implode (lit "v34")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_bvlProg"))
                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                    [Lit (IntLit (int_of_num 1)),
                                                      Ident («namespace».Short (implode (lit "v31")))]]])]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tick_4")))))
                            [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                          ast.Let (some (implode (lit "v42")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v42"))))
                              [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Tick_4")))))
                                            [Ident («namespace».Short (implode (lit "v44"))),
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  Ident («namespace».Short (implode (lit "v41")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Ident («namespace».Short (implode (lit "v40")))])])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_4")))))
                            [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49")),
                              Pvar (implode (lit "v48"))],
                          ast.Let (some (implode (lit "v47")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                Ident («namespace».Short (implode (lit "v48")))])
                            (Mat (Ident («namespace».Short (implode (lit "v47"))))
                              [(Pcon none [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Call_4")))))
                                            [Ident («namespace».Short (implode (lit "v51"))),
                                              Ident («namespace».Short (implode (lit "v50"))),
                                              Ident («namespace».Short (implode (lit "v49"))),
                                              Ident («namespace».Short (implode (lit "v46")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Ident («namespace».Short (implode (lit "v45")))])])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "App_1")))))
                            [Pvar (implode (lit "v61")), Pvar (implode (lit "v60")), Pvar (implode (lit "v59")),
                              Pvar (implode (lit "v58"))],
                          ast.Let (some (implode (lit "v57")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v59"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v57"))))
                              [(Pcon none [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                                  ast.Let (some (implode (lit "v54")))
                                    (ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                        Ident («namespace».Short (implode (lit "v58")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v54"))))
                                      [(Pcon none [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "App_1")))))
                                                    [Ident («namespace».Short (implode (lit "v61"))),
                                                      Ident («namespace».Short (implode (lit "v60"))),
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v56")))],
                                                      Ident («namespace».Short (implode (lit "v53")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_bvlProg"))
                                                          («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                      Ident («namespace».Short (implode (lit "v55")))],
                                                  Ident («namespace».Short (implode (lit "v52")))]])]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Fn")))))
                            [Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68")),
                              Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                          ast.Let (some (implode (lit "v65")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v66"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v65"))))
                              [(Pcon none [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                                  ast.Let (some (implode (lit "v62")))
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "from_bvlProg"))
                                          («namespace».Short (implode (lit "Shift_2")))))
                                      [Ident («namespace».Short (implode (lit "v67"))),
                                        Ident («namespace».Short (implode (lit "v63")))])
                                    (Con none
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Fn")))))
                                              [Ident («namespace».Short (implode (lit "v70"))),
                                                Ident («namespace».Short (implode (lit "v69"))),
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "db_vars_vars_to_list"))),
                                                        Ident («namespace».Short (implode (lit "v62")))]],
                                                Ident («namespace».Short (implode (lit "v67"))),
                                                ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    Ident («namespace».Short (implode (lit "v64")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Ident («namespace».Short (implode (lit "v62")))]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Letrec_1")))))
                            [Pvar (implode (lit "v88")), Pvar (implode (lit "v87")), Pvar (implode (lit "v86")),
                              Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                          ast.Let (some (implode (lit "v83")))
                            (ast.App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "length")))),
                                Ident («namespace».Short (implode (lit "v85")))])
                            (ast.Let (some (implode (lit "v82")))
                              (ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v84"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (Mat (Ident («namespace».Short (implode (lit "v82"))))
                                [(Pcon none [Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                                    ast.Let (some (implode (lit "v73")))
                                      (ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Fun (implode (lit "v79"))
                                                (Mat (Ident («namespace».Short (implode (lit "v79"))))
                                                  [(Pcon none [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                                                      ast.Let (some (implode (lit "v76")))
                                                        (ast.App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "clos_annotate_alt_free"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v77"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]])
                                                        (Mat (Ident («namespace».Short (implode (lit "v76"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v75")),
                                                                  Pvar (implode (lit "v74"))],
                                                              Con none
                                                                [Con none
                                                                    [Ident («namespace».Short (implode (lit "v78"))),
                                                                      ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short (implode (lit "hd")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v75")))]],
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_bvlProg"))
                                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                                    [ast.App (Arith ast.Add IntT)
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v78"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v83")))],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v74")))]])]))])],
                                          Ident («namespace».Short (implode (lit "v85")))])
                                      (ast.Let (some (implode (lit "v72")))
                                        (ast.App Opapp
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "map")))),
                                                Ident («namespace».Short (implode (lit "fst")))],
                                            Ident («namespace».Short (implode (lit "v73")))])
                                        (ast.Let (some (implode (lit "v71")))
                                          (ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "db_vars_list_mk_union"))),
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "map")))),
                                                      Ident («namespace».Short (implode (lit "snd")))],
                                                  Ident («namespace».Short (implode (lit "v73")))]])
                                          (Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Letrec_1")))))
                                                    [Ident («namespace».Short (implode (lit "v88"))),
                                                      Ident («namespace».Short (implode (lit "v87"))),
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "db_vars_vars_to_list"))),
                                                              Ident («namespace».Short (implode (lit "v71")))]],
                                                      Ident («namespace».Short (implode (lit "v72"))),
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v81")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_bvlProg"))
                                                          («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                      Ident («namespace».Short (implode (lit "v71")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_bvlProg"))
                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "length")))),
                                                          Ident («namespace».Short (implode (lit "v85")))],
                                                      Ident («namespace».Short (implode (lit "v80")))]]]))))]))),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_2")))))
                            [Pvar (implode (lit "v94")), Pvar (implode (lit "v93")), Pvar (implode (lit "v92"))],
                          ast.Let (some (implode (lit "v91")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                Ident («namespace».Short (implode (lit "v92")))])
                            (Mat (Ident («namespace».Short (implode (lit "v91"))))
                              [(Pcon none [Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Op_2")))))
                                            [Ident («namespace».Short (implode (lit "v94"))),
                                              Ident («namespace».Short (implode (lit "v93"))),
                                              Ident («namespace».Short (implode (lit "v90")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Ident («namespace».Short (implode (lit "v89")))])]))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v102")), Pvar (implode (lit "v101"))],
                    ast.Let (some (implode (lit "v100")))
                      (ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v104"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                      (Mat (Ident («namespace».Short (implode (lit "v100"))))
                        [(Pcon none [Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                            ast.Let (some (implode (lit "v97")))
                              (ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v102"))),
                                      Ident («namespace».Short (implode (lit "v101")))]])
                              (Mat (Ident («namespace».Short (implode (lit "v97"))))
                                [(Pcon none [Pvar (implode (lit "v96")), Pvar (implode (lit "v95"))],
                                    Con none
                                      [ast.App ListAppend
                                          [Ident («namespace».Short (implode (lit "v99"))),
                                            Ident («namespace».Short (implode (lit "v96")))],
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_bvlProg"))
                                                    («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                Ident («namespace».Short (implode (lit "v98")))],
                                            Ident («namespace».Short (implode (lit "v95")))]])]))]))])])]
    (implode (lit "clos_annotate_alt_free"))

/- HOL4: from_closProg_env_93 = write «clos_annotate_alt_free» clos_annotate_alt_free_v from_closProg_env_92 -/
def from_closProg_env_93 : sem_env v :=
  write (implode (lit "clos_annotate_alt_free")) clos_annotate_alt_free_v from_closProg_env_92

/- HOL4: clos_annotate_annotate_v =
  Closure (merge_env from_closProg_env_93 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp
                [App Opapp
                   [Var (Short «clos_annotate_shift»);
                    App Opapp [Var (Short «fst»); App Opapp [Var (Short «clos_annotate_alt_free»); Var (Short «v2»)]]];
                 Lit (IntLit 0)]; Var (Short «v1»)]; Con (SOME (Short «Ln»)) []])) -/
def clos_annotate_annotate_v : v :=
  Closure (merge_env from_closProg_env_93 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (ast.App Opapp
        [ast.App Opapp
            [ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_annotate_shift"))),
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "fst"))),
                          ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_annotate_alt_free"))),
                              Ident («namespace».Short (implode (lit "v2")))]]],
                  Lit (IntLit (int_of_num 0))],
              Ident («namespace».Short (implode (lit "v1")))],
          Con (some («namespace».Short (implode (lit "Ln")))) []]))

/- HOL4: from_closProg_env_94 = write «clos_annotate_annotate» clos_annotate_annotate_v from_closProg_env_93 -/
def from_closProg_env_94 : sem_env v :=
  write (implode (lit "clos_annotate_annotate")) clos_annotate_annotate_v from_closProg_env_93

/- HOL4: clos_annotate_compile_v =
  Closure (merge_env from_closProg_env_94 (merge_env from_bvlProg_env_167 init_env)) «v8»
    (App Opapp
       [App Opapp
          [Var (Long «List» (Short «map»));
           Fun «v7»
             (Mat (Var (Short «v7»))
                [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                  Mat (Var (Short «v5»))
                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                      Mat (Var (Short «v3»))
                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                          Con NONE
                            [Var (Short «v6»);
                             Con NONE
                               [Var (Short «v4»);
                                Con NONE
                                  [App Opapp
                                     [Var (Long «List» (Short «hd»));
                                      App Opapp
                                        [App Opapp [Var (Short «clos_annotate_annotate»); Var (Short «v4»)];
                                         Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]];
                                   Var (Short «v1»)]]])])])])]; Var (Short «v8»)]) -/
def clos_annotate_compile_v : v :=
  Closure (merge_env from_closProg_env_94 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v8"))
    (ast.App Opapp
      [ast.App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
            Fun (implode (lit "v7"))
              (Mat (Ident («namespace».Short (implode (lit "v7"))))
                [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                    Mat (Ident («namespace».Short (implode (lit "v5"))))
                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                          Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v6"))),
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Con none
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "hd")))),
                                                ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "clos_annotate_annotate"))),
                                                        Ident («namespace».Short (implode (lit "v4")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v2"))),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Ident («namespace».Short (implode (lit "v1")))]]])])])])],
        Ident («namespace».Short (implode (lit "v8")))])

/- HOL4: from_closProg_env_95 = write «clos_annotate_compile» clos_annotate_compile_v from_closProg_env_94 -/
def from_closProg_env_95 : sem_env v :=
  write (implode (lit "clos_annotate_compile")) clos_annotate_compile_v from_closProg_env_94

/- HOL4: clos_annotate_compile_inc_v =
  Closure (merge_env from_closProg_env_95 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
         Con NONE
           [App Opapp [App Opapp [Var (Short «clos_annotate_annotate»); Lit (IntLit 0)]; Var (Short «v2»)];
            App Opapp [Var (Short «clos_annotate_compile»); Var (Short «v1»)]])]) -/
def clos_annotate_compile_inc_v : v :=
  Closure (merge_env from_closProg_env_95 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con none
            [ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_annotate_annotate"))), Lit (IntLit (int_of_num 0))],
                  Ident («namespace».Short (implode (lit "v2")))],
              ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_annotate_compile"))),
                  Ident («namespace».Short (implode (lit "v1")))]])])

/- HOL4: from_closProg_env_96 = write «clos_annotate_compile_inc» clos_annotate_compile_inc_v from_closProg_env_95 -/
def from_closProg_env_96 : sem_env v :=
  write (implode (lit "clos_annotate_compile_inc")) clos_annotate_compile_inc_v from_closProg_env_95

/- HOL4: clos_letop_compile_inc_1_v =
  Closure (merge_env from_closProg_env_96 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
         Con NONE [App Opapp [Var (Short «clos_letop_let_op»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []])]) -/
def clos_letop_compile_inc_1_v : v :=
  Closure (merge_env from_closProg_env_96 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con none
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_letop_let_op"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Con (some («namespace».Short (implode (lit "[]")))) []])])

/- HOL4: from_closProg_env_97 = write «clos_letop_compile_inc_1» clos_letop_compile_inc_1_v from_closProg_env_96 -/
def from_closProg_env_97 : sem_env v :=
  write (implode (lit "clos_letop_compile_inc_1")) clos_letop_compile_inc_1_v from_closProg_env_96

/- HOL4: clos_fvs_compile_inc_1_v =
  Closure (merge_env from_closProg_env_97 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
         Con NONE [App Opapp [Var (Short «clos_fvs_compile»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []])]) -/
def clos_fvs_compile_inc_1_v : v :=
  Closure (merge_env from_closProg_env_97 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con none
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_fvs_compile"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Con (some («namespace».Short (implode (lit "[]")))) []])])

/- HOL4: from_closProg_env_98 = write «clos_fvs_compile_inc_1» clos_fvs_compile_inc_1_v from_closProg_env_97 -/
def from_closProg_env_98 : sem_env v :=
  write (implode (lit "clos_fvs_compile_inc_1")) clos_fvs_compile_inc_1_v from_closProg_env_97

/- HOL4: clos_ticks_compile_inc_1_v =
  Closure (merge_env from_closProg_env_98 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
         Con NONE [App Opapp [Var (Short «clos_ticks_remove_ticks»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []])]) -/
def clos_ticks_compile_inc_1_v : v :=
  Closure (merge_env from_closProg_env_98 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con none
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_ticks_remove_ticks"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Con (some («namespace».Short (implode (lit "[]")))) []])])

/- HOL4: from_closProg_env_99 = write «clos_ticks_compile_inc_1» clos_ticks_compile_inc_1_v from_closProg_env_98 -/
def from_closProg_env_99 : sem_env v :=
  write (implode (lit "clos_ticks_compile_inc_1")) clos_ticks_compile_inc_1_v from_closProg_env_98

/- HOL4: clos_to_bvl_part_hash_v =
  Closure (merge_env from_closProg_env_99 (merge_env from_bvlProg_env_167 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «explorerProg» (Short «Con_1»))) [Pvar «v2»; Pvar «v1»],
         App (Arith (Mod RoundDown) IntT)
           [App (Arith Add IntT)
              [App (Arith Add IntT) [Lit (IntLit 18); App (Arith Mul IntT) [Lit (IntLit 5); Var (Short «v2»)]];
               App (Arith Mul IntT) [Lit (IntLit 7); App Opapp [Var (Long «List» (Short «sum»)); Var (Short «v1»)]]];
            Lit (IntLit 999983)]);
        (Pcon (SOME (Long «explorerProg» (Short «Int_1»))) [Pvar «v3»],
         App (Arith (Mod RoundDown) IntT)
           [Let (SOME «k») (Var (Short «v3»))
              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                 (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»))); Lit (IntLit 999983)]);
        (Pcon (SOME (Long «explorerProg» (Short «Str»))) [Pvar «v5»],
         App (Arith (Mod RoundDown) IntT)
           [App (Arith Add IntT)
              [App Strlen [Var (Short «v5»)];
               App (Arith Mul IntT)
                 [Lit (IntLit 3);
                  App Opapp
                    [Var (Long «List» (Short «sum»));
                     App Opapp
                       [App Opapp
                          [Var (Long «List» (Short «map»)); Fun «v4» (App (FromTo CharT IntT) [Var (Short «v4»)])];
                        App Explode [Var (Short «v5»)]]]]]; Lit (IntLit 999983)]);
        (Pcon (SOME (Long «explorerProg» (Short «W64»))) [Pvar «v6»],
         App (Arith (Mod RoundDown) IntT)
           [App (Arith Add IntT) [Lit (IntLit 17); App (FromTo (WordT W64) IntT) [Var (Short «v6»)]];
            Lit (IntLit 999983)])]) -/
def clos_to_bvl_part_hash_v : v :=
  Closure (merge_env from_closProg_env_99 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con_1")))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          ast.App (Arith (ast.Mod RoundDown) IntT)
            [ast.App (Arith ast.Add IntT)
                [ast.App (Arith ast.Add IntT)
                    [Lit (IntLit (int_of_num 18)),
                      ast.App (Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 5)), Ident («namespace».Short (implode (lit "v2")))]],
                  ast.App (Arith ast.Mul IntT)
                    [Lit (IntLit (int_of_num 7)),
                      ast.App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "sum")))),
                          Ident («namespace».Short (implode (lit "v1")))]]],
              Lit (IntLit (int_of_num 999983))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Int_1")))))
            [Pvar (implode (lit "v3"))],
          ast.App (Arith (ast.Mod RoundDown) IntT)
            [ast.Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v3"))))
                (ast.If
                  (ast.App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (ast.App (Arith ast.Sub IntT)
                    [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                  (Ident («namespace».Short (implode (lit "k"))))),
              Lit (IntLit (int_of_num 999983))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Str")))))
            [Pvar (implode (lit "v5"))],
          ast.App (Arith (ast.Mod RoundDown) IntT)
            [ast.App (Arith ast.Add IntT)
                [ast.App Strlen [Ident («namespace».Short (implode (lit "v5")))],
                  ast.App (Arith ast.Mul IntT)
                    [Lit (IntLit (int_of_num 3)),
                      ast.App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "sum")))),
                          ast.App Opapp
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  Fun (implode (lit "v4"))
                                    (ast.App (FromTo CharT IntT) [Ident («namespace».Short (implode (lit "v4")))])],
                              ast.App Explode [Ident («namespace».Short (implode (lit "v5")))]]]]],
              Lit (IntLit (int_of_num 999983))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "W64")))))
            [Pvar (implode (lit "v6"))],
          ast.App (Arith (ast.Mod RoundDown) IntT)
            [ast.App (Arith ast.Add IntT)
                [Lit (IntLit (int_of_num 17)),
                  ast.App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v6")))]],
              Lit (IntLit (int_of_num 999983))])])

/- HOL4: from_closProg_env_100 = write «clos_to_bvl_part_hash» clos_to_bvl_part_hash_v from_closProg_env_99 -/
def from_closProg_env_100 : sem_env v :=
  write (implode (lit "clos_to_bvl_part_hash")) clos_to_bvl_part_hash_v from_closProg_env_99

/- HOL4: clos_to_bvl_add_part_v =
  Closure (merge_env from_closProg_env_100 (merge_env from_bvlProg_env_167 init_env)) «v6»
    (Fun «v7»
       (Fun «v5»
          (Fun «v4»
             (Let (SOME «v3») (App Opapp [Var (Short «clos_to_bvl_part_hash»); Var (Short «v7»)])
                (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v3»)]; Var (Short «v5»)])
                   [(Pcon (SOME (Short «None»)) [],
                     Con NONE
                       [App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)];
                        Con NONE
                          [Var (Short «v6»);
                           Con NONE
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v3»)];
                                    Con (SOME (Short «::»))
                                      [Con NONE [Var (Short «v7»); Var (Short «v6»)]; Con (SOME (Short «[]»)) []]];
                                 Var (Short «v5»)]; Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v4»)]]]]);
                    (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                     Mat
                       (App Opapp [App Opapp [Var (Long «Alist» (Short «lookup»)); Var (Short «v2»)]; Var (Short «v7»)])
                       [(Pcon (SOME (Short «None»)) [],
                         Con NONE
                           [App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)];
                            Con NONE
                              [Var (Short «v6»);
                               Con NONE
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v3»)];
                                        Con (SOME (Short «::»))
                                          [Con NONE [Var (Short «v7»); Var (Short «v6»)]; Var (Short «v2»)]];
                                     Var (Short «v5»)]; Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v4»)]]]]);
                        (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                         Con NONE
                           [Var (Short «v6»);
                            Con NONE [Var (Short «v1»); Con NONE [Var (Short «v5»); Var (Short «v4»)]]])])]))))) -/
def clos_to_bvl_add_part_v : v :=
  Closure (merge_env from_closProg_env_100 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v4"))
          (ast.Let (some (implode (lit "v3")))
            (ast.App Opapp
              [Ident («namespace».Short (implode (lit "clos_to_bvl_part_hash"))),
                Ident («namespace».Short (implode (lit "v7")))])
            (Mat
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  Ident («namespace».Short (implode (lit "v5")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con none
                    [ast.App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 1))],
                      Con none
                        [Ident («namespace».Short (implode (lit "v6"))),
                          Con none
                            [ast.App Opapp
                                [ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Ident («namespace».Short (implode (lit "v6")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Ident («namespace».Short (implode (lit "v4")))]]]]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                  Mat
                    (ast.App Opapp
                      [ast.App Opapp
                          [Ident
                              («namespace».Long (implode (lit "Alist")) («namespace».Short (implode (lit "lookup")))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v7")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con none
                          [ast.App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 1))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v6"))),
                                Con none
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v3")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v7"))),
                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                Ident («namespace».Short (implode (lit "v2")))]],
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v7"))),
                                        Ident («namespace».Short (implode (lit "v4")))]]]]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v6"))),
                            Con none
                              [Ident («namespace».Short (implode (lit "v1"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Ident («namespace».Short (implode (lit "v4")))]]])])])))))

/- HOL4: from_closProg_env_101 = write «clos_to_bvl_add_part» clos_to_bvl_add_part_v from_closProg_env_100 -/
def from_closProg_env_101 : sem_env v :=
  write (implode (lit "clos_to_bvl_add_part")) clos_to_bvl_add_part_v from_closProg_env_100

/- HOL4: backend_common_clos_tag_shift_v =
  Closure (merge_env from_closProg_env_101 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 30)]) (Var (Short «v1»))
       (App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 2)])) -/
def backend_common_clos_tag_shift_v : v :=
  Closure (merge_env from_closProg_env_101 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (ast.If
      (ast.App (Test (Compare Lt) IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 30))])
      (Ident («namespace».Short (implode (lit "v1"))))
      (ast.App (Arith ast.Add IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))]))

/- HOL4: from_closProg_env_102 =
  write «backend_common_clos_tag_shift» backend_common_clos_tag_shift_v from_closProg_env_101 -/
def from_closProg_env_102 : sem_env v :=
  write (implode (lit "backend_common_clos_tag_shift")) backend_common_clos_tag_shift_v from_closProg_env_101

/- HOL4: clos_to_bvl_add_parts_list_v =
  Recclosure (merge_env from_closProg_env_102 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_to_bvl_add_parts»,«v13»,
      Fun «v14»
        (Fun «v15»
           (Fun «v16»
              (Mat (Var (Short «v13»))
                 [(Pcon (SOME (Long «explorerProg» (Short «Constcons»))) [Pvar «v9»; Pvar «v8»],
                   Let (SOME «v7»)
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «clos_to_bvl_add_parts_list»); Var (Short «v8»)];
                               Var (Short «v14»)]; Var (Short «v15»)]; Var (Short «v16»)])
                     (Mat (Var (Short «v7»))
                        [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                          Mat (Var (Short «v5»))
                            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                              Mat (Var (Short «v3»))
                                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                  App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «clos_to_bvl_add_part»); Var (Short «v6»)];
                                           Con (SOME (Long «explorerProg» (Short «Con_1»)))
                                             [App Opapp [Var (Short «backend_common_clos_tag_shift»); Var (Short «v9»)];
                                              Var (Short «v4»)]]; Var (Short «v2»)]; Var (Short «v1»)])])])]));
                  (Pcon (SOME (Long «explorerProg» (Short «Constint»))) [Pvar «v10»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_bvl_add_part»); Var (Short «v14»)];
                            Con (SOME (Long «explorerProg» (Short «Int_1»))) [Var (Short «v10»)]]; Var (Short «v15»)];
                      Var (Short «v16»)]);
                  (Pcon (SOME (Long «explorerProg» (Short «Conststr»))) [Pvar «v11»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_bvl_add_part»); Var (Short «v14»)];
                            Con (SOME (Long «explorerProg» (Short «Str»))) [Var (Short «v11»)]]; Var (Short «v15»)];
                      Var (Short «v16»)]);
                  (Pcon (SOME (Long «explorerProg» (Short «Constword64»))) [Pvar «v12»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_bvl_add_part»); Var (Short «v14»)];
                            Con (SOME (Long «explorerProg» (Short «W64»))) [Var (Short «v12»)]]; Var (Short «v15»)];
                      Var (Short «v16»)])]))));
     («clos_to_bvl_add_parts_list»,«v17»,
      Fun «v18»
        (Fun «v19»
           (Fun «v20»
              (Mat (Var (Short «v17»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con NONE
                     [Var (Short «v18»);
                      Con NONE [Con (SOME (Short «[]»)) []; Con NONE [Var (Short «v19»); Var (Short «v20»)]]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»],
                   Let (SOME «v14»)
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «clos_to_bvl_add_parts»); Var (Short «v16»)]; Var (Short «v18»)];
                            Var (Short «v19»)]; Var (Short «v20»)])
                     (Mat (Var (Short «v14»))
                        [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                          Mat (Var (Short «v12»))
                            [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                              Mat (Var (Short «v10»))
                                [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                  Let (SOME «v7»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «clos_to_bvl_add_parts_list»); Var (Short «v15»)];
                                              Var (Short «v13»)]; Var (Short «v9»)]; Var (Short «v8»)])
                                    (Mat (Var (Short «v7»))
                                       [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                         Mat (Var (Short «v5»))
                                           [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                             Mat (Var (Short «v3»))
                                               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                 Con NONE
                                                   [Var (Short «v6»);
                                                    Con NONE
                                                      [Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v4»)];
                                                       Con NONE [Var (Short «v2»); Var (Short «v1»)]]])])])]))])])]))]))))]
    «clos_to_bvl_add_parts_list» -/
def clos_to_bvl_add_parts_list_v : v :=
  Recclosure (merge_env from_closProg_env_102 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_to_bvl_add_parts"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Fun (implode (lit "v15"))
            (Fun (implode (lit "v16"))
              (Mat (Ident («namespace».Short (implode (lit "v13"))))
                [(Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Constcons")))))
                      [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                    ast.Let (some (implode (lit "v7")))
                      (ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_bvl_add_parts_list"))),
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v15")))],
                          Ident («namespace».Short (implode (lit "v16")))])
                      (Mat (Ident («namespace».Short (implode (lit "v7"))))
                        [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                            Mat (Ident («namespace».Short (implode (lit "v5"))))
                              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "clos_to_bvl_add_part"))),
                                                        Ident («namespace».Short (implode (lit "v6")))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Con_1")))))
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "backend_common_clos_tag_shift"))),
                                                            Ident («namespace».Short (implode (lit "v9")))],
                                                        Ident («namespace».Short (implode (lit "v4")))]],
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            Ident («namespace».Short (implode (lit "v1")))])])])])),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Constint")))))
                      [Pvar (implode (lit "v10"))],
                    ast.App Opapp
                      [ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_add_part"))),
                                    Ident («namespace».Short (implode (lit "v14")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Int_1")))))
                                  [Ident («namespace».Short (implode (lit "v10")))]],
                            Ident («namespace».Short (implode (lit "v15")))],
                        Ident («namespace».Short (implode (lit "v16")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Conststr")))))
                      [Pvar (implode (lit "v11"))],
                    ast.App Opapp
                      [ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_add_part"))),
                                    Ident («namespace».Short (implode (lit "v14")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Str")))))
                                  [Ident («namespace».Short (implode (lit "v11")))]],
                            Ident («namespace».Short (implode (lit "v15")))],
                        Ident («namespace».Short (implode (lit "v16")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Constword64")))))
                      [Pvar (implode (lit "v12"))],
                    ast.App Opapp
                      [ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_add_part"))),
                                    Ident («namespace».Short (implode (lit "v14")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "W64")))))
                                  [Ident («namespace».Short (implode (lit "v12")))]],
                            Ident («namespace».Short (implode (lit "v15")))],
                        Ident («namespace».Short (implode (lit "v16")))])])))),
      (implode (lit "clos_to_bvl_add_parts_list"), implode (lit "v17"),
        Fun (implode (lit "v18"))
          (Fun (implode (lit "v19"))
            (Fun (implode (lit "v20"))
              (Mat (Ident («namespace».Short (implode (lit "v17"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Ident («namespace».Short (implode (lit "v18"))),
                        Con none
                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                            Con none
                              [Ident («namespace».Short (implode (lit "v19"))),
                                Ident («namespace».Short (implode (lit "v20")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                    ast.Let (some (implode (lit "v14")))
                      (ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_bvl_add_parts"))),
                                      Ident («namespace».Short (implode (lit "v16")))],
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v20")))])
                      (Mat (Ident («namespace».Short (implode (lit "v14"))))
                        [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                            Mat (Ident («namespace».Short (implode (lit "v12"))))
                              [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                  Mat (Ident («namespace».Short (implode (lit "v10"))))
                                    [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                        ast.Let (some (implode (lit "v7")))
                                          (ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "clos_to_bvl_add_parts_list"))),
                                                          Ident («namespace».Short (implode (lit "v15")))],
                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                  Ident («namespace».Short (implode (lit "v9")))],
                                              Ident («namespace».Short (implode (lit "v8")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v7"))))
                                            [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                                Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v6"))),
                                                                Con none
                                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v11"))),
                                                                        Ident («namespace».Short (implode (lit "v4")))],
                                                                    Con none
                                                                      [Ident («namespace».Short (implode (lit "v2"))),
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "v1")))]]])])])]))])])]))]))))]
    (implode (lit "clos_to_bvl_add_parts_list"))

/- HOL4: clos_to_bvl_add_parts_v =
  Recclosure (merge_env from_closProg_env_102 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_to_bvl_add_parts»,«v13»,
      Fun «v14»
        (Fun «v15»
           (Fun «v16»
              (Mat (Var (Short «v13»))
                 [(Pcon (SOME (Long «explorerProg» (Short «Constcons»))) [Pvar «v9»; Pvar «v8»],
                   Let (SOME «v7»)
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «clos_to_bvl_add_parts_list»); Var (Short «v8»)];
                               Var (Short «v14»)]; Var (Short «v15»)]; Var (Short «v16»)])
                     (Mat (Var (Short «v7»))
                        [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                          Mat (Var (Short «v5»))
                            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                              Mat (Var (Short «v3»))
                                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                  App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «clos_to_bvl_add_part»); Var (Short «v6»)];
                                           Con (SOME (Long «explorerProg» (Short «Con_1»)))
                                             [App Opapp [Var (Short «backend_common_clos_tag_shift»); Var (Short «v9»)];
                                              Var (Short «v4»)]]; Var (Short «v2»)]; Var (Short «v1»)])])])]));
                  (Pcon (SOME (Long «explorerProg» (Short «Constint»))) [Pvar «v10»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_bvl_add_part»); Var (Short «v14»)];
                            Con (SOME (Long «explorerProg» (Short «Int_1»))) [Var (Short «v10»)]]; Var (Short «v15»)];
                      Var (Short «v16»)]);
                  (Pcon (SOME (Long «explorerProg» (Short «Conststr»))) [Pvar «v11»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_bvl_add_part»); Var (Short «v14»)];
                            Con (SOME (Long «explorerProg» (Short «Str»))) [Var (Short «v11»)]]; Var (Short «v15»)];
                      Var (Short «v16»)]);
                  (Pcon (SOME (Long «explorerProg» (Short «Constword64»))) [Pvar «v12»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «clos_to_bvl_add_part»); Var (Short «v14»)];
                            Con (SOME (Long «explorerProg» (Short «W64»))) [Var (Short «v12»)]]; Var (Short «v15»)];
                      Var (Short «v16»)])]))));
     («clos_to_bvl_add_parts_list»,«v17»,
      Fun «v18»
        (Fun «v19»
           (Fun «v20»
              (Mat (Var (Short «v17»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con NONE
                     [Var (Short «v18»);
                      Con NONE [Con (SOME (Short «[]»)) []; Con NONE [Var (Short «v19»); Var (Short «v20»)]]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»],
                   Let (SOME «v14»)
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «clos_to_bvl_add_parts»); Var (Short «v16»)]; Var (Short «v18»)];
                            Var (Short «v19»)]; Var (Short «v20»)])
                     (Mat (Var (Short «v14»))
                        [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                          Mat (Var (Short «v12»))
                            [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                              Mat (Var (Short «v10»))
                                [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                  Let (SOME «v7»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «clos_to_bvl_add_parts_list»); Var (Short «v15»)];
                                              Var (Short «v13»)]; Var (Short «v9»)]; Var (Short «v8»)])
                                    (Mat (Var (Short «v7»))
                                       [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                         Mat (Var (Short «v5»))
                                           [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                             Mat (Var (Short «v3»))
                                               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                 Con NONE
                                                   [Var (Short «v6»);
                                                    Con NONE
                                                      [Con (SOME (Short «::»)) [Var (Short «v11»); Var (Short «v4»)];
                                                       Con NONE [Var (Short «v2»); Var (Short «v1»)]]])])])]))])])]))]))))]
    «clos_to_bvl_add_parts» -/
def clos_to_bvl_add_parts_v : v :=
  Recclosure (merge_env from_closProg_env_102 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_to_bvl_add_parts"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Fun (implode (lit "v15"))
            (Fun (implode (lit "v16"))
              (Mat (Ident («namespace».Short (implode (lit "v13"))))
                [(Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Constcons")))))
                      [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                    ast.Let (some (implode (lit "v7")))
                      (ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_bvl_add_parts_list"))),
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v15")))],
                          Ident («namespace».Short (implode (lit "v16")))])
                      (Mat (Ident («namespace».Short (implode (lit "v7"))))
                        [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                            Mat (Ident («namespace».Short (implode (lit "v5"))))
                              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "clos_to_bvl_add_part"))),
                                                        Ident («namespace».Short (implode (lit "v6")))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Con_1")))))
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "backend_common_clos_tag_shift"))),
                                                            Ident («namespace».Short (implode (lit "v9")))],
                                                        Ident («namespace».Short (implode (lit "v4")))]],
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            Ident («namespace».Short (implode (lit "v1")))])])])])),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Constint")))))
                      [Pvar (implode (lit "v10"))],
                    ast.App Opapp
                      [ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_add_part"))),
                                    Ident («namespace».Short (implode (lit "v14")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Int_1")))))
                                  [Ident («namespace».Short (implode (lit "v10")))]],
                            Ident («namespace».Short (implode (lit "v15")))],
                        Ident («namespace».Short (implode (lit "v16")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Conststr")))))
                      [Pvar (implode (lit "v11"))],
                    ast.App Opapp
                      [ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_add_part"))),
                                    Ident («namespace».Short (implode (lit "v14")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Str")))))
                                  [Ident («namespace».Short (implode (lit "v11")))]],
                            Ident («namespace».Short (implode (lit "v15")))],
                        Ident («namespace».Short (implode (lit "v16")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Constword64")))))
                      [Pvar (implode (lit "v12"))],
                    ast.App Opapp
                      [ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_to_bvl_add_part"))),
                                    Ident («namespace».Short (implode (lit "v14")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "W64")))))
                                  [Ident («namespace».Short (implode (lit "v12")))]],
                            Ident («namespace».Short (implode (lit "v15")))],
                        Ident («namespace».Short (implode (lit "v16")))])])))),
      (implode (lit "clos_to_bvl_add_parts_list"), implode (lit "v17"),
        Fun (implode (lit "v18"))
          (Fun (implode (lit "v19"))
            (Fun (implode (lit "v20"))
              (Mat (Ident («namespace».Short (implode (lit "v17"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Ident («namespace».Short (implode (lit "v18"))),
                        Con none
                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                            Con none
                              [Ident («namespace».Short (implode (lit "v19"))),
                                Ident («namespace».Short (implode (lit "v20")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                    ast.Let (some (implode (lit "v14")))
                      (ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_to_bvl_add_parts"))),
                                      Ident («namespace».Short (implode (lit "v16")))],
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v20")))])
                      (Mat (Ident («namespace».Short (implode (lit "v14"))))
                        [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                            Mat (Ident («namespace».Short (implode (lit "v12"))))
                              [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                  Mat (Ident («namespace».Short (implode (lit "v10"))))
                                    [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                        ast.Let (some (implode (lit "v7")))
                                          (ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "clos_to_bvl_add_parts_list"))),
                                                          Ident («namespace».Short (implode (lit "v15")))],
                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                  Ident («namespace».Short (implode (lit "v9")))],
                                              Ident («namespace».Short (implode (lit "v8")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v7"))))
                                            [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                                Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v6"))),
                                                                Con none
                                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v11"))),
                                                                        Ident («namespace».Short (implode (lit "v4")))],
                                                                    Con none
                                                                      [Ident («namespace».Short (implode (lit "v2"))),
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "v1")))]]])])])]))])])]))]))))]
    (implode (lit "clos_to_bvl_add_parts"))

/- HOL4: from_closProg_env_103 =
  write «clos_to_bvl_add_parts» clos_to_bvl_add_parts_v
    (write «clos_to_bvl_add_parts_list» clos_to_bvl_add_parts_list_v from_closProg_env_102) -/
def from_closProg_env_103 : sem_env v :=
  write (implode (lit "clos_to_bvl_add_parts")) clos_to_bvl_add_parts_v
    (write (implode (lit "clos_to_bvl_add_parts_list")) clos_to_bvl_add_parts_list_v from_closProg_env_102)

/- HOL4: clos_to_bvl_compile_const_v =
  Closure (merge_env from_closProg_env_103 (merge_env from_bvlProg_env_167 init_env)) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Long «explorerProg» (Short «Constcons»))) [Pvar «v9»; Pvar «v8»],
         If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v8»)])
           (Con (SOME (Long «explorerProg» (Short «Blockop»)))
              [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                 [App Opapp [Var (Short «backend_common_clos_tag_shift»); Var (Short «v9»)]]])
           (Let (SOME «v7»)
              (App Opapp
                 [App Opapp
                    [App Opapp [App Opapp [Var (Short «clos_to_bvl_add_parts_list»); Var (Short «v8»)]; Lit (IntLit 0)];
                     Con (SOME (Short «Ln»)) []]; Con (SOME (Short «[]»)) []])
              (Mat (Var (Short «v7»))
                 [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                   Mat (Var (Short «v5»))
                     [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                       Mat (Var (Short «v3»))
                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                           Con (SOME (Long «explorerProg» (Short «Blockop»)))
                             [Con (SOME (Long «explorerProg» (Short «Build»)))
                                [App Opapp
                                   [Var (Long «List» (Short «rev»));
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Long «explorerProg» (Short «Con_1»)))
                                         [App Opapp [Var (Short «backend_common_clos_tag_shift»); Var (Short «v9»)];
                                          Var (Short «v4»)]; Var (Short «v1»)]]]])])])])));
        (Pcon (SOME (Long «explorerProg» (Short «Constint»))) [Pvar «v10»],
         Con (SOME (Long «explorerProg» (Short «Intop»)))
           [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Var (Short «v10»)]]);
        (Pcon (SOME (Long «explorerProg» (Short «Conststr»))) [Pvar «v11»],
         Con (SOME (Long «explorerProg» (Short «Blockop»)))
           [Con (SOME (Long «explorerProg» (Short «Build»)))
              [Con (SOME (Short «::»))
                 [Con (SOME (Long «explorerProg» (Short «Str»))) [Var (Short «v11»)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Long «explorerProg» (Short «Constword64»))) [Pvar «v12»],
         Con (SOME (Long «explorerProg» (Short «Blockop»)))
           [Con (SOME (Long «explorerProg» (Short «Build»)))
              [Con (SOME (Short «::»))
                 [Con (SOME (Long «explorerProg» (Short «W64»))) [Var (Short «v12»)]; Con (SOME (Short «[]»)) []]]])]) -/
def clos_to_bvl_compile_const_v : v :=
  Closure (merge_env from_closProg_env_103 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          ast.If
            (ast.App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                Ident («namespace».Short (implode (lit "v8")))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "backend_common_clos_tag_shift"))),
                        Ident («namespace».Short (implode (lit "v9")))]]])
            (ast.Let (some (implode (lit "v7")))
              (ast.App Opapp
                [ast.App Opapp
                    [ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_to_bvl_add_parts_list"))),
                              Ident («namespace».Short (implode (lit "v8")))],
                          Lit (IntLit (int_of_num 0))],
                      Con (some («namespace».Short (implode (lit "Ln")))) []],
                  Con (some («namespace».Short (implode (lit "[]")))) []])
              (Mat (Ident («namespace».Short (implode (lit "v7"))))
                [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                    Mat (Ident («namespace».Short (implode (lit "v5"))))
                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                          Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Blockop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Build")))))
                                      [ast.App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "rev")))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Con_1")))))
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "backend_common_clos_tag_shift"))),
                                                        Ident («namespace».Short (implode (lit "v9")))],
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                Ident («namespace».Short (implode (lit "v1")))]]]])])])]))),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constint")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                [Ident («namespace».Short (implode (lit "v10")))]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Conststr")))))
            [Pvar (implode (lit "v11"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Build")))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Str")))))
                        [Ident («namespace».Short (implode (lit "v11")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constword64")))))
            [Pvar (implode (lit "v12"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Build")))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "W64")))))
                        [Ident («namespace».Short (implode (lit "v12")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])])

/- HOL4: from_closProg_env_104 = write «clos_to_bvl_compile_const» clos_to_bvl_compile_const_v from_closProg_env_103 -/
def from_closProg_env_104 : sem_env v :=
  write (implode (lit "clos_to_bvl_compile_const")) clos_to_bvl_compile_const_v from_closProg_env_103

/- HOL4: NUM num_added_globals clos_to_bvl_num_added_globals_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_closProg_env_104 (merge_env from_bvlProg_env_167 init_env))
      (Lit (IntLit 1)) (build_state (refs ++ refs') po') clos_to_bvl_num_added_globals_v ∧
    (no_change_refs (Lit (IntLit 1)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def clos_to_bvl_num_added_globals_v : v := (HOL.Aux.specPick fun x => NUM num_added_globals x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_closProg_env_104 (merge_env from_bvlProg_env_167 init_env))
          (Lit (IntLit (int_of_num 1))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 1))) → refs' = [])).val

/- HOL4: from_closProg_env_105 =
  write «clos_to_bvl_num_added_globals» clos_to_bvl_num_added_globals_v from_closProg_env_104 -/
def from_closProg_env_105 : sem_env v :=
  write (implode (lit "clos_to_bvl_num_added_globals")) clos_to_bvl_num_added_globals_v from_closProg_env_104

/- HOL4: clos_to_bvl_compile_op_v =
  Closure (merge_env from_closProg_env_105 (merge_env from_bvlProg_env_167 init_env)) «v40»
    (Mat (Var (Short «v40»))
       [(Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v3»]],
         Con (SOME (Long «explorerProg» (Short «Blockop»)))
           [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
              [App Opapp [Var (Short «backend_common_clos_tag_shift»); Var (Short «v3»)]]]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Consextend»))) [Pvar «v6»]],
         Con (SOME (Long «explorerProg» (Short «Blockop»)))
           [Con (SOME (Long «explorerProg» (Short «Consextend»)))
              [App Opapp [Var (Short «backend_common_clos_tag_shift»); Var (Short «v6»)]]]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Tageq»))) [Pvar «v9»]],
         Con (SOME (Long «explorerProg» (Short «Blockop»)))
           [Con (SOME (Long «explorerProg» (Short «Tageq»)))
              [App Opapp [Var (Short «backend_common_clos_tag_shift»); Var (Short «v9»)]]]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Tagleneq_1»))) [Pvar «v17»; Pvar «v16»]],
         Con (SOME (Long «explorerProg» (Short «Blockop»)))
           [Con (SOME (Long «explorerProg» (Short «Tagleneq_1»)))
              [App Opapp [Var (Short «backend_common_clos_tag_shift»); Var (Short «v17»)]; Var (Short «v16»)]]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Fromlist»))) [Pvar «v21»]],
         Con (SOME (Long «explorerProg» (Short «Blockop»)))
           [Con (SOME (Long «explorerProg» (Short «Fromlist»)))
              [App Opapp [Var (Short «backend_common_clos_tag_shift»); Var (Short «v21»)]]]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Lengthbytevec»))) []],
         Con (SOME (Long «explorerProg» (Short «Memop»))) [Con (SOME (Long «explorerProg» (Short «Lengthbyte»))) []]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pcon (SOME (Long «explorerProg» (Short «Derefbytevec»))) []],
         Con (SOME (Long «explorerProg» (Short «Memop»))) [Con (SOME (Long «explorerProg» (Short «Derefbyte»))) []]);
        (Pcon (SOME (Long «explorerProg» (Short «Globop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Setglobal»))) [Pvar «v30»]],
         Con (SOME (Long «explorerProg» (Short «Globop»)))
           [Con (SOME (Long «explorerProg» (Short «Setglobal»)))
              [App (Arith Add IntT) [Var (Short «v30»); Var (Short «clos_to_bvl_num_added_globals»)]]]);
        (Pcon (SOME (Long «explorerProg» (Short «Globop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Global»))) [Pvar «v33»]],
         Con (SOME (Long «explorerProg» (Short «Globop»)))
           [Con (SOME (Long «explorerProg» (Short «Global»)))
              [App (Arith Add IntT) [Var (Short «v33»); Var (Short «clos_to_bvl_num_added_globals»)]]]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Constant»))) [Pvar «v36»]],
         App Opapp [Var (Short «clos_to_bvl_compile_const»); Var (Short «v36»)]); (Pvar «v39»,Var (Short «v39»))]) -/
def clos_to_bvl_compile_op_v : v :=
  Closure (merge_env from_closProg_env_105 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v40"))
    (Mat (Ident («namespace».Short (implode (lit "v40"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                [Pvar (implode (lit "v3"))]],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "backend_common_clos_tag_shift"))),
                      Ident («namespace».Short (implode (lit "v3")))]]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Consextend")))))
                [Pvar (implode (lit "v6"))]],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Con
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Consextend")))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "backend_common_clos_tag_shift"))),
                      Ident («namespace».Short (implode (lit "v6")))]]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tageq")))))
                [Pvar (implode (lit "v9"))]],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tageq")))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "backend_common_clos_tag_shift"))),
                      Ident («namespace».Short (implode (lit "v9")))]]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tagleneq_1")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))]],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Con
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tagleneq_1")))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "backend_common_clos_tag_shift"))),
                      Ident («namespace».Short (implode (lit "v17")))],
                  Ident («namespace».Short (implode (lit "v16")))]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fromlist")))))
                [Pvar (implode (lit "v21"))]],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fromlist")))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "backend_common_clos_tag_shift"))),
                      Ident («namespace».Short (implode (lit "v21")))]]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lengthbytevec")))))
                []],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Con
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lengthbyte")))))
                []]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Derefbytevec")))))
                []],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Derefbyte")))))
                []]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Setglobal")))))
                [Pvar (implode (lit "v30"))]],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
            [Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Setglobal")))))
                [ast.App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v30"))),
                      Ident («namespace».Short (implode (lit "clos_to_bvl_num_added_globals")))]]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Global")))))
                [Pvar (implode (lit "v33"))]],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Global")))))
                [ast.App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v33"))),
                      Ident («namespace».Short (implode (lit "clos_to_bvl_num_added_globals")))]]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constant")))))
                [Pvar (implode (lit "v36"))]],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "clos_to_bvl_compile_const"))),
              Ident («namespace».Short (implode (lit "v36")))]),
        (Pvar (implode (lit "v39")), Ident («namespace».Short (implode (lit "v39"))))])

/- HOL4: from_closProg_env_106 = write «clos_to_bvl_compile_op» clos_to_bvl_compile_op_v from_closProg_env_105 -/
def from_closProg_env_106 : sem_env v :=
  write (implode (lit "clos_to_bvl_compile_op")) clos_to_bvl_compile_op_v from_closProg_env_105

/- HOL4: bvl_jump_jumplist_v =
  Recclosure (merge_env from_closProg_env_106 (merge_env from_bvlProg_env_167 init_env))
    [(«bvl_jump_jumplist»,«v6»,
      Fun «v7»
        (Let (SOME «v5») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v7»)])
           (If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 0)])
              (Con (SOME (Long «explorerProg» (Short «Op»)))
                 [Con (SOME (Long «explorerProg» (Short «Intop»)))
                    [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []])
              (If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 1)])
                 (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v7»)])
                 (Let (SOME «v4») (App (Arith (Div RoundDown) IntT) [Var (Short «v5»); Lit (IntLit 2)])
                    (Let (SOME «v3»)
                       (App Opapp [App Opapp [Var (Long «List» (Short «take»)); Var (Short «v7»)]; Var (Short «v4»)])
                       (Let (SOME «v2»)
                          (App Opapp [App Opapp [Var (Long «List» (Short «drop»)); Var (Short «v7»)]; Var (Short «v4»)])
                          (Let (SOME «v1»)
                             (If
                                (Log Andalso
                                   (App (Test (Compare Lt) IntT)
                                      [App (Arith Add IntT) [Var (Short «v6»); Var (Short «v5»)]; Lit (IntLit 1000000)])
                                   (App (Test (Compare Lt) IntT)
                                      [App (Arith Add IntT) [Var (Short «v6»); Var (Short «v4»)]; Lit (IntLit 1000000)]))
                                (Con (SOME (Long «explorerProg» (Short «Op»)))
                                   [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                      [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                                         [Con (SOME (Long «explorerProg» (Short «Smallless»))) []]];
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Long «explorerProg» (Short «Op»)))
                                         [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                            [Con (SOME (Long «explorerProg» (Short «Const_2»)))
                                               [App (Arith Add IntT) [Var (Short «v6»); Var (Short «v4»)]]];
                                          Con (SOME (Short «[]»)) []];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                                          Con (SOME (Short «[]»)) []]]])
                                (Con (SOME (Long «explorerProg» (Short «Op»)))
                                   [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                      [Con (SOME (Long «explorerProg» (Short «Less_2»))) []];
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Long «explorerProg» (Short «Op»)))
                                         [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                            [Con (SOME (Long «explorerProg» (Short «Const_2»)))
                                               [App (Arith Add IntT) [Var (Short «v6»); Var (Short «v4»)]]];
                                          Con (SOME (Short «[]»)) []];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)];
                                          Con (SOME (Short «[]»)) []]]]))
                             (Con (SOME (Long «explorerProg» (Short «If_2»)))
                                [Var (Short «v1»);
                                 App Opapp
                                   [App Opapp [Var (Short «bvl_jump_jumplist»); Var (Short «v6»)]; Var (Short «v3»)];
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «bvl_jump_jumplist»);
                                       App (Arith Add IntT) [Var (Short «v6»); Var (Short «v4»)]]; Var (Short «v2»)]])))))))))]
    «bvl_jump_jumplist» -/
def bvl_jump_jumplist_v : v :=
  Recclosure (merge_env from_closProg_env_106 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "bvl_jump_jumplist"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (ast.Let (some (implode (lit "v5")))
            (ast.App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                Ident («namespace».Short (implode (lit "v7")))])
            (ast.If
              (ast.App (Test ast.Equal IntT)
                [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 0))])
              (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Const_2")))))
                        [Lit (IntLit (int_of_num 0))]],
                  Con (some («namespace».Short (implode (lit "[]")))) []])
              (ast.If
                (ast.App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 1))])
                (ast.App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                    Ident («namespace».Short (implode (lit "v7")))])
                (ast.Let (some (implode (lit "v4")))
                  (ast.App (Arith (ast.Div RoundDown) IntT)
                    [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 2))])
                  (ast.Let (some (implode (lit "v3")))
                    (ast.App Opapp
                      [ast.App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "take")))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v4")))])
                    (ast.Let (some (implode (lit "v2")))
                      (ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "drop")))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Ident («namespace».Short (implode (lit "v4")))])
                      (ast.Let (some (implode (lit "v1")))
                        (ast.If
                          (Log Andalso
                            (ast.App (Test (Compare Lt) IntT)
                              [ast.App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v6"))),
                                    Ident («namespace».Short (implode (lit "v5")))],
                                Lit (IntLit (int_of_num 1000000))])
                            (ast.App (Test (Compare Lt) IntT)
                              [ast.App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v6"))),
                                    Ident («namespace».Short (implode (lit "v4")))],
                                Lit (IntLit (int_of_num 1000000))]))
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Intop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Smallnum")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Smallless")))))
                                        []]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Intop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Const_2")))))
                                            [ast.App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v6"))),
                                                  Ident («namespace».Short (implode (lit "v4")))]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Intop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Less_2")))))
                                    []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Intop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Const_2")))))
                                            [ast.App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v6"))),
                                                  Ident («namespace».Short (implode (lit "v4")))]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]))
                        (Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_2")))))
                          [Ident («namespace».Short (implode (lit "v1"))),
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "bvl_jump_jumplist"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v3")))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "bvl_jump_jumplist"))),
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v6"))),
                                        Ident («namespace».Short (implode (lit "v4")))]],
                                Ident («namespace».Short (implode (lit "v2")))]])))))))))]
    (implode (lit "bvl_jump_jumplist"))

/- HOL4: from_closProg_env_107 = write «bvl_jump_jumplist» bvl_jump_jumplist_v from_closProg_env_106 -/
def from_closProg_env_107 : sem_env v :=
  write (implode (lit "bvl_jump_jumplist")) bvl_jump_jumplist_v from_closProg_env_106

/- HOL4: clos_to_bvl_generic_app_fn_location_v =
  Closure (merge_env from_closProg_env_107 (merge_env from_bvlProg_env_167 init_env)) «v1» (Var (Short «v1»)) -/
def clos_to_bvl_generic_app_fn_location_v : v :=
  Closure (merge_env from_closProg_env_107 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Ident («namespace».Short (implode (lit "v1"))))

/- HOL4: from_closProg_env_108 =
  write «clos_to_bvl_generic_app_fn_location» clos_to_bvl_generic_app_fn_location_v from_closProg_env_107 -/
def from_closProg_env_108 : sem_env v :=
  write (implode (lit "clos_to_bvl_generic_app_fn_location")) clos_to_bvl_generic_app_fn_location_v
    from_closProg_env_107

/- HOL4: clos_to_bvl_mk_cl_call_v =
  Closure (merge_env from_closProg_env_108 (merge_env from_bvlProg_env_167 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Long «explorerProg» (Short «If_2»)))
          [Con (SOME (Long «explorerProg» (Short «Op»)))
             [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                [Con (SOME (Long «explorerProg» (Short «Equalconst»)))
                   [Con (SOME (Long «explorerProg» (Short «Int_1»)))
                      [Let (SOME «k»)
                         (App (Arith Sub IntT)
                            [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v1»)]; Lit (IntLit 1)])
                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                            (Var (Short «k»)))]]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op»)))
                   [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                      [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 1)]];
                    Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]];
           Con (SOME (Long «explorerProg» (Short «Call_2»)))
             [Let (SOME «k»)
                (App (Arith Sub IntT) [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v1»)]; Lit (IntLit 1)])
                (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»)));
              Con (SOME (Short «None»)) [];
              App ListAppend
                [App ListAppend
                   [Var (Short «v1»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op»)))
                      [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Elemat»))) [Lit (IntLit 0)]];
                       Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]];
                    Con (SOME (Short «[]»)) []]]];
           Con (SOME (Long «explorerProg» (Short «Call_2»)))
             [Lit (IntLit 0);
              Con (SOME (Short «Some»))
                [App Opapp
                   [Var (Short «clos_to_bvl_generic_app_fn_location»);
                    Let (SOME «k»)
                      (App (Arith Sub IntT)
                         [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v1»)]; Lit (IntLit 1)])
                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                         (Var (Short «k»)))]];
              App ListAppend [Var (Short «v1»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]])) -/
def clos_to_bvl_mk_cl_call_v : v :=
  Closure (merge_env from_closProg_env_108 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
        [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Equalconst")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Int_1")))))
                        [ast.Let (some (implode (lit "k")))
                            (ast.App (Arith ast.Sub IntT)
                              [ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "length")))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Lit (IntLit (int_of_num 1))])
                            (ast.If
                              (ast.App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Elemat")))))
                            [Lit (IntLit (int_of_num 1))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
            [ast.Let (some (implode (lit "k")))
                (ast.App (Arith ast.Sub IntT)
                  [ast.App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Lit (IntLit (int_of_num 1))])
                (ast.If
                  (ast.App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
              Con (some («namespace».Short (implode (lit "None")))) [],
              ast.App ListAppend
                [ast.App ListAppend
                    [Ident («namespace».Short (implode (lit "v1"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Elemat")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
            [Lit (IntLit (int_of_num 0)),
              Con (some («namespace».Short (implode (lit "Some"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_to_bvl_generic_app_fn_location"))),
                      ast.Let (some (implode (lit "k")))
                        (ast.App (Arith ast.Sub IntT)
                          [ast.App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "length")))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Lit (IntLit (int_of_num 1))])
                        (ast.If
                          (ast.App (Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]],
              ast.App ListAppend
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: from_closProg_env_109 = write «clos_to_bvl_mk_cl_call» clos_to_bvl_mk_cl_call_v from_closProg_env_108 -/
def from_closProg_env_109 : sem_env v :=
  write (implode (lit "clos_to_bvl_mk_cl_call")) clos_to_bvl_mk_cl_call_v from_closProg_env_108

/- HOL4: clos_to_bvl_mk_const_v =
  Closure (merge_env from_closProg_env_109 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Con (SOME (Long «explorerProg» (Short «Op»)))
       [Con (SOME (Long «explorerProg» (Short «Intop»)))
          [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Var (Short «v1»)]]; Con (SOME (Short «[]»)) []]) -/
def clos_to_bvl_mk_const_v : v :=
  Closure (merge_env from_closProg_env_109 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
      [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
          [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
              [Ident («namespace».Short (implode (lit "v1")))]],
        Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: from_closProg_env_110 = write «clos_to_bvl_mk_const» clos_to_bvl_mk_const_v from_closProg_env_109 -/
def from_closProg_env_110 : sem_env v :=
  write (implode (lit "clos_to_bvl_mk_const")) clos_to_bvl_mk_const_v from_closProg_env_109

/- HOL4: bvl_jump_jump_v =
  Closure (merge_env from_closProg_env_110 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Long «explorerProg» (Short «Let_1»)))
          [Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []];
           App Opapp [App Opapp [Var (Short «bvl_jump_jumplist»); Lit (IntLit 0)]; Var (Short «v2»)]])) -/
def bvl_jump_jump_v : v :=
  Closure (merge_env from_closProg_env_110 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
        [Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v1"))), Con (some («namespace».Short (implode (lit "[]")))) []],
          ast.App Opapp
            [ast.App Opapp [Ident («namespace».Short (implode (lit "bvl_jump_jumplist"))), Lit (IntLit (int_of_num 0))],
              Ident («namespace».Short (implode (lit "v2")))]]))

/- HOL4: from_closProg_env_111 = write «bvl_jump_jump» bvl_jump_jump_v from_closProg_env_110 -/
def from_closProg_env_111 : sem_env v :=
  write (implode (lit "bvl_jump_jump")) bvl_jump_jump_v from_closProg_env_110

/- HOL4: NUM closure_tag backend_common_closure_tag_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_closProg_env_111 (merge_env from_bvlProg_env_167 init_env))
      (Lit (IntLit 30)) (build_state (refs ++ refs') po') backend_common_closure_tag_v ∧
    (no_change_refs (Lit (IntLit 30)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_closure_tag_v : v := (HOL.Aux.specPick fun x => NUM closure_tag x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_closProg_env_111 (merge_env from_bvlProg_env_167 init_env))
          (Lit (IntLit (int_of_num 30))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 30))) → refs' = [])).val

/- HOL4: from_closProg_env_112 = write «backend_common_closure_tag» backend_common_closure_tag_v from_closProg_env_111 -/
def from_closProg_env_112 : sem_env v :=
  write (implode (lit "backend_common_closure_tag")) backend_common_closure_tag_v from_closProg_env_111

/- HOL4: NUM partial_app_tag backend_common_partial_app_tag_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_closProg_env_112 (merge_env from_bvlProg_env_167 init_env))
      (Lit (IntLit 31)) (build_state (refs ++ refs') po') backend_common_partial_app_tag_v ∧
    (no_change_refs (Lit (IntLit 31)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_partial_app_tag_v : v := (HOL.Aux.specPick fun x => NUM partial_app_tag x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_closProg_env_112 (merge_env from_bvlProg_env_167 init_env))
          (Lit (IntLit (int_of_num 31))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 31))) → refs' = [])).val

/- HOL4: from_closProg_env_113 =
  write «backend_common_partial_app_tag» backend_common_partial_app_tag_v from_closProg_env_112 -/
def from_closProg_env_113 : sem_env v :=
  write (implode (lit "backend_common_partial_app_tag")) backend_common_partial_app_tag_v from_closProg_env_112

/- HOL4: clos_to_bvl_mk_el_v =
  Closure (merge_env from_closProg_env_113 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Long «explorerProg» (Short «Op»)))
          [Con (SOME (Long «explorerProg» (Short «Memop»))) [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
           Con (SOME (Short «::»))
             [Var (Short «v2»); Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]])) -/
def clos_to_bvl_mk_el_v : v :=
  Closure (merge_env from_closProg_env_113 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
        [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "El_1")))))
                []],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v2"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]]))

/- HOL4: from_closProg_env_114 = write «clos_to_bvl_mk_el» clos_to_bvl_mk_el_v from_closProg_env_113 -/
def from_closProg_env_114 : sem_env v :=
  write (implode (lit "clos_to_bvl_mk_el")) clos_to_bvl_mk_el_v from_closProg_env_113

/- HOL4: clos_to_bvl_partial_app_fn_location_code_v =
  Closure (merge_env from_closProg_env_114 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (App Opapp
             [App Opapp
                [Var (Short «clos_to_bvl_mk_el»);
                 App Opapp
                   [App Opapp
                      [Var (Short «clos_to_bvl_mk_el»);
                       Con (SOME (Long «explorerProg» (Short «Op»)))
                         [Con (SOME (Long «explorerProg» (Short «Globop»)))
                            [Con (SOME (Long «explorerProg» (Short «Global»))) [Lit (IntLit 0)]];
                          Con (SOME (Short «[]»)) []]]; Var (Short «v3»)]]; Var (Short «v2»)]))) -/
def clos_to_bvl_partial_app_fn_location_code_v : v :=
  Closure (merge_env from_closProg_env_114 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (ast.App Opapp
          [ast.App Opapp
              [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_el"))),
                ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "clos_to_bvl_mk_el"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Globop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Global")))))
                                  [Lit (IntLit (int_of_num 0))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Ident («namespace».Short (implode (lit "v3")))]],
            Ident («namespace».Short (implode (lit "v2")))])))

/- HOL4: from_closProg_env_115 =
  write «clos_to_bvl_partial_app_fn_location_code» clos_to_bvl_partial_app_fn_location_code_v from_closProg_env_114 -/
def from_closProg_env_115 : sem_env v :=
  write (implode (lit "clos_to_bvl_partial_app_fn_location_code")) clos_to_bvl_partial_app_fn_location_code_v
    from_closProg_env_114

end from_closProg
