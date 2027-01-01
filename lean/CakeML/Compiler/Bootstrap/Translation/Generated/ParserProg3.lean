import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg2
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace parserProg
open HOL
open AstProg (EXP_TYPE LOCS_TYPE PAT_TYPE)
open ast (Andalso App Arith BoolT CharT Compare Con Equality Explode FromTo Fun Ident If IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar StrLit StrT Strsub Test W64 WordT arith exp lop op opb pat prim_type test word_size)
open cmlPEG (peg_EbaseParen peg_StructName peg_TypeDec peg_UQConstructorName peg_V peg_longV)
open cmlPtreeConversion (LetFun LetOpen LetVal let_dec)
open from_wordProg (LOCATION_LOCS_TYPE)
open gram (MMLnonT nAddOps nAndFDecls nCompOps nConstructorName nDType nDconstructor nDecl nDecls nDtypeCons nDtypeDecl nDtypeDecls nE nEadd nEapp nEbase nEbefore nEcomp nEhandle nElist1 nElist2 nElistop nEliteral nElogicAND nElogicOR nEmult nErel nEseq nEtuple nEtyped nFDecl nFQV nLetDec nLetDecs nListOps nModPath nMultOps nNonETopLevelDecs nOpID nOptTypEqn nOptionalSignatureAscription nPConApp nPE nPEs nPEsfx nPTbase nPType nPapp nPas nPattern nPatternList nPbase nPbaseList1 nPcons nPtuple nRelOps nSignatureValue nSpecLine nSpecLineList nStructName nStructure nTbase nTbaseList nTopLevelDecs nTyOp nTyVarList nType nTypeAbbrevDec nTypeDec nTypeList1 nTypeList2 nTypeName nTyvarN nUQConstructorName nUQTyOp nV)
open grammar (parsetree)
open hol_baseProg (GRAMMAR_PARSETREE_TYPE)
open lexerProg (TOKENS_TOKEN_TYPE lexerProg_env_24)
open location (unknown_loc)
open ml_hol_kernel_funsProg (init_axioms_v init_context_v init_term_constants_v init_type_constants_v)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (Arrow BOOL LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open peg (Failure Success any empty error not nt pegresult pegsym rpt seq tok)
open pegexec (AP EV Looped Result addErr appf1 appf2 cmpEO cmpErrs done dropErr evalcase failed kont ksym listsym poplist restoreEO returnTo)
open repl_moduleProg (Repl_init_readNextString_v count_init_val errorMessage_init_val freq_init_val isEOF_init_val)
open semanticPrimitives (Closure Conv ExnStamp Litv Recclosure Refv TypeStamp W8array sem_env stamp state store_v v)
open std_prelude (OPTION_TYPE SUM_TYPE)
open tokens (token)

/- HOL4: ptree_typelist1_v =
  Recclosure (merge_env parserProg_env_48 (merge_env lexerProg_env_24 init_env))
    [(«ptree_type»,«v38»,
      Fun «v39»
        (Mat (Var (Short «v39»))
           [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Nd»)) [Pvar «v37»; Pvar «v36»],
             If
               (App (Arith Not BoolT)
                  [App Equality
                     [App Opapp [Var (Short «fst»); Var (Short «v37»)]; Con (SOME (Short «Inl»)) [Var (Short «v38»)]]])
               (Con (SOME (Short «None»)) [])
               (If (App Equality [Var (Short «v38»); Con (SOME (Short «Ntype»)) []])
                  (Mat (Var (Short «v36»))
                     [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                       Mat (Var (Short «v12»))
                         [(Pcon (SOME (Short «[]»)) [],
                           Mat (App Opapp [Var (Short «ptree_ptype»); Var (Short «v13»)])
                             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                              (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                               App Opapp [Var (Short «tuplify»); Var (Short «v2»)])]);
                          (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                           Mat (Var (Short «v10»))
                             [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                              (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                               Mat (Var (Short «v8»))
                                 [(Pcon (SOME (Short «[]»)) [],
                                   If
                                     (App Opapp
                                        [App Opapp [Var (Short «tokcheck»); Var (Short «v11»)];
                                         Con (SOME (Long «lexerProg» (Short «Arrowt»))) []])
                                     (Mat (App Opapp [Var (Short «ptree_ptype»); Var (Short «v13»)])
                                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                         (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                                          Mat (App Opapp [Var (Short «tuplify»); Var (Short «v5»)])
                                            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                             (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                              Mat
                                                (App Opapp
                                                   [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []];
                                                    Var (Short «v9»)])
                                                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                 (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                                  Con (SOME (Short «Some»))
                                                    [Con (SOME (Long «Ast» (Short «Atfun»)))
                                                       [Var (Short «v4»); Var (Short «v3»)]])])])])
                                     (Con (SOME (Short «None»)) []));
                                  (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «None»)) [])])])])])
                  (If (App Equality [Var (Short «v38»); Con (SOME (Short «Ndtype»)) []])
                     (Mat (Var (Short «v36»))
                        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                         (Pcon (SOME (Short «::»)) [Pvar «v21»; Pvar «v20»],
                          Mat (Var (Short «v20»))
                            [(Pcon (SOME (Short «[]»)) [],
                              App Opapp
                                [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntbase»)) []];
                                 Var (Short «v21»)]);
                             (Pcon (SOME (Short «::»)) [Pvar «v19»; Pvar «v18»],
                              Mat (Var (Short «v18»))
                                [(Pcon (SOME (Short «[]»)) [],
                                  Mat
                                    (App Opapp
                                       [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ndtype»)) []];
                                        Var (Short «v21»)])
                                    [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                     (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                                      Mat (App Opapp [Var (Short «ptree_tyop»); Var (Short «v19»)])
                                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                         (Pcon (SOME (Short «Some»)) [Pvar «v14»],
                                          Con (SOME (Short «Some»))
                                            [Con (SOME (Long «Ast» (Short «Atapp»)))
                                               [Con (SOME (Short «::»)) [Var (Short «v15»); Con (SOME (Short «[]»)) []];
                                                Var (Short «v14»)]])])]);
                                 (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],Con (SOME (Short «None»)) [])])])])
                     (If (App Equality [Var (Short «v38»); Con (SOME (Short «Ntbase»)) []])
                        (Mat (Var (Short «v36»))
                           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «::»)) [Pvar «v35»; Pvar «v34»],
                             Mat (Var (Short «v34»))
                               [(Pcon (SOME (Short «[]»)) [],
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «option_choice»);
                                       App Opapp
                                         [App Opapp
                                            [Var (Long «Option» (Short «map»));
                                             Fun «v22» (Con (SOME (Long «Ast» (Short «Atvar»))) [Var (Short «v22»)])];
                                          App Opapp [Var (Short «desttyvarpt»); Var (Short «v35»)]]];
                                    App Opapp
                                      [App Opapp
                                         [Var (Long «Option» (Short «map»));
                                          Fun «v23»
                                            (Con (SOME (Long «Ast» (Short «Atapp»)))
                                               [Con (SOME (Short «[]»)) []; Var (Short «v23»)])];
                                       App Opapp [Var (Short «ptree_tyop»); Var (Short «v35»)]]]);
                                (Pcon (SOME (Short «::»)) [Pvar «v33»; Pvar «v32»],
                                 Mat (Var (Short «v32»))
                                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                    (Pcon (SOME (Short «::»)) [Pvar «v31»; Pvar «v30»],
                                     Mat (Var (Short «v30»))
                                       [(Pcon (SOME (Short «[]»)) [],
                                         If
                                           (Log Andalso
                                              (App Opapp
                                                 [App Opapp [Var (Short «tokcheck»); Var (Short «v35»)];
                                                  Con (SOME (Long «lexerProg» (Short «Lpart»))) []])
                                              (App Opapp
                                                 [App Opapp [Var (Short «tokcheck»); Var (Short «v31»)];
                                                  Con (SOME (Long «lexerProg» (Short «Rpart»))) []]))
                                           (App Opapp
                                              [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []];
                                               Var (Short «v33»)]) (Con (SOME (Short «None»)) []));
                                        (Pcon (SOME (Short «::»)) [Pvar «v29»; Pvar «v28»],
                                         Mat (Var (Short «v28»))
                                           [(Pcon (SOME (Short «[]»)) [],
                                             If
                                               (Log Andalso
                                                  (App Opapp
                                                     [App Opapp [Var (Short «tokcheck»); Var (Short «v35»)];
                                                      Con (SOME (Long «lexerProg» (Short «Lpart»))) []])
                                                  (App Opapp
                                                     [App Opapp [Var (Short «tokcheck»); Var (Short «v31»)];
                                                      Con (SOME (Long «lexerProg» (Short «Rpart»))) []]))
                                               (Mat (App Opapp [Var (Short «ptree_typelist2»); Var (Short «v33»)])
                                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                   (Pcon (SOME (Short «Some»)) [Pvar «v25»],
                                                    Mat (App Opapp [Var (Short «ptree_tyop»); Var (Short «v29»)])
                                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                       (Pcon (SOME (Short «Some»)) [Pvar «v24»],
                                                        Con (SOME (Short «Some»))
                                                          [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                             [Var (Short «v25»); Var (Short «v24»)]])])])
                                               (Con (SOME (Short «None»)) []));
                                            (Pcon (SOME (Short «::»)) [Pvar «v27»; Pvar «v26»],
                                             Con (SOME (Short «None»)) [])])])])])]) (Con (SOME (Short «None»)) [])))))]));
     («ptree_typelist2»,«v14»,
      Mat (Var (Short «v14»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v13»; Pvar «v12»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v13»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Ntypelist2»)) []]]]) (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v12»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                 Mat (Var (Short «v10»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                     Mat (Var (Short «v8»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                         Mat (Var (Short «v6»))
                           [(Pcon (SOME (Short «[]»)) [],
                             If
                               (App Opapp
                                  [App Opapp [Var (Short «tokcheck»); Var (Short «v9»)];
                                   Con (SOME (Long «lexerProg» (Short «Commat»))) []])
                               (Mat
                                  (App Opapp
                                     [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []];
                                      Var (Short «v11»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                    Mat (App Opapp [Var (Short «ptree_typelist1»); Var (Short «v7»)])
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                        Con (SOME (Short «Some»))
                                          [Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]])])])
                               (Con (SOME (Short «None»)) []));
                            (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])])])]))]);
     («ptree_typelist1»,«v15»,
      Mat (Var (Short «v15»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v14»; Pvar «v13»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v14»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Ntypelist1»)) []]]]) (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v13»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «[]»)) [],
                     Mat
                       (App Opapp
                          [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []]; Var (Short «v12»)])
                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                         Con (SOME (Short «Some»))
                           [Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]])]);
                    (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                     Mat (Var (Short «v9»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                         Mat (Var (Short «v7»))
                           [(Pcon (SOME (Short «[]»)) [],
                             If
                               (App Opapp
                                  [App Opapp [Var (Short «tokcheck»); Var (Short «v10»)];
                                   Con (SOME (Long «lexerProg» (Short «Commat»))) []])
                               (Mat
                                  (App Opapp
                                     [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []];
                                      Var (Short «v12»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                    Mat (App Opapp [Var (Short «ptree_typelist1»); Var (Short «v8»)])
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                        Con (SOME (Short «Some»))
                                          [Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]])])])
                               (Con (SOME (Short «None»)) []));
                            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) [])])])])]))]);
     («ptree_ptype»,«v15»,
      Mat (Var (Short «v15»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v14»; Pvar «v13»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v14»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Nptype»)) []]]]) (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v13»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «[]»)) [],
                     Mat
                       (App Opapp
                          [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ndtype»)) []]; Var (Short «v12»)])
                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                         Con (SOME (Short «Some»))
                           [Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]])]);
                    (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                     Mat (Var (Short «v9»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                         Mat (Var (Short «v7»))
                           [(Pcon (SOME (Short «[]»)) [],
                             If
                               (App Opapp
                                  [App Opapp [Var (Short «tokcheck»); Var (Short «v10»)];
                                   Con (SOME (Long «lexerProg» (Short «Start»))) []])
                               (Mat
                                  (App Opapp
                                     [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ndtype»)) []];
                                      Var (Short «v12»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                    Mat (App Opapp [Var (Short «ptree_ptype»); Var (Short «v8»)])
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                        Con (SOME (Short «Some»))
                                          [Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]])])])
                               (Con (SOME (Short «None»)) []));
                            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) [])])])])]))])]
    «ptree_typelist1» -/
def ptree_typelist1_v : v :=
  Recclosure (merge_env parserProg_env_48 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "ptree_type"), implode (lit "v38"),
        Fun (implode (lit "v39"))
          (Mat (Ident («namespace».Short (implode (lit "v39"))))
            [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Nd"))))
                  [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                If
                  (App (Arith ast.Not BoolT)
                    [App Equality
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "fst"))),
                              Ident («namespace».Short (implode (lit "v37")))],
                          Con (some («namespace».Short (implode (lit "Inl"))))
                            [Ident («namespace».Short (implode (lit "v38")))]]])
                  (Con (some («namespace».Short (implode (lit "None")))) [])
                  (If
                    (App Equality
                      [Ident («namespace».Short (implode (lit "v38"))),
                        Con (some («namespace».Short (implode (lit "Ntype")))) []])
                    (Mat (Ident («namespace».Short (implode (lit "v36"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                          Mat (Ident («namespace».Short (implode (lit "v12"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "ptree_ptype"))),
                                      Ident («namespace».Short (implode (lit "v13")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "tuplify"))),
                                          Ident («namespace».Short (implode (lit "v2")))])]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                Mat (Ident («namespace».Short (implode (lit "v10"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                      Mat (Ident («namespace».Short (implode (lit "v8"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            If
                                              (App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                      Ident («namespace».Short (implode (lit "v11")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "lexerProg"))
                                                        («namespace».Short (implode (lit "Arrowt")))))
                                                    []])
                                              (Mat
                                                (App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_ptype"))),
                                                    Ident («namespace».Short (implode (lit "v13")))])
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v5"))],
                                                    Mat
                                                      (App Opapp
                                                        [Ident («namespace».Short (implode (lit "tuplify"))),
                                                          Ident («namespace».Short (implode (lit "v5")))])
                                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                            [Pvar (implode (lit "v4"))],
                                                          Mat
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short (implode (lit "ptree_type"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "Ntype"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v9")))])
                                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  []),
                                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                  [Pvar (implode (lit "v3"))],
                                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Atfun")))))
                                                                      [Ident («namespace».Short (implode (lit "v4"))),
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v3")))]])])])])
                                              (Con (some («namespace».Short (implode (lit "None")))) [])),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                            Con (some («namespace».Short (implode (lit "None")))) [])])])])])
                    (If
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v38"))),
                          Con (some («namespace».Short (implode (lit "Ndtype")))) []])
                      (Mat (Ident («namespace».Short (implode (lit "v36"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                            Mat (Ident («namespace».Short (implode (lit "v20"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "ptree_type"))),
                                          Con (some («namespace».Short (implode (lit "Ntbase")))) []],
                                      Ident («namespace».Short (implode (lit "v21")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                  Mat (Ident («namespace».Short (implode (lit "v18"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Mat
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "ptree_type"))),
                                                  Con (some («namespace».Short (implode (lit "Ndtype")))) []],
                                              Ident («namespace».Short (implode (lit "v21")))])
                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                [Pvar (implode (lit "v15"))],
                                              Mat
                                                (App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_tyop"))),
                                                    Ident («namespace».Short (implode (lit "v19")))])
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v14"))],
                                                    Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Atapp")))))
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v15"))),
                                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                                            Ident («namespace».Short (implode (lit "v14")))]])])]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])
                      (If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v38"))),
                            Con (some («namespace».Short (implode (lit "Ntbase")))) []])
                        (Mat (Ident («namespace».Short (implode (lit "v36"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                              Mat (Ident («namespace».Short (implode (lit "v34"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "option_choice"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Option"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    Fun (implode (lit "v22"))
                                                      (Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Atvar")))))
                                                        [Ident («namespace».Short (implode (lit "v22")))])],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "desttyvarpt"))),
                                                    Ident («namespace».Short (implode (lit "v35")))]]],
                                        App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "Option"))
                                                    («namespace».Short (implode (lit "map")))),
                                                Fun (implode (lit "v23"))
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Atapp")))))
                                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                      Ident («namespace».Short (implode (lit "v23")))])],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "ptree_tyop"))),
                                                Ident («namespace».Short (implode (lit "v35")))]]]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                                    Mat (Ident («namespace».Short (implode (lit "v32"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                          Mat (Ident («namespace».Short (implode (lit "v30"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                If
                                                  (Log Andalso
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                            Ident («namespace».Short (implode (lit "v35")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "lexerProg"))
                                                              («namespace».Short (implode (lit "Lpart")))))
                                                          []])
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                            Ident («namespace».Short (implode (lit "v31")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "lexerProg"))
                                                              («namespace».Short (implode (lit "Rpart")))))
                                                          []]))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "ptree_type"))),
                                                          Con (some («namespace».Short (implode (lit "Ntype")))) []],
                                                      Ident («namespace».Short (implode (lit "v33")))])
                                                  (Con (some («namespace».Short (implode (lit "None")))) [])),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                                                Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                      If
                                                        (Log Andalso
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                                  Ident («namespace».Short (implode (lit "v35")))],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "lexerProg"))
                                                                    («namespace».Short (implode (lit "Lpart")))))
                                                                []])
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                                  Ident («namespace».Short (implode (lit "v31")))],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "lexerProg"))
                                                                    («namespace».Short (implode (lit "Rpart")))))
                                                                []]))
                                                        (Mat
                                                          (App Opapp
                                                            [Ident
                                                                («namespace».Short (implode (lit "ptree_typelist2"))),
                                                              Ident («namespace».Short (implode (lit "v33")))])
                                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                [Pvar (implode (lit "v25"))],
                                                              Mat
                                                                (App Opapp
                                                                  [Ident
                                                                      («namespace».Short (implode (lit "ptree_tyop"))),
                                                                    Ident («namespace».Short (implode (lit "v29")))])
                                                                [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                      [],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "None"))))
                                                                      []),
                                                                  (Pcon
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Pvar (implode (lit "v24"))],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Atapp")))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v25"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v24")))]])])])
                                                        (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                                        [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                                      Con (some («namespace».Short (implode (lit "None"))))
                                                        [])])])])])])
                        (Con (some («namespace».Short (implode (lit "None")))) [])))))])),
      (implode (lit "ptree_typelist2"), implode (lit "v14"),
        Mat (Ident («namespace».Short (implode (lit "v14"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              If
                (App (Arith ast.Not BoolT)
                  [App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v13")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Ntypelist2")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                      Mat (Ident («namespace».Short (implode (lit "v10"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        If
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                  Ident («namespace».Short (implode (lit "v9")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "lexerProg"))
                                                    («namespace».Short (implode (lit "Commat")))))
                                                []])
                                          (Mat
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_type"))),
                                                    Con (some («namespace».Short (implode (lit "Ntype")))) []],
                                                Ident («namespace».Short (implode (lit "v11")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v3"))],
                                                Mat
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "ptree_typelist1"))),
                                                      Ident («namespace».Short (implode (lit "v7")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v2"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v3"))),
                                                              Ident («namespace».Short (implode (lit "v2")))]])])])
                                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])]))]),
      (implode (lit "ptree_typelist1"), implode (lit "v15"),
        Mat (Ident («namespace».Short (implode (lit "v15"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              If
                (App (Arith ast.Not BoolT)
                  [App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v14")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Ntypelist1")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Mat (Ident («namespace».Short (implode (lit "v13"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Mat (Ident («namespace».Short (implode (lit "v11"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Mat
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "ptree_type"))),
                                      Con (some («namespace».Short (implode (lit "Ntype")))) []],
                                  Ident («namespace».Short (implode (lit "v12")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                            Mat (Ident («namespace».Short (implode (lit "v9"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        If
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "lexerProg"))
                                                    («namespace».Short (implode (lit "Commat")))))
                                                []])
                                          (Mat
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_type"))),
                                                    Con (some («namespace».Short (implode (lit "Ntype")))) []],
                                                Ident («namespace».Short (implode (lit "v12")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v4"))],
                                                Mat
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "ptree_typelist1"))),
                                                      Ident («namespace».Short (implode (lit "v8")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v3"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v4"))),
                                                              Ident («namespace».Short (implode (lit "v3")))]])])])
                                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])]))]),
      (implode (lit "ptree_ptype"), implode (lit "v15"),
        Mat (Ident («namespace».Short (implode (lit "v15"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              If
                (App (Arith ast.Not BoolT)
                  [App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v14")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Nptype")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Mat (Ident («namespace».Short (implode (lit "v13"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Mat (Ident («namespace».Short (implode (lit "v11"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Mat
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "ptree_type"))),
                                      Con (some («namespace».Short (implode (lit "Ndtype")))) []],
                                  Ident («namespace».Short (implode (lit "v12")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                            Mat (Ident («namespace».Short (implode (lit "v9"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        If
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "lexerProg"))
                                                    («namespace».Short (implode (lit "Start")))))
                                                []])
                                          (Mat
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_type"))),
                                                    Con (some («namespace».Short (implode (lit "Ndtype")))) []],
                                                Ident («namespace».Short (implode (lit "v12")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v4"))],
                                                Mat
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "ptree_ptype"))),
                                                      Ident («namespace».Short (implode (lit "v8")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v3"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v4"))),
                                                              Ident («namespace».Short (implode (lit "v3")))]])])])
                                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])]))])]
    (implode (lit "ptree_typelist1"))

/- HOL4: ptree_typelist2_v =
  Recclosure (merge_env parserProg_env_48 (merge_env lexerProg_env_24 init_env))
    [(«ptree_type»,«v38»,
      Fun «v39»
        (Mat (Var (Short «v39»))
           [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Nd»)) [Pvar «v37»; Pvar «v36»],
             If
               (App (Arith Not BoolT)
                  [App Equality
                     [App Opapp [Var (Short «fst»); Var (Short «v37»)]; Con (SOME (Short «Inl»)) [Var (Short «v38»)]]])
               (Con (SOME (Short «None»)) [])
               (If (App Equality [Var (Short «v38»); Con (SOME (Short «Ntype»)) []])
                  (Mat (Var (Short «v36»))
                     [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                       Mat (Var (Short «v12»))
                         [(Pcon (SOME (Short «[]»)) [],
                           Mat (App Opapp [Var (Short «ptree_ptype»); Var (Short «v13»)])
                             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                              (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                               App Opapp [Var (Short «tuplify»); Var (Short «v2»)])]);
                          (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                           Mat (Var (Short «v10»))
                             [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                              (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                               Mat (Var (Short «v8»))
                                 [(Pcon (SOME (Short «[]»)) [],
                                   If
                                     (App Opapp
                                        [App Opapp [Var (Short «tokcheck»); Var (Short «v11»)];
                                         Con (SOME (Long «lexerProg» (Short «Arrowt»))) []])
                                     (Mat (App Opapp [Var (Short «ptree_ptype»); Var (Short «v13»)])
                                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                         (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                                          Mat (App Opapp [Var (Short «tuplify»); Var (Short «v5»)])
                                            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                             (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                              Mat
                                                (App Opapp
                                                   [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []];
                                                    Var (Short «v9»)])
                                                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                 (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                                  Con (SOME (Short «Some»))
                                                    [Con (SOME (Long «Ast» (Short «Atfun»)))
                                                       [Var (Short «v4»); Var (Short «v3»)]])])])])
                                     (Con (SOME (Short «None»)) []));
                                  (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «None»)) [])])])])])
                  (If (App Equality [Var (Short «v38»); Con (SOME (Short «Ndtype»)) []])
                     (Mat (Var (Short «v36»))
                        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                         (Pcon (SOME (Short «::»)) [Pvar «v21»; Pvar «v20»],
                          Mat (Var (Short «v20»))
                            [(Pcon (SOME (Short «[]»)) [],
                              App Opapp
                                [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntbase»)) []];
                                 Var (Short «v21»)]);
                             (Pcon (SOME (Short «::»)) [Pvar «v19»; Pvar «v18»],
                              Mat (Var (Short «v18»))
                                [(Pcon (SOME (Short «[]»)) [],
                                  Mat
                                    (App Opapp
                                       [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ndtype»)) []];
                                        Var (Short «v21»)])
                                    [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                     (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                                      Mat (App Opapp [Var (Short «ptree_tyop»); Var (Short «v19»)])
                                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                         (Pcon (SOME (Short «Some»)) [Pvar «v14»],
                                          Con (SOME (Short «Some»))
                                            [Con (SOME (Long «Ast» (Short «Atapp»)))
                                               [Con (SOME (Short «::»)) [Var (Short «v15»); Con (SOME (Short «[]»)) []];
                                                Var (Short «v14»)]])])]);
                                 (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],Con (SOME (Short «None»)) [])])])])
                     (If (App Equality [Var (Short «v38»); Con (SOME (Short «Ntbase»)) []])
                        (Mat (Var (Short «v36»))
                           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «::»)) [Pvar «v35»; Pvar «v34»],
                             Mat (Var (Short «v34»))
                               [(Pcon (SOME (Short «[]»)) [],
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «option_choice»);
                                       App Opapp
                                         [App Opapp
                                            [Var (Long «Option» (Short «map»));
                                             Fun «v22» (Con (SOME (Long «Ast» (Short «Atvar»))) [Var (Short «v22»)])];
                                          App Opapp [Var (Short «desttyvarpt»); Var (Short «v35»)]]];
                                    App Opapp
                                      [App Opapp
                                         [Var (Long «Option» (Short «map»));
                                          Fun «v23»
                                            (Con (SOME (Long «Ast» (Short «Atapp»)))
                                               [Con (SOME (Short «[]»)) []; Var (Short «v23»)])];
                                       App Opapp [Var (Short «ptree_tyop»); Var (Short «v35»)]]]);
                                (Pcon (SOME (Short «::»)) [Pvar «v33»; Pvar «v32»],
                                 Mat (Var (Short «v32»))
                                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                    (Pcon (SOME (Short «::»)) [Pvar «v31»; Pvar «v30»],
                                     Mat (Var (Short «v30»))
                                       [(Pcon (SOME (Short «[]»)) [],
                                         If
                                           (Log Andalso
                                              (App Opapp
                                                 [App Opapp [Var (Short «tokcheck»); Var (Short «v35»)];
                                                  Con (SOME (Long «lexerProg» (Short «Lpart»))) []])
                                              (App Opapp
                                                 [App Opapp [Var (Short «tokcheck»); Var (Short «v31»)];
                                                  Con (SOME (Long «lexerProg» (Short «Rpart»))) []]))
                                           (App Opapp
                                              [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []];
                                               Var (Short «v33»)]) (Con (SOME (Short «None»)) []));
                                        (Pcon (SOME (Short «::»)) [Pvar «v29»; Pvar «v28»],
                                         Mat (Var (Short «v28»))
                                           [(Pcon (SOME (Short «[]»)) [],
                                             If
                                               (Log Andalso
                                                  (App Opapp
                                                     [App Opapp [Var (Short «tokcheck»); Var (Short «v35»)];
                                                      Con (SOME (Long «lexerProg» (Short «Lpart»))) []])
                                                  (App Opapp
                                                     [App Opapp [Var (Short «tokcheck»); Var (Short «v31»)];
                                                      Con (SOME (Long «lexerProg» (Short «Rpart»))) []]))
                                               (Mat (App Opapp [Var (Short «ptree_typelist2»); Var (Short «v33»)])
                                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                   (Pcon (SOME (Short «Some»)) [Pvar «v25»],
                                                    Mat (App Opapp [Var (Short «ptree_tyop»); Var (Short «v29»)])
                                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                       (Pcon (SOME (Short «Some»)) [Pvar «v24»],
                                                        Con (SOME (Short «Some»))
                                                          [Con (SOME (Long «Ast» (Short «Atapp»)))
                                                             [Var (Short «v25»); Var (Short «v24»)]])])])
                                               (Con (SOME (Short «None»)) []));
                                            (Pcon (SOME (Short «::»)) [Pvar «v27»; Pvar «v26»],
                                             Con (SOME (Short «None»)) [])])])])])]) (Con (SOME (Short «None»)) [])))))]));
     («ptree_typelist2»,«v14»,
      Mat (Var (Short «v14»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v13»; Pvar «v12»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v13»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Ntypelist2»)) []]]]) (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v12»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                 Mat (Var (Short «v10»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                     Mat (Var (Short «v8»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                         Mat (Var (Short «v6»))
                           [(Pcon (SOME (Short «[]»)) [],
                             If
                               (App Opapp
                                  [App Opapp [Var (Short «tokcheck»); Var (Short «v9»)];
                                   Con (SOME (Long «lexerProg» (Short «Commat»))) []])
                               (Mat
                                  (App Opapp
                                     [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []];
                                      Var (Short «v11»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                    Mat (App Opapp [Var (Short «ptree_typelist1»); Var (Short «v7»)])
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                        Con (SOME (Short «Some»))
                                          [Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]])])])
                               (Con (SOME (Short «None»)) []));
                            (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])])])]))]);
     («ptree_typelist1»,«v15»,
      Mat (Var (Short «v15»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v14»; Pvar «v13»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v14»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Ntypelist1»)) []]]]) (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v13»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «[]»)) [],
                     Mat
                       (App Opapp
                          [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []]; Var (Short «v12»)])
                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                         Con (SOME (Short «Some»))
                           [Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]])]);
                    (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                     Mat (Var (Short «v9»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                         Mat (Var (Short «v7»))
                           [(Pcon (SOME (Short «[]»)) [],
                             If
                               (App Opapp
                                  [App Opapp [Var (Short «tokcheck»); Var (Short «v10»)];
                                   Con (SOME (Long «lexerProg» (Short «Commat»))) []])
                               (Mat
                                  (App Opapp
                                     [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []];
                                      Var (Short «v12»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                    Mat (App Opapp [Var (Short «ptree_typelist1»); Var (Short «v8»)])
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                        Con (SOME (Short «Some»))
                                          [Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]])])])
                               (Con (SOME (Short «None»)) []));
                            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) [])])])])]))]);
     («ptree_ptype»,«v15»,
      Mat (Var (Short «v15»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v14»; Pvar «v13»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v14»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Nptype»)) []]]]) (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v13»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «[]»)) [],
                     Mat
                       (App Opapp
                          [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ndtype»)) []]; Var (Short «v12»)])
                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                         Con (SOME (Short «Some»))
                           [Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]])]);
                    (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                     Mat (Var (Short «v9»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                         Mat (Var (Short «v7»))
                           [(Pcon (SOME (Short «[]»)) [],
                             If
                               (App Opapp
                                  [App Opapp [Var (Short «tokcheck»); Var (Short «v10»)];
                                   Con (SOME (Long «lexerProg» (Short «Start»))) []])
                               (Mat
                                  (App Opapp
                                     [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ndtype»)) []];
                                      Var (Short «v12»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                    Mat (App Opapp [Var (Short «ptree_ptype»); Var (Short «v8»)])
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                        Con (SOME (Short «Some»))
                                          [Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]])])])
                               (Con (SOME (Short «None»)) []));
                            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) [])])])])]))])]
    «ptree_typelist2» -/
def ptree_typelist2_v : v :=
  Recclosure (merge_env parserProg_env_48 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "ptree_type"), implode (lit "v38"),
        Fun (implode (lit "v39"))
          (Mat (Ident («namespace».Short (implode (lit "v39"))))
            [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Nd"))))
                  [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                If
                  (App (Arith ast.Not BoolT)
                    [App Equality
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "fst"))),
                              Ident («namespace».Short (implode (lit "v37")))],
                          Con (some («namespace».Short (implode (lit "Inl"))))
                            [Ident («namespace».Short (implode (lit "v38")))]]])
                  (Con (some («namespace».Short (implode (lit "None")))) [])
                  (If
                    (App Equality
                      [Ident («namespace».Short (implode (lit "v38"))),
                        Con (some («namespace».Short (implode (lit "Ntype")))) []])
                    (Mat (Ident («namespace».Short (implode (lit "v36"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                          Mat (Ident («namespace».Short (implode (lit "v12"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "ptree_ptype"))),
                                      Ident («namespace».Short (implode (lit "v13")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "tuplify"))),
                                          Ident («namespace».Short (implode (lit "v2")))])]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                Mat (Ident («namespace».Short (implode (lit "v10"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                      Mat (Ident («namespace».Short (implode (lit "v8"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            If
                                              (App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                      Ident («namespace».Short (implode (lit "v11")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "lexerProg"))
                                                        («namespace».Short (implode (lit "Arrowt")))))
                                                    []])
                                              (Mat
                                                (App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_ptype"))),
                                                    Ident («namespace».Short (implode (lit "v13")))])
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v5"))],
                                                    Mat
                                                      (App Opapp
                                                        [Ident («namespace».Short (implode (lit "tuplify"))),
                                                          Ident («namespace».Short (implode (lit "v5")))])
                                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                            [Pvar (implode (lit "v4"))],
                                                          Mat
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short (implode (lit "ptree_type"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "Ntype"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v9")))])
                                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  []),
                                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                  [Pvar (implode (lit "v3"))],
                                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Atfun")))))
                                                                      [Ident («namespace».Short (implode (lit "v4"))),
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v3")))]])])])])
                                              (Con (some («namespace».Short (implode (lit "None")))) [])),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                            Con (some («namespace».Short (implode (lit "None")))) [])])])])])
                    (If
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v38"))),
                          Con (some («namespace».Short (implode (lit "Ndtype")))) []])
                      (Mat (Ident («namespace».Short (implode (lit "v36"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                            Mat (Ident («namespace».Short (implode (lit "v20"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "ptree_type"))),
                                          Con (some («namespace».Short (implode (lit "Ntbase")))) []],
                                      Ident («namespace».Short (implode (lit "v21")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                  Mat (Ident («namespace».Short (implode (lit "v18"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Mat
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "ptree_type"))),
                                                  Con (some («namespace».Short (implode (lit "Ndtype")))) []],
                                              Ident («namespace».Short (implode (lit "v21")))])
                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                [Pvar (implode (lit "v15"))],
                                              Mat
                                                (App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_tyop"))),
                                                    Ident («namespace».Short (implode (lit "v19")))])
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v14"))],
                                                    Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Atapp")))))
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v15"))),
                                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                                            Ident («namespace».Short (implode (lit "v14")))]])])]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])
                      (If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v38"))),
                            Con (some («namespace».Short (implode (lit "Ntbase")))) []])
                        (Mat (Ident («namespace».Short (implode (lit "v36"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                              Mat (Ident («namespace».Short (implode (lit "v34"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "option_choice"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Option"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    Fun (implode (lit "v22"))
                                                      (Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Atvar")))))
                                                        [Ident («namespace».Short (implode (lit "v22")))])],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "desttyvarpt"))),
                                                    Ident («namespace».Short (implode (lit "v35")))]]],
                                        App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "Option"))
                                                    («namespace».Short (implode (lit "map")))),
                                                Fun (implode (lit "v23"))
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Atapp")))))
                                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                      Ident («namespace».Short (implode (lit "v23")))])],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "ptree_tyop"))),
                                                Ident («namespace».Short (implode (lit "v35")))]]]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                                    Mat (Ident («namespace».Short (implode (lit "v32"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                          Mat (Ident («namespace».Short (implode (lit "v30"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                If
                                                  (Log Andalso
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                            Ident («namespace».Short (implode (lit "v35")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "lexerProg"))
                                                              («namespace».Short (implode (lit "Lpart")))))
                                                          []])
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                            Ident («namespace».Short (implode (lit "v31")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "lexerProg"))
                                                              («namespace».Short (implode (lit "Rpart")))))
                                                          []]))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "ptree_type"))),
                                                          Con (some («namespace».Short (implode (lit "Ntype")))) []],
                                                      Ident («namespace».Short (implode (lit "v33")))])
                                                  (Con (some («namespace».Short (implode (lit "None")))) [])),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                                                Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                      If
                                                        (Log Andalso
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                                  Ident («namespace».Short (implode (lit "v35")))],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "lexerProg"))
                                                                    («namespace».Short (implode (lit "Lpart")))))
                                                                []])
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                                  Ident («namespace».Short (implode (lit "v31")))],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "lexerProg"))
                                                                    («namespace».Short (implode (lit "Rpart")))))
                                                                []]))
                                                        (Mat
                                                          (App Opapp
                                                            [Ident
                                                                («namespace».Short (implode (lit "ptree_typelist2"))),
                                                              Ident («namespace».Short (implode (lit "v33")))])
                                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                [Pvar (implode (lit "v25"))],
                                                              Mat
                                                                (App Opapp
                                                                  [Ident
                                                                      («namespace».Short (implode (lit "ptree_tyop"))),
                                                                    Ident («namespace».Short (implode (lit "v29")))])
                                                                [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                      [],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "None"))))
                                                                      []),
                                                                  (Pcon
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Pvar (implode (lit "v24"))],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Atapp")))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v25"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v24")))]])])])
                                                        (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                                        [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                                      Con (some («namespace».Short (implode (lit "None"))))
                                                        [])])])])])])
                        (Con (some («namespace».Short (implode (lit "None")))) [])))))])),
      (implode (lit "ptree_typelist2"), implode (lit "v14"),
        Mat (Ident («namespace».Short (implode (lit "v14"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              If
                (App (Arith ast.Not BoolT)
                  [App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v13")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Ntypelist2")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                      Mat (Ident («namespace».Short (implode (lit "v10"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        If
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                  Ident («namespace».Short (implode (lit "v9")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "lexerProg"))
                                                    («namespace».Short (implode (lit "Commat")))))
                                                []])
                                          (Mat
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_type"))),
                                                    Con (some («namespace».Short (implode (lit "Ntype")))) []],
                                                Ident («namespace».Short (implode (lit "v11")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v3"))],
                                                Mat
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "ptree_typelist1"))),
                                                      Ident («namespace».Short (implode (lit "v7")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v2"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v3"))),
                                                              Ident («namespace».Short (implode (lit "v2")))]])])])
                                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])]))]),
      (implode (lit "ptree_typelist1"), implode (lit "v15"),
        Mat (Ident («namespace».Short (implode (lit "v15"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              If
                (App (Arith ast.Not BoolT)
                  [App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v14")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Ntypelist1")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Mat (Ident («namespace».Short (implode (lit "v13"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Mat (Ident («namespace».Short (implode (lit "v11"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Mat
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "ptree_type"))),
                                      Con (some («namespace».Short (implode (lit "Ntype")))) []],
                                  Ident («namespace».Short (implode (lit "v12")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                            Mat (Ident («namespace».Short (implode (lit "v9"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        If
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "lexerProg"))
                                                    («namespace».Short (implode (lit "Commat")))))
                                                []])
                                          (Mat
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_type"))),
                                                    Con (some («namespace».Short (implode (lit "Ntype")))) []],
                                                Ident («namespace».Short (implode (lit "v12")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v4"))],
                                                Mat
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "ptree_typelist1"))),
                                                      Ident («namespace».Short (implode (lit "v8")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v3"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v4"))),
                                                              Ident («namespace».Short (implode (lit "v3")))]])])])
                                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])]))]),
      (implode (lit "ptree_ptype"), implode (lit "v15"),
        Mat (Ident («namespace».Short (implode (lit "v15"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              If
                (App (Arith ast.Not BoolT)
                  [App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v14")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Nptype")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Mat (Ident («namespace».Short (implode (lit "v13"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Mat (Ident («namespace».Short (implode (lit "v11"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Mat
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "ptree_type"))),
                                      Con (some («namespace».Short (implode (lit "Ndtype")))) []],
                                  Ident («namespace».Short (implode (lit "v12")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                            Mat (Ident («namespace».Short (implode (lit "v9"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        If
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "lexerProg"))
                                                    («namespace».Short (implode (lit "Start")))))
                                                []])
                                          (Mat
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_type"))),
                                                    Con (some («namespace».Short (implode (lit "Ndtype")))) []],
                                                Ident («namespace».Short (implode (lit "v12")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v4"))],
                                                Mat
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "ptree_ptype"))),
                                                      Ident («namespace».Short (implode (lit "v8")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v3"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v4"))),
                                                              Ident («namespace».Short (implode (lit "v3")))]])])])
                                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])]))])]
    (implode (lit "ptree_typelist2"))

/- HOL4: parserProg_env_49 =
  write «ptree_type» ptree_type_v
    (write «ptree_typelist2» ptree_typelist2_v
       (write «ptree_typelist1» ptree_typelist1_v (write «ptree_ptype» ptree_ptype_v parserProg_env_48))) -/
def parserProg_env_49 : sem_env v :=
  write (implode (lit "ptree_type")) ptree_type_v
    (write (implode (lit "ptree_typelist2")) ptree_typelist2_v
      (write (implode (lit "ptree_typelist1")) ptree_typelist1_v
        (write (implode (lit "ptree_ptype")) ptree_ptype_v parserProg_env_48)))

/- HOL4: etopat_v =
  Closure (merge_env parserProg_env_49 (merge_env lexerProg_env_24 init_env)) «v36»
    (Mat (Var (Short «v36»))
       [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
         If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v5»)])
           (Con (SOME (Short «Some»))
              [Con (SOME (Long «Ast» (Short «Pcon»))) [Var (Short «v6»); Con (SOME (Short «[]»)) []]])
           (Con (SOME (Short «None»)) []));
        (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v10»],
         Mat (Var (Short «v10»))
           [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v7»],
             Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Pvar»))) [Var (Short «v7»)]]);
            (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v9»; Pvar «v8»],
             Con (SOME (Short «Some»))
               [Con (SOME (Long «Ast» (Short «Pcon»)))
                  [Con (SOME (Short «Some»))
                     [Con (SOME (Long «Ast» (Short «Long»))) [Var (Short «v9»); Var (Short «v8»)]];
                   Con (SOME (Short «[]»)) []]])]);
        (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v12»; Pvar «v11»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v14»; Pvar «v13»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v22»; Pvar «v21»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v27»; Pvar «v26»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v29»; Pvar «v28»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v31»; Pvar «v30»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v33»; Pvar «v32»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v35»; Pvar «v34»],Con (SOME (Short «None»)) [])]) -/
def etopat_v : v :=
  Closure (merge_env parserProg_env_49 (merge_env lexerProg_env_24 init_env)) (implode (lit "v36"))
    (Mat (Ident («namespace».Short (implode (lit "v36"))))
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
          If
            (App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                Ident («namespace».Short (implode (lit "v5")))])
            (Con (some («namespace».Short (implode (lit "Some"))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                  [Ident («namespace».Short (implode (lit "v6"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]])
            (Con (some («namespace».Short (implode (lit "None")))) [])),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
            [Pvar (implode (lit "v10"))],
          Mat (Ident («namespace».Short (implode (lit "v10"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                  [Pvar (implode (lit "v7"))],
                Con (some («namespace».Short (implode (lit "Some"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                      [Ident («namespace».Short (implode (lit "v7")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                Con (some («namespace».Short (implode (lit "Some"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                      [Con (some («namespace».Short (implode (lit "Some"))))
                          [Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                              [Ident («namespace».Short (implode (lit "v9"))),
                                Ident («namespace».Short (implode (lit "v8")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]])]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
            [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
            [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
            [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
            [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
            [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
            [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
            [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: parserProg_env_50 = write «etopat» etopat_v parserProg_env_49 -/
def parserProg_env_50 : sem_env v := write (implode (lit "etopat")) etopat_v parserProg_env_49

/- HOL4: papply_v =
  Closure (merge_env parserProg_env_50 (merge_env lexerProg_env_24 init_env)) «v11»
    (Fun «v10»
       (Mat (Var (Short «v11»))
          [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],Var (Short «v11»));
           (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],Var (Short «v11»));
           (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],Var (Short «v11»));
           (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v4»; Pvar «v3»],
            Con (SOME (Long «Ast» (Short «Pcon»)))
              [Var (Short «v4»);
               App ListAppend
                 [Var (Short «v3»); Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]]);
           (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v5»],Var (Short «v11»));
           (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v7»; Pvar «v6»],Var (Short «v11»));
           (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v9»; Pvar «v8»],Var (Short «v11»))])) -/
def papply_v : v :=
  Closure (merge_env parserProg_env_50 (merge_env lexerProg_env_24 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v10"))
      (Mat (Ident («namespace».Short (implode (lit "v11"))))
        [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
            Ident («namespace».Short (implode (lit "v11")))),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
              [Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "v11")))),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
              [Pvar (implode (lit "v2"))],
            Ident («namespace».Short (implode (lit "v11")))),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
              [Ident («namespace».Short (implode (lit "v4"))),
                App ListAppend
                  [Ident («namespace».Short (implode (lit "v3"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v10"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
              [Pvar (implode (lit "v5"))],
            Ident («namespace».Short (implode (lit "v11")))),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
            Ident («namespace».Short (implode (lit "v11")))),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
            Ident («namespace».Short (implode (lit "v11"))))]))

/- HOL4: parserProg_env_51 = write «papply» papply_v parserProg_env_50 -/
def parserProg_env_51 : sem_env v := write (implode (lit "papply")) papply_v parserProg_env_50

/- HOL4: ptree_pattern_v =
  Recclosure (merge_env parserProg_env_51 (merge_env lexerProg_env_24 init_env))
    [(«ptree_pattern»,«v83»,
      Fun «v84»
        (Mat (Var (Short «v84»))
           [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Nd»)) [Pvar «v82»; Pvar «v81»],
             If
               (App (Arith Not BoolT)
                  [App Equality
                     [Con (SOME (Short «Inl»)) [Var (Short «v83»)]; App Opapp [Var (Short «fst»); Var (Short «v82»)]]])
               (Con (SOME (Short «None»)) [])
               (If
                  (App Equality
                     [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                      Con (SOME (Short «Inl»)) [Con (SOME (Short «Npbase»)) []]])
                  (Mat (Var (Short «v81»))
                     [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «::»)) [Pvar «v20»; Pvar «v19»],
                       Mat (Var (Short «v19»))
                         [(Pcon (SOME (Short «[]»)) [],
                           App Opapp
                             [App Opapp
                                [Var (Short «option_choice»);
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «option_choice»);
                                       App Opapp
                                         [App Opapp
                                            [Var (Short «option_choice»);
                                             App Opapp
                                               [App Opapp
                                                  [Var (Short «option_choice»);
                                                   App Opapp
                                                     [App Opapp
                                                        [Var (Short «ptree_pattern»); Con (SOME (Short «Nptuple»)) []];
                                                      Var (Short «v20»)]];
                                                Mat (App Opapp [Var (Short «ptree_constructorname»); Var (Short «v20»)])
                                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                   (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                                    Con (SOME (Short «Some»))
                                                      [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                         [Con (SOME (Short «Some»)) [Var (Short «v2»)];
                                                          Con (SOME (Short «[]»)) []]])]]];
                                          Mat (App Opapp [Var (Short «ptree_v»); Var (Short «v20»)])
                                            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                             (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                              Con (SOME (Short «Some»))
                                                [Con (SOME (Long «Ast» (Short «Pvar»))) [Var (Short «v3»)]])]]];
                                    Mat (App Opapp [Var (Short «destlf»); Var (Short «v20»)])
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v8»],
                                        Mat (App Opapp [Var (Short «desttok»); Var (Short «v8»)])
                                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                           (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «option_choice»);
                                                  App Opapp
                                                    [App Opapp
                                                       [Var (Short «option_choice»);
                                                        Mat (App Opapp [Var (Short «destintt»); Var (Short «v7»)])
                                                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                           (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                                            Con (SOME (Short «Some»))
                                                              [Con (SOME (Long «Ast» (Short «Plit»)))
                                                                 [Con (SOME (Long «Ast» (Short «Intlit»)))
                                                                    [Var (Short «v4»)]]])]];
                                                     Mat (App Opapp [Var (Short «deststringt»); Var (Short «v7»)])
                                                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                        (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                                                         Con (SOME (Short «Some»))
                                                           [Con (SOME (Long «Ast» (Short «Plit»)))
                                                              [Con (SOME (Long «Ast» (Short «Strlit»)))
                                                                 [Var (Short «v5»)]]])]]];
                                               Mat (App Opapp [Var (Short «destchart»); Var (Short «v7»)])
                                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                  (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                                                   Con (SOME (Short «Some»))
                                                     [Con (SOME (Long «Ast» (Short «Plit»)))
                                                        [Con (SOME (Long «Ast» (Short «Char»))) [Var (Short «v6»)]]])]])])]]];
                              If
                                (App Opapp
                                   [App Opapp [Var (Short «tokcheck»); Var (Short «v20»)];
                                    Con (SOME (Long «lexerProg» (Short «Underbart»))) []])
                                (Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Pany»))) []])
                                (Con (SOME (Short «None»)) [])]);
                          (Pcon (SOME (Short «::»)) [Pvar «v18»; Pvar «v17»],
                           Mat (Var (Short «v17»))
                             [(Pcon (SOME (Short «[]»)) [],
                               If
                                 (App Opapp
                                    [App Opapp [Var (Short «tokcheckl»); Var (Short «v81»)];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «lexerProg» (Short «Lbrackt»))) [];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «lexerProg» (Short «Rbrackt»))) [];
                                           Con (SOME (Short «[]»)) []]]])
                                 (Con (SOME (Short «Some»))
                                    [Con (SOME (Long «Ast» (Short «Pcon»)))
                                       [Con (SOME (Short «Some»))
                                          [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                        Con (SOME (Short «[]»)) []]])
                                 (If
                                    (App Opapp
                                       [App Opapp
                                          [Var (Short «tokcheckl»);
                                           Con (SOME (Short «::»)) [Var (Short «v20»); Con (SOME (Short «[]»)) []]];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «lexerProg» (Short «Opt»))) []; Con (SOME (Short «[]»)) []]])
                                    (Mat (App Opapp [Var (Short «ptree_opid»); Var (Short «v18»)])
                                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                        (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                                         App Opapp [Var (Short «etopat»); Var (Short «v9»)])])
                                    (Con (SOME (Short «None»)) [])));
                              (Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»],
                               Mat (Var (Short «v15»))
                                 [(Pcon (SOME (Short «[]»)) [],
                                   If
                                     (App Opapp
                                        [App Opapp
                                           [Var (Short «tokcheckl»);
                                            Con (SOME (Short «::»))
                                              [Var (Short «v20»);
                                               Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «lexerProg» (Short «Lbrackt»))) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «lexerProg» (Short «Rbrackt»))) [];
                                               Con (SOME (Short «[]»)) []]]])
                                     (Mat (App Opapp [Var (Short «ptree_plist»); Var (Short «v18»)])
                                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                         (Pcon (SOME (Short «Some»)) [Pvar «v12»],
                                          Con (SOME (Short «Some»))
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Long «List» (Short «foldr»));
                                                      Fun «v11»
                                                        (Fun «v10»
                                                           (Con (SOME (Long «Ast» (Short «Pcon»)))
                                                              [Con (SOME (Short «Some»))
                                                                 [Con (SOME (Long «Ast» (Short «Short»)))
                                                                    [Lit (StrLit «::»)]];
                                                               Con (SOME (Short «::»))
                                                                 [Var (Short «v11»);
                                                                  Con (SOME (Short «::»))
                                                                    [Var (Short «v10»); Con (SOME (Short «[]»)) []]]]))];
                                                   Con (SOME (Long «Ast» (Short «Pcon»)))
                                                     [Con (SOME (Short «Some»))
                                                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                                      Con (SOME (Short «[]»)) []]]; Var (Short «v12»)]])])
                                     (Con (SOME (Short «None»)) []));
                                  (Pcon (SOME (Short «::»)) [Pvar «v14»; Pvar «v13»],Con (SOME (Short «None»)) [])])])])])
                  (If
                     (App Equality
                        [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                         Con (SOME (Short «Inl»)) [Con (SOME (Short «Npconapp»)) []]])
                     (Mat (Var (Short «v81»))
                        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                         (Pcon (SOME (Short «::»)) [Pvar «v29»; Pvar «v28»],
                          Mat (Var (Short «v28»))
                            [(Pcon (SOME (Short «[]»)) [],
                              Mat (App Opapp [Var (Short «ptree_constructorname»); Var (Short «v29»)])
                                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                 (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                                  Con (SOME (Short «Some»))
                                    [Con (SOME (Long «Ast» (Short «Pcon»)))
                                       [Con (SOME (Short «Some»)) [Var (Short «v21»)]; Con (SOME (Short «[]»)) []]])]);
                             (Pcon (SOME (Short «::»)) [Pvar «v27»; Pvar «v26»],
                              Mat (Var (Short «v26»))
                                [(Pcon (SOME (Short «[]»)) [],
                                  Mat
                                    (App Opapp
                                       [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npconapp»)) []];
                                        Var (Short «v29»)])
                                    [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                     (Pcon (SOME (Short «Some»)) [Pvar «v23»],
                                      Mat
                                        (App Opapp
                                           [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npbase»)) []];
                                            Var (Short «v27»)])
                                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                         (Pcon (SOME (Short «Some»)) [Pvar «v22»],
                                          Con (SOME (Short «Some»))
                                            [App Opapp
                                               [App Opapp [Var (Short «papply»); Var (Short «v23»)]; Var (Short «v22»)]])])]);
                                 (Pcon (SOME (Short «::»)) [Pvar «v25»; Pvar «v24»],Con (SOME (Short «None»)) [])])])])
                     (If
                        (App Equality
                           [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                            Con (SOME (Short «Inl»)) [Con (SOME (Short «Npapp»)) []]])
                        (Mat (Var (Short «v81»))
                           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «::»)) [Pvar «v37»; Pvar «v36»],
                             Mat (Var (Short «v36»))
                               [(Pcon (SOME (Short «[]»)) [],
                                 App Opapp
                                   [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npbase»)) []];
                                    Var (Short «v37»)]);
                                (Pcon (SOME (Short «::»)) [Pvar «v35»; Pvar «v34»],
                                 Mat (Var (Short «v34»))
                                   [(Pcon (SOME (Short «[]»)) [],
                                     Mat
                                       (App Opapp
                                          [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npconapp»)) []];
                                           Var (Short «v37»)])
                                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                        (Pcon (SOME (Short «Some»)) [Pvar «v31»],
                                         Mat
                                           (App Opapp
                                              [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npbase»)) []];
                                               Var (Short «v35»)])
                                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                            (Pcon (SOME (Short «Some»)) [Pvar «v30»],
                                             Con (SOME (Short «Some»))
                                               [App Opapp
                                                  [Var (Short «maybe_handleref»);
                                                   App Opapp
                                                     [App Opapp [Var (Short «papply»); Var (Short «v31»)];
                                                      Var (Short «v30»)]]])])]);
                                    (Pcon (SOME (Short «::»)) [Pvar «v33»; Pvar «v32»],Con (SOME (Short «None»)) [])])])])
                        (If
                           (App Equality
                              [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                               Con (SOME (Short «Inl»)) [Con (SOME (Short «Npcons»)) []]])
                           (Mat (Var (Short «v81»))
                              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                               (Pcon (SOME (Short «::»)) [Pvar «v47»; Pvar «v46»],
                                Mat (Var (Short «v46»))
                                  [(Pcon (SOME (Short «[]»)) [],
                                    App Opapp
                                      [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npapp»)) []];
                                       Var (Short «v47»)]);
                                   (Pcon (SOME (Short «::»)) [Pvar «v45»; Pvar «v44»],
                                    Mat (Var (Short «v44»))
                                      [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «::»)) [Pvar «v43»; Pvar «v42»],
                                        Mat (Var (Short «v42»))
                                          [(Pcon (SOME (Short «[]»)) [],
                                            If
                                              (App Opapp
                                                 [App Opapp [Var (Short «tokcheck»); Var (Short «v45»)];
                                                  Con (SOME (Long «lexerProg» (Short «Symbolt»))) [Lit (StrLit «::»)]])
                                              (Mat
                                                 (App Opapp
                                                    [App Opapp
                                                       [Var (Short «ptree_pattern»); Con (SOME (Short «Npapp»)) []];
                                                     Var (Short «v47»)])
                                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                  (Pcon (SOME (Short «Some»)) [Pvar «v39»],
                                                   Mat
                                                     (App Opapp
                                                        [App Opapp
                                                           [Var (Short «ptree_pattern»); Con (SOME (Short «Npcons»)) []];
                                                         Var (Short «v43»)])
                                                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                      (Pcon (SOME (Short «Some»)) [Pvar «v38»],
                                                       Con (SOME (Short «Some»))
                                                         [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                            [Con (SOME (Short «Some»))
                                                               [Con (SOME (Long «Ast» (Short «Short»)))
                                                                  [Lit (StrLit «::»)]];
                                                             Con (SOME (Short «::»))
                                                               [Var (Short «v39»);
                                                                Con (SOME (Short «::»))
                                                                  [Var (Short «v38»); Con (SOME (Short «[]»)) []]]]])])])
                                              (Con (SOME (Short «None»)) []));
                                           (Pcon (SOME (Short «::»)) [Pvar «v41»; Pvar «v40»],
                                            Con (SOME (Short «None»)) [])])])])])
                           (If
                              (App Equality
                                 [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Npas»)) []]])
                              (Mat (Var (Short «v81»))
                                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «::»)) [Pvar «v57»; Pvar «v56»],
                                   Mat (Var (Short «v56»))
                                     [(Pcon (SOME (Short «[]»)) [],
                                       App Opapp
                                         [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npcons»)) []];
                                          Var (Short «v57»)]);
                                      (Pcon (SOME (Short «::»)) [Pvar «v55»; Pvar «v54»],
                                       Mat (Var (Short «v54»))
                                         [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                          (Pcon (SOME (Short «::»)) [Pvar «v53»; Pvar «v52»],
                                           Mat (Var (Short «v52»))
                                             [(Pcon (SOME (Short «[]»)) [],
                                               If
                                                 (App Opapp
                                                    [App Opapp [Var (Short «tokcheck»); Var (Short «v55»)];
                                                     Con (SOME (Long «lexerProg» (Short «Ast»))) []])
                                                 (Mat
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var (Short «ptree_pattern»); Con (SOME (Short «Npcons»)) []];
                                                        Var (Short «v53»)])
                                                    [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                     (Pcon (SOME (Short «Some»)) [Pvar «v49»],
                                                      Mat (App Opapp [Var (Short «ptree_v»); Var (Short «v57»)])
                                                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                         (Pcon (SOME (Short «Some»)) [Pvar «v48»],
                                                          Con (SOME (Short «Some»))
                                                            [Con (SOME (Long «Ast» (Short «Pas»)))
                                                               [Var (Short «v49»); Var (Short «v48»)]])])])
                                                 (Con (SOME (Short «None»)) []));
                                              (Pcon (SOME (Short «::»)) [Pvar «v51»; Pvar «v50»],
                                               Con (SOME (Short «None»)) [])])])])])
                              (If
                                 (App Equality
                                    [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                                     Con (SOME (Short «Inl»)) [Con (SOME (Short «Npattern»)) []]])
                                 (Mat (Var (Short «v81»))
                                    [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                     (Pcon (SOME (Short «::»)) [Pvar «v67»; Pvar «v66»],
                                      Mat (Var (Short «v66»))
                                        [(Pcon (SOME (Short «[]»)) [],
                                          App Opapp
                                            [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npas»)) []];
                                             Var (Short «v67»)]);
                                         (Pcon (SOME (Short «::»)) [Pvar «v65»; Pvar «v64»],
                                          Mat (Var (Short «v64»))
                                            [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                             (Pcon (SOME (Short «::»)) [Pvar «v63»; Pvar «v62»],
                                              Mat (Var (Short «v62»))
                                                [(Pcon (SOME (Short «[]»)) [],
                                                  If
                                                    (App Opapp
                                                       [App Opapp [Var (Short «tokcheck»); Var (Short «v65»)];
                                                        Con (SOME (Long «lexerProg» (Short «Colont»))) []])
                                                    (Mat
                                                       (App Opapp
                                                          [App Opapp
                                                             [Var (Short «ptree_pattern»); Con (SOME (Short «Npas»)) []];
                                                           Var (Short «v67»)])
                                                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                        (Pcon (SOME (Short «Some»)) [Pvar «v59»],
                                                         Mat
                                                           (App Opapp
                                                              [App Opapp
                                                                 [Var (Short «ptree_type»);
                                                                  Con (SOME (Short «Ntype»)) []]; Var (Short «v63»)])
                                                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                            (Pcon (SOME (Short «Some»)) [Pvar «v58»],
                                                             Con (SOME (Short «Some»))
                                                               [Con (SOME (Long «Ast» (Short «Ptannot»)))
                                                                  [Var (Short «v59»); Var (Short «v58»)]])])])
                                                    (Con (SOME (Short «None»)) []));
                                                 (Pcon (SOME (Short «::»)) [Pvar «v61»; Pvar «v60»],
                                                  Con (SOME (Short «None»)) [])])])])])
                                 (If
                                    (App Equality
                                       [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                                        Con (SOME (Short «Inl»)) [Con (SOME (Short «Nptuple»)) []]])
                                    (Mat (Var (Short «v81»))
                                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                        (Pcon (SOME (Short «::»)) [Pvar «v80»; Pvar «v79»],
                                         Mat (Var (Short «v79»))
                                           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                            (Pcon (SOME (Short «::»)) [Pvar «v78»; Pvar «v77»],
                                             Mat (Var (Short «v77»))
                                               [(Pcon (SOME (Short «[]»)) [],
                                                 If
                                                   (App Opapp
                                                      [App Opapp
                                                         [Var (Short «tokcheckl»);
                                                          Con (SOME (Short «::»))
                                                            [Var (Short «v80»);
                                                             Con (SOME (Short «::»))
                                                               [Var (Short «v78»); Con (SOME (Short «[]»)) []]]];
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Long «lexerProg» (Short «Lpart»))) [];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «lexerProg» (Short «Rpart»))) [];
                                                             Con (SOME (Short «[]»)) []]]])
                                                   (Con (SOME (Short «Some»))
                                                      [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                         [Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []]])
                                                   (Con (SOME (Short «None»)) []));
                                                (Pcon (SOME (Short «::»)) [Pvar «v76»; Pvar «v75»],
                                                 Mat (Var (Short «v75»))
                                                   [(Pcon (SOME (Short «[]»)) [],
                                                     If
                                                       (App Opapp
                                                          [App Opapp
                                                             [Var (Short «tokcheckl»);
                                                              Con (SOME (Short «::»))
                                                                [Var (Short «v80»);
                                                                 Con (SOME (Short «::»))
                                                                   [Var (Short «v76»); Con (SOME (Short «[]»)) []]]];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «lexerProg» (Short «Lpart»))) [];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «lexerProg» (Short «Rpart»))) [];
                                                                 Con (SOME (Short «[]»)) []]]])
                                                       (Mat (App Opapp [Var (Short «ptree_plist»); Var (Short «v78»)])
                                                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                           (Pcon (SOME (Short «Some»)) [Pvar «v72»],
                                                            Mat (Var (Short «v72»))
                                                              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                                               (Pcon (SOME (Short «::»)) [Pvar «v71»; Pvar «v70»],
                                                                Mat (Var (Short «v70»))
                                                                  [(Pcon (SOME (Short «[]»)) [],
                                                                    Con (SOME (Short «Some»)) [Var (Short «v71»)]);
                                                                   (Pcon (SOME (Short «::»)) [Pvar «v69»; Pvar «v68»],
                                                                    Con (SOME (Short «Some»))
                                                                      [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                                         [Con (SOME (Short «None»)) [];
                                                                          Var (Short «v72»)]])])])])
                                                       (Con (SOME (Short «None»)) []));
                                                    (Pcon (SOME (Short «::»)) [Pvar «v74»; Pvar «v73»],
                                                     Con (SOME (Short «None»)) [])])])])])
                                    (Con (SOME (Short «None»)) [])))))))))]));
     («ptree_plist»,«v15»,
      Mat (Var (Short «v15»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v14»; Pvar «v13»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v14»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Npatternlist»)) []]]]) (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v13»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «[]»)) [],
                     Mat
                       (App Opapp
                          [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npattern»)) []]; Var (Short «v12»)])
                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                         Con (SOME (Short «Some»))
                           [Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]])]);
                    (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                     Mat (Var (Short «v9»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                         Mat (Var (Short «v7»))
                           [(Pcon (SOME (Short «[]»)) [],
                             If
                               (App Opapp
                                  [App Opapp [Var (Short «tokcheck»); Var (Short «v10»)];
                                   Con (SOME (Long «lexerProg» (Short «Commat»))) []])
                               (Mat
                                  (App Opapp
                                     [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npattern»)) []];
                                      Var (Short «v12»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                    Mat (App Opapp [Var (Short «ptree_plist»); Var (Short «v8»)])
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                        Con (SOME (Short «Some»))
                                          [Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]])])])
                               (Con (SOME (Short «None»)) []));
                            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) [])])])])]))])]
    «ptree_pattern» -/
def ptree_pattern_v : v :=
  Recclosure (merge_env parserProg_env_51 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "ptree_pattern"), implode (lit "v83"),
        Fun (implode (lit "v84"))
          (Mat (Ident («namespace».Short (implode (lit "v84"))))
            [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Nd"))))
                  [Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                If
                  (App (Arith ast.Not BoolT)
                    [App Equality
                        [Con (some («namespace».Short (implode (lit "Inl"))))
                            [Ident («namespace».Short (implode (lit "v83")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "fst"))),
                              Ident («namespace».Short (implode (lit "v82")))]]])
                  (Con (some («namespace».Short (implode (lit "None")))) [])
                  (If
                    (App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v82")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Npbase")))) []]])
                    (Mat (Ident («namespace».Short (implode (lit "v81"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                          Mat (Ident («namespace».Short (implode (lit "v19"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "option_choice"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "option_choice"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "option_choice"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "option_choice"))),
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "ptree_pattern"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Nptuple"))))
                                                                          []],
                                                                    Ident («namespace».Short (implode (lit "v20")))]],
                                                            Mat
                                                              (App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "ptree_constructorname"))),
                                                                  Ident («namespace».Short (implode (lit "v20")))])
                                                              [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []),
                                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                    [Pvar (implode (lit "v2"))],
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short (implode (lit "Pcon")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]])]]],
                                                    Mat
                                                      (App Opapp
                                                        [Ident («namespace».Short (implode (lit "ptree_v"))),
                                                          Ident («namespace».Short (implode (lit "v20")))])
                                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                            [Pvar (implode (lit "v3"))],
                                                          Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Pvar")))))
                                                                [Ident («namespace».Short (implode (lit "v3")))]])]]],
                                            Mat
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "destlf"))),
                                                  Ident («namespace».Short (implode (lit "v20")))])
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v8"))],
                                                  Mat
                                                    (App Opapp
                                                      [Ident («namespace».Short (implode (lit "desttok"))),
                                                        Ident («namespace».Short (implode (lit "v8")))])
                                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                          [Pvar (implode (lit "v7"))],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "option_choice"))),
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "option_choice"))),
                                                                        Mat
                                                                          (App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "destintt"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v7")))])
                                                                          [(Pcon
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "None"))))
                                                                                [],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "None"))))
                                                                                []),
                                                                            (Pcon
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Some"))))
                                                                                [Pvar (implode (lit "v4"))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Some"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Plit")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Intlit")))))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "v4")))]]])]],
                                                                    Mat
                                                                      (App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "deststringt"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v7")))])
                                                                      [(Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "None"))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "None"))))
                                                                            []),
                                                                        (Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [Pvar (implode (lit "v5"))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Plit")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Strlit")))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5")))]]])]]],
                                                            Mat
                                                              (App Opapp
                                                                [Ident («namespace».Short (implode (lit "destchart"))),
                                                                  Ident («namespace».Short (implode (lit "v7")))])
                                                              [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []),
                                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                    [Pvar (implode (lit "v6"))],
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short (implode (lit "Plit")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Char")))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v6")))]]])]])])]]],
                                    If
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "tokcheck"))),
                                              Ident («namespace».Short (implode (lit "v20")))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "lexerProg"))
                                                («namespace».Short (implode (lit "Underbart")))))
                                            []])
                                      (Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Pany")))))
                                            []])
                                      (Con (some («namespace».Short (implode (lit "None")))) [])]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                Mat (Ident («namespace».Short (implode (lit "v17"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      If
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                                Ident («namespace».Short (implode (lit "v81")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "lexerProg"))
                                                      («namespace».Short (implode (lit "Lbrackt")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "lexerProg"))
                                                          («namespace».Short (implode (lit "Rbrackt")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                        (Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Pcon")))))
                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [Lit (StrLit (implode (lit "[]")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]])
                                        (If
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v20"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "lexerProg"))
                                                        («namespace».Short (implode (lit "Opt")))))
                                                    [],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]])
                                          (Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "ptree_opid"))),
                                                Ident («namespace».Short (implode (lit "v18")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v9"))],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "etopat"))),
                                                    Ident («namespace».Short (implode (lit "v9")))])])
                                          (Con (some («namespace».Short (implode (lit "None")))) []))),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                      Mat (Ident («namespace».Short (implode (lit "v15"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            If
                                              (App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v20"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v16"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "lexerProg"))
                                                            («namespace».Short (implode (lit "Lbrackt")))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "lexerProg"))
                                                                («namespace».Short (implode (lit "Rbrackt")))))
                                                            [],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                              (Mat
                                                (App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_plist"))),
                                                    Ident («namespace».Short (implode (lit "v18")))])
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v12"))],
                                                    Con (some («namespace».Short (implode (lit "Some"))))
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "foldr")))),
                                                                    Fun (implode (lit "v11"))
                                                                      (Fun (implode (lit "v10"))
                                                                        (Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Pcon")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Short")))))
                                                                                  [Lit (StrLit (implode (lit "::")))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v11"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v10"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]]))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Pcon")))))
                                                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [Lit (StrLit (implode (lit "[]")))]],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]],
                                                            Ident («namespace».Short (implode (lit "v12")))]])])
                                              (Con (some («namespace».Short (implode (lit "None")))) [])),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                            Con (some («namespace».Short (implode (lit "None")))) [])])])])])
                    (If
                      (App Equality
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "fst"))),
                              Ident («namespace».Short (implode (lit "v82")))],
                          Con (some («namespace».Short (implode (lit "Inl"))))
                            [Con (some («namespace».Short (implode (lit "Npconapp")))) []]])
                      (Mat (Ident («namespace».Short (implode (lit "v81"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                            Mat (Ident («namespace».Short (implode (lit "v28"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Mat
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "ptree_constructorname"))),
                                        Ident («namespace».Short (implode (lit "v29")))])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v21"))],
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Pcon")))))
                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident («namespace».Short (implode (lit "v21")))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]])]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                  Mat (Ident («namespace».Short (implode (lit "v26"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Mat
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                  Con (some («namespace».Short (implode (lit "Npconapp")))) []],
                                              Ident («namespace».Short (implode (lit "v29")))])
                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                [Pvar (implode (lit "v23"))],
                                              Mat
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                        Con (some («namespace».Short (implode (lit "Npbase")))) []],
                                                    Ident («namespace».Short (implode (lit "v27")))])
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v22"))],
                                                    Con (some («namespace».Short (implode (lit "Some"))))
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "papply"))),
                                                                Ident («namespace».Short (implode (lit "v23")))],
                                                            Ident («namespace».Short (implode (lit "v22")))]])])]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])
                      (If
                        (App Equality
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "fst"))),
                                Ident («namespace».Short (implode (lit "v82")))],
                            Con (some («namespace».Short (implode (lit "Inl"))))
                              [Con (some («namespace».Short (implode (lit "Npapp")))) []]])
                        (Mat (Ident («namespace».Short (implode (lit "v81"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                              Mat (Ident («namespace».Short (implode (lit "v36"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                            Con (some («namespace».Short (implode (lit "Npbase")))) []],
                                        Ident («namespace».Short (implode (lit "v37")))]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                    Mat (Ident («namespace».Short (implode (lit "v34"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Mat
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                    Con (some («namespace».Short (implode (lit "Npconapp")))) []],
                                                Ident («namespace».Short (implode (lit "v37")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v31"))],
                                                Mat
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                          Con (some («namespace».Short (implode (lit "Npbase")))) []],
                                                      Ident («namespace».Short (implode (lit "v35")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v30"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short (implode (lit "maybe_handleref"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident («namespace».Short (implode (lit "papply"))),
                                                                      Ident («namespace».Short (implode (lit "v31")))],
                                                                  Ident
                                                                    («namespace».Short (implode (lit "v30")))]]])])]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                                          Con (some («namespace».Short (implode (lit "None")))) [])])])])
                        (If
                          (App Equality
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "fst"))),
                                  Ident («namespace».Short (implode (lit "v82")))],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con (some («namespace».Short (implode (lit "Npcons")))) []]])
                          (Mat (Ident («namespace».Short (implode (lit "v81"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                Mat (Ident («namespace».Short (implode (lit "v46"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                              Con (some («namespace».Short (implode (lit "Npapp")))) []],
                                          Ident («namespace».Short (implode (lit "v47")))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                      Mat (Ident («namespace».Short (implode (lit "v44"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                                            Mat (Ident («namespace».Short (implode (lit "v42"))))
                                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                  If
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                            Ident («namespace».Short (implode (lit "v45")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "lexerProg"))
                                                              («namespace».Short (implode (lit "Symbolt")))))
                                                          [Lit (StrLit (implode (lit "::")))]])
                                                    (Mat
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                              Con (some («namespace».Short (implode (lit "Npapp"))))
                                                                []],
                                                          Ident («namespace».Short (implode (lit "v47")))])
                                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                            [Pvar (implode (lit "v39"))],
                                                          Mat
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "ptree_pattern"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Npcons"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v43")))])
                                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  []),
                                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                  [Pvar (implode (lit "v38"))],
                                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Pcon")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Some"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Short")))))
                                                                              [Lit (StrLit (implode (lit "::")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v39"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v38"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]]])])])
                                                    (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                                    [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                                                  Con (some («namespace».Short (implode (lit "None")))) [])])])])])
                          (If
                            (App Equality
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "fst"))),
                                    Ident («namespace».Short (implode (lit "v82")))],
                                Con (some («namespace».Short (implode (lit "Inl"))))
                                  [Con (some («namespace».Short (implode (lit "Npas")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v81"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                                  Mat (Ident («namespace».Short (implode (lit "v56"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                Con (some («namespace».Short (implode (lit "Npcons")))) []],
                                            Ident («namespace».Short (implode (lit "v57")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                                        Mat (Ident («namespace».Short (implode (lit "v54"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                                              Mat (Ident («namespace».Short (implode (lit "v52"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    If
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                              Ident («namespace».Short (implode (lit "v55")))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "lexerProg"))
                                                                («namespace».Short (implode (lit "Ast")))))
                                                            []])
                                                      (Mat
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "ptree_pattern"))),
                                                                Con (some («namespace».Short (implode (lit "Npcons"))))
                                                                  []],
                                                            Ident («namespace».Short (implode (lit "v53")))])
                                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                              [Pvar (implode (lit "v49"))],
                                                            Mat
                                                              (App Opapp
                                                                [Ident («namespace».Short (implode (lit "ptree_v"))),
                                                                  Ident («namespace».Short (implode (lit "v57")))])
                                                              [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []),
                                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                    [Pvar (implode (lit "v48"))],
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short (implode (lit "Pas")))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v49"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v48")))]])])])
                                                      (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                                                    Con (some («namespace».Short (implode (lit "None")))) [])])])])])
                            (If
                              (App Equality
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "fst"))),
                                      Ident («namespace».Short (implode (lit "v82")))],
                                  Con (some («namespace».Short (implode (lit "Inl"))))
                                    [Con (some («namespace».Short (implode (lit "Npattern")))) []]])
                              (Mat (Ident («namespace».Short (implode (lit "v81"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                                    Mat (Ident («namespace».Short (implode (lit "v66"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                  Con (some («namespace».Short (implode (lit "Npas")))) []],
                                              Ident («namespace».Short (implode (lit "v67")))]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                                          Mat (Ident («namespace».Short (implode (lit "v64"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                                                Mat (Ident («namespace».Short (implode (lit "v62"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                      If
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                                Ident («namespace».Short (implode (lit "v65")))],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "lexerProg"))
                                                                  («namespace».Short (implode (lit "Colont")))))
                                                              []])
                                                        (Mat
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "ptree_pattern"))),
                                                                  Con (some («namespace».Short (implode (lit "Npas"))))
                                                                    []],
                                                              Ident («namespace».Short (implode (lit "v67")))])
                                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                [Pvar (implode (lit "v59"))],
                                                              Mat
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "ptree_type"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Ntype"))))
                                                                          []],
                                                                    Ident («namespace».Short (implode (lit "v63")))])
                                                                [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                      [],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "None"))))
                                                                      []),
                                                                  (Pcon
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Pvar (implode (lit "v58"))],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Ptannot")))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v59"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v58")))]])])])
                                                        (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                                        [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                                                      Con (some («namespace».Short (implode (lit "None")))) [])])])])])
                              (If
                                (App Equality
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "fst"))),
                                        Ident («namespace».Short (implode (lit "v82")))],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "Nptuple")))) []]])
                                (Mat (Ident («namespace».Short (implode (lit "v81"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                                      Mat (Ident («namespace».Short (implode (lit "v79"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                                            Mat (Ident («namespace».Short (implode (lit "v77"))))
                                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                  If
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v80"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v78"))),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "lexerProg"))
                                                                  («namespace».Short (implode (lit "Lpart")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "lexerProg"))
                                                                      («namespace».Short (implode (lit "Rpart")))))
                                                                  [],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]])
                                                    (Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Pcon")))))
                                                          [Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                    (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                                    [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v75"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                        If
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Ident («namespace».Short (implode (lit "v80"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v76"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "lexerProg"))
                                                                        («namespace».Short (implode (lit "Lpart")))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "lexerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Rpart")))))
                                                                        [],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]])
                                                          (Mat
                                                            (App Opapp
                                                              [Ident («namespace».Short (implode (lit "ptree_plist"))),
                                                                Ident («namespace».Short (implode (lit "v78")))])
                                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  []),
                                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                  [Pvar (implode (lit "v72"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v72"))))
                                                                  [(Pcon (some («namespace».Short (implode (lit "[]"))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        []),
                                                                    (Pcon
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Pvar (implode (lit "v71")),
                                                                          Pvar (implode (lit "v70"))],
                                                                      Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v70"))))
                                                                        [(Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v71")))]),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Pvar (implode (lit "v69")),
                                                                                Pvar (implode (lit "v68"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Pcon")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "None"))))
                                                                                      [],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v72")))]])])])])
                                                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                                          [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                                        Con (some («namespace».Short (implode (lit "None"))))
                                                          [])])])])])
                                (Con (some («namespace».Short (implode (lit "None")))) [])))))))))])),
      (implode (lit "ptree_plist"), implode (lit "v15"),
        Mat (Ident («namespace».Short (implode (lit "v15"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              If
                (App (Arith ast.Not BoolT)
                  [App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v14")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Npatternlist")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Mat (Ident («namespace».Short (implode (lit "v13"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Mat (Ident («namespace».Short (implode (lit "v11"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Mat
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                      Con (some («namespace».Short (implode (lit "Npattern")))) []],
                                  Ident («namespace».Short (implode (lit "v12")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                            Mat (Ident («namespace».Short (implode (lit "v9"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        If
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "lexerProg"))
                                                    («namespace».Short (implode (lit "Commat")))))
                                                []])
                                          (Mat
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                    Con (some («namespace».Short (implode (lit "Npattern")))) []],
                                                Ident («namespace».Short (implode (lit "v12")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v4"))],
                                                Mat
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "ptree_plist"))),
                                                      Ident («namespace».Short (implode (lit "v8")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v3"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v4"))),
                                                              Ident («namespace».Short (implode (lit "v3")))]])])])
                                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])]))])]
    (implode (lit "ptree_pattern"))

/- HOL4: ptree_plist_v =
  Recclosure (merge_env parserProg_env_51 (merge_env lexerProg_env_24 init_env))
    [(«ptree_pattern»,«v83»,
      Fun «v84»
        (Mat (Var (Short «v84»))
           [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Nd»)) [Pvar «v82»; Pvar «v81»],
             If
               (App (Arith Not BoolT)
                  [App Equality
                     [Con (SOME (Short «Inl»)) [Var (Short «v83»)]; App Opapp [Var (Short «fst»); Var (Short «v82»)]]])
               (Con (SOME (Short «None»)) [])
               (If
                  (App Equality
                     [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                      Con (SOME (Short «Inl»)) [Con (SOME (Short «Npbase»)) []]])
                  (Mat (Var (Short «v81»))
                     [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «::»)) [Pvar «v20»; Pvar «v19»],
                       Mat (Var (Short «v19»))
                         [(Pcon (SOME (Short «[]»)) [],
                           App Opapp
                             [App Opapp
                                [Var (Short «option_choice»);
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «option_choice»);
                                       App Opapp
                                         [App Opapp
                                            [Var (Short «option_choice»);
                                             App Opapp
                                               [App Opapp
                                                  [Var (Short «option_choice»);
                                                   App Opapp
                                                     [App Opapp
                                                        [Var (Short «ptree_pattern»); Con (SOME (Short «Nptuple»)) []];
                                                      Var (Short «v20»)]];
                                                Mat (App Opapp [Var (Short «ptree_constructorname»); Var (Short «v20»)])
                                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                   (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                                    Con (SOME (Short «Some»))
                                                      [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                         [Con (SOME (Short «Some»)) [Var (Short «v2»)];
                                                          Con (SOME (Short «[]»)) []]])]]];
                                          Mat (App Opapp [Var (Short «ptree_v»); Var (Short «v20»)])
                                            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                             (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                              Con (SOME (Short «Some»))
                                                [Con (SOME (Long «Ast» (Short «Pvar»))) [Var (Short «v3»)]])]]];
                                    Mat (App Opapp [Var (Short «destlf»); Var (Short «v20»)])
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v8»],
                                        Mat (App Opapp [Var (Short «desttok»); Var (Short «v8»)])
                                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                           (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «option_choice»);
                                                  App Opapp
                                                    [App Opapp
                                                       [Var (Short «option_choice»);
                                                        Mat (App Opapp [Var (Short «destintt»); Var (Short «v7»)])
                                                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                           (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                                            Con (SOME (Short «Some»))
                                                              [Con (SOME (Long «Ast» (Short «Plit»)))
                                                                 [Con (SOME (Long «Ast» (Short «Intlit»)))
                                                                    [Var (Short «v4»)]]])]];
                                                     Mat (App Opapp [Var (Short «deststringt»); Var (Short «v7»)])
                                                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                        (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                                                         Con (SOME (Short «Some»))
                                                           [Con (SOME (Long «Ast» (Short «Plit»)))
                                                              [Con (SOME (Long «Ast» (Short «Strlit»)))
                                                                 [Var (Short «v5»)]]])]]];
                                               Mat (App Opapp [Var (Short «destchart»); Var (Short «v7»)])
                                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                  (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                                                   Con (SOME (Short «Some»))
                                                     [Con (SOME (Long «Ast» (Short «Plit»)))
                                                        [Con (SOME (Long «Ast» (Short «Char»))) [Var (Short «v6»)]]])]])])]]];
                              If
                                (App Opapp
                                   [App Opapp [Var (Short «tokcheck»); Var (Short «v20»)];
                                    Con (SOME (Long «lexerProg» (Short «Underbart»))) []])
                                (Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Pany»))) []])
                                (Con (SOME (Short «None»)) [])]);
                          (Pcon (SOME (Short «::»)) [Pvar «v18»; Pvar «v17»],
                           Mat (Var (Short «v17»))
                             [(Pcon (SOME (Short «[]»)) [],
                               If
                                 (App Opapp
                                    [App Opapp [Var (Short «tokcheckl»); Var (Short «v81»)];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «lexerProg» (Short «Lbrackt»))) [];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «lexerProg» (Short «Rbrackt»))) [];
                                           Con (SOME (Short «[]»)) []]]])
                                 (Con (SOME (Short «Some»))
                                    [Con (SOME (Long «Ast» (Short «Pcon»)))
                                       [Con (SOME (Short «Some»))
                                          [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                        Con (SOME (Short «[]»)) []]])
                                 (If
                                    (App Opapp
                                       [App Opapp
                                          [Var (Short «tokcheckl»);
                                           Con (SOME (Short «::»)) [Var (Short «v20»); Con (SOME (Short «[]»)) []]];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «lexerProg» (Short «Opt»))) []; Con (SOME (Short «[]»)) []]])
                                    (Mat (App Opapp [Var (Short «ptree_opid»); Var (Short «v18»)])
                                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                        (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                                         App Opapp [Var (Short «etopat»); Var (Short «v9»)])])
                                    (Con (SOME (Short «None»)) [])));
                              (Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»],
                               Mat (Var (Short «v15»))
                                 [(Pcon (SOME (Short «[]»)) [],
                                   If
                                     (App Opapp
                                        [App Opapp
                                           [Var (Short «tokcheckl»);
                                            Con (SOME (Short «::»))
                                              [Var (Short «v20»);
                                               Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «lexerProg» (Short «Lbrackt»))) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «lexerProg» (Short «Rbrackt»))) [];
                                               Con (SOME (Short «[]»)) []]]])
                                     (Mat (App Opapp [Var (Short «ptree_plist»); Var (Short «v18»)])
                                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                         (Pcon (SOME (Short «Some»)) [Pvar «v12»],
                                          Con (SOME (Short «Some»))
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Long «List» (Short «foldr»));
                                                      Fun «v11»
                                                        (Fun «v10»
                                                           (Con (SOME (Long «Ast» (Short «Pcon»)))
                                                              [Con (SOME (Short «Some»))
                                                                 [Con (SOME (Long «Ast» (Short «Short»)))
                                                                    [Lit (StrLit «::»)]];
                                                               Con (SOME (Short «::»))
                                                                 [Var (Short «v11»);
                                                                  Con (SOME (Short «::»))
                                                                    [Var (Short «v10»); Con (SOME (Short «[]»)) []]]]))];
                                                   Con (SOME (Long «Ast» (Short «Pcon»)))
                                                     [Con (SOME (Short «Some»))
                                                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                                      Con (SOME (Short «[]»)) []]]; Var (Short «v12»)]])])
                                     (Con (SOME (Short «None»)) []));
                                  (Pcon (SOME (Short «::»)) [Pvar «v14»; Pvar «v13»],Con (SOME (Short «None»)) [])])])])])
                  (If
                     (App Equality
                        [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                         Con (SOME (Short «Inl»)) [Con (SOME (Short «Npconapp»)) []]])
                     (Mat (Var (Short «v81»))
                        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                         (Pcon (SOME (Short «::»)) [Pvar «v29»; Pvar «v28»],
                          Mat (Var (Short «v28»))
                            [(Pcon (SOME (Short «[]»)) [],
                              Mat (App Opapp [Var (Short «ptree_constructorname»); Var (Short «v29»)])
                                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                 (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                                  Con (SOME (Short «Some»))
                                    [Con (SOME (Long «Ast» (Short «Pcon»)))
                                       [Con (SOME (Short «Some»)) [Var (Short «v21»)]; Con (SOME (Short «[]»)) []]])]);
                             (Pcon (SOME (Short «::»)) [Pvar «v27»; Pvar «v26»],
                              Mat (Var (Short «v26»))
                                [(Pcon (SOME (Short «[]»)) [],
                                  Mat
                                    (App Opapp
                                       [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npconapp»)) []];
                                        Var (Short «v29»)])
                                    [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                     (Pcon (SOME (Short «Some»)) [Pvar «v23»],
                                      Mat
                                        (App Opapp
                                           [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npbase»)) []];
                                            Var (Short «v27»)])
                                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                         (Pcon (SOME (Short «Some»)) [Pvar «v22»],
                                          Con (SOME (Short «Some»))
                                            [App Opapp
                                               [App Opapp [Var (Short «papply»); Var (Short «v23»)]; Var (Short «v22»)]])])]);
                                 (Pcon (SOME (Short «::»)) [Pvar «v25»; Pvar «v24»],Con (SOME (Short «None»)) [])])])])
                     (If
                        (App Equality
                           [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                            Con (SOME (Short «Inl»)) [Con (SOME (Short «Npapp»)) []]])
                        (Mat (Var (Short «v81»))
                           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «::»)) [Pvar «v37»; Pvar «v36»],
                             Mat (Var (Short «v36»))
                               [(Pcon (SOME (Short «[]»)) [],
                                 App Opapp
                                   [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npbase»)) []];
                                    Var (Short «v37»)]);
                                (Pcon (SOME (Short «::»)) [Pvar «v35»; Pvar «v34»],
                                 Mat (Var (Short «v34»))
                                   [(Pcon (SOME (Short «[]»)) [],
                                     Mat
                                       (App Opapp
                                          [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npconapp»)) []];
                                           Var (Short «v37»)])
                                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                        (Pcon (SOME (Short «Some»)) [Pvar «v31»],
                                         Mat
                                           (App Opapp
                                              [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npbase»)) []];
                                               Var (Short «v35»)])
                                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                            (Pcon (SOME (Short «Some»)) [Pvar «v30»],
                                             Con (SOME (Short «Some»))
                                               [App Opapp
                                                  [Var (Short «maybe_handleref»);
                                                   App Opapp
                                                     [App Opapp [Var (Short «papply»); Var (Short «v31»)];
                                                      Var (Short «v30»)]]])])]);
                                    (Pcon (SOME (Short «::»)) [Pvar «v33»; Pvar «v32»],Con (SOME (Short «None»)) [])])])])
                        (If
                           (App Equality
                              [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                               Con (SOME (Short «Inl»)) [Con (SOME (Short «Npcons»)) []]])
                           (Mat (Var (Short «v81»))
                              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                               (Pcon (SOME (Short «::»)) [Pvar «v47»; Pvar «v46»],
                                Mat (Var (Short «v46»))
                                  [(Pcon (SOME (Short «[]»)) [],
                                    App Opapp
                                      [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npapp»)) []];
                                       Var (Short «v47»)]);
                                   (Pcon (SOME (Short «::»)) [Pvar «v45»; Pvar «v44»],
                                    Mat (Var (Short «v44»))
                                      [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «::»)) [Pvar «v43»; Pvar «v42»],
                                        Mat (Var (Short «v42»))
                                          [(Pcon (SOME (Short «[]»)) [],
                                            If
                                              (App Opapp
                                                 [App Opapp [Var (Short «tokcheck»); Var (Short «v45»)];
                                                  Con (SOME (Long «lexerProg» (Short «Symbolt»))) [Lit (StrLit «::»)]])
                                              (Mat
                                                 (App Opapp
                                                    [App Opapp
                                                       [Var (Short «ptree_pattern»); Con (SOME (Short «Npapp»)) []];
                                                     Var (Short «v47»)])
                                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                  (Pcon (SOME (Short «Some»)) [Pvar «v39»],
                                                   Mat
                                                     (App Opapp
                                                        [App Opapp
                                                           [Var (Short «ptree_pattern»); Con (SOME (Short «Npcons»)) []];
                                                         Var (Short «v43»)])
                                                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                      (Pcon (SOME (Short «Some»)) [Pvar «v38»],
                                                       Con (SOME (Short «Some»))
                                                         [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                            [Con (SOME (Short «Some»))
                                                               [Con (SOME (Long «Ast» (Short «Short»)))
                                                                  [Lit (StrLit «::»)]];
                                                             Con (SOME (Short «::»))
                                                               [Var (Short «v39»);
                                                                Con (SOME (Short «::»))
                                                                  [Var (Short «v38»); Con (SOME (Short «[]»)) []]]]])])])
                                              (Con (SOME (Short «None»)) []));
                                           (Pcon (SOME (Short «::»)) [Pvar «v41»; Pvar «v40»],
                                            Con (SOME (Short «None»)) [])])])])])
                           (If
                              (App Equality
                                 [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Npas»)) []]])
                              (Mat (Var (Short «v81»))
                                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «::»)) [Pvar «v57»; Pvar «v56»],
                                   Mat (Var (Short «v56»))
                                     [(Pcon (SOME (Short «[]»)) [],
                                       App Opapp
                                         [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npcons»)) []];
                                          Var (Short «v57»)]);
                                      (Pcon (SOME (Short «::»)) [Pvar «v55»; Pvar «v54»],
                                       Mat (Var (Short «v54»))
                                         [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                          (Pcon (SOME (Short «::»)) [Pvar «v53»; Pvar «v52»],
                                           Mat (Var (Short «v52»))
                                             [(Pcon (SOME (Short «[]»)) [],
                                               If
                                                 (App Opapp
                                                    [App Opapp [Var (Short «tokcheck»); Var (Short «v55»)];
                                                     Con (SOME (Long «lexerProg» (Short «Ast»))) []])
                                                 (Mat
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var (Short «ptree_pattern»); Con (SOME (Short «Npcons»)) []];
                                                        Var (Short «v53»)])
                                                    [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                     (Pcon (SOME (Short «Some»)) [Pvar «v49»],
                                                      Mat (App Opapp [Var (Short «ptree_v»); Var (Short «v57»)])
                                                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                         (Pcon (SOME (Short «Some»)) [Pvar «v48»],
                                                          Con (SOME (Short «Some»))
                                                            [Con (SOME (Long «Ast» (Short «Pas»)))
                                                               [Var (Short «v49»); Var (Short «v48»)]])])])
                                                 (Con (SOME (Short «None»)) []));
                                              (Pcon (SOME (Short «::»)) [Pvar «v51»; Pvar «v50»],
                                               Con (SOME (Short «None»)) [])])])])])
                              (If
                                 (App Equality
                                    [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                                     Con (SOME (Short «Inl»)) [Con (SOME (Short «Npattern»)) []]])
                                 (Mat (Var (Short «v81»))
                                    [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                     (Pcon (SOME (Short «::»)) [Pvar «v67»; Pvar «v66»],
                                      Mat (Var (Short «v66»))
                                        [(Pcon (SOME (Short «[]»)) [],
                                          App Opapp
                                            [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npas»)) []];
                                             Var (Short «v67»)]);
                                         (Pcon (SOME (Short «::»)) [Pvar «v65»; Pvar «v64»],
                                          Mat (Var (Short «v64»))
                                            [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                             (Pcon (SOME (Short «::»)) [Pvar «v63»; Pvar «v62»],
                                              Mat (Var (Short «v62»))
                                                [(Pcon (SOME (Short «[]»)) [],
                                                  If
                                                    (App Opapp
                                                       [App Opapp [Var (Short «tokcheck»); Var (Short «v65»)];
                                                        Con (SOME (Long «lexerProg» (Short «Colont»))) []])
                                                    (Mat
                                                       (App Opapp
                                                          [App Opapp
                                                             [Var (Short «ptree_pattern»); Con (SOME (Short «Npas»)) []];
                                                           Var (Short «v67»)])
                                                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                        (Pcon (SOME (Short «Some»)) [Pvar «v59»],
                                                         Mat
                                                           (App Opapp
                                                              [App Opapp
                                                                 [Var (Short «ptree_type»);
                                                                  Con (SOME (Short «Ntype»)) []]; Var (Short «v63»)])
                                                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                            (Pcon (SOME (Short «Some»)) [Pvar «v58»],
                                                             Con (SOME (Short «Some»))
                                                               [Con (SOME (Long «Ast» (Short «Ptannot»)))
                                                                  [Var (Short «v59»); Var (Short «v58»)]])])])
                                                    (Con (SOME (Short «None»)) []));
                                                 (Pcon (SOME (Short «::»)) [Pvar «v61»; Pvar «v60»],
                                                  Con (SOME (Short «None»)) [])])])])])
                                 (If
                                    (App Equality
                                       [App Opapp [Var (Short «fst»); Var (Short «v82»)];
                                        Con (SOME (Short «Inl»)) [Con (SOME (Short «Nptuple»)) []]])
                                    (Mat (Var (Short «v81»))
                                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                        (Pcon (SOME (Short «::»)) [Pvar «v80»; Pvar «v79»],
                                         Mat (Var (Short «v79»))
                                           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                            (Pcon (SOME (Short «::»)) [Pvar «v78»; Pvar «v77»],
                                             Mat (Var (Short «v77»))
                                               [(Pcon (SOME (Short «[]»)) [],
                                                 If
                                                   (App Opapp
                                                      [App Opapp
                                                         [Var (Short «tokcheckl»);
                                                          Con (SOME (Short «::»))
                                                            [Var (Short «v80»);
                                                             Con (SOME (Short «::»))
                                                               [Var (Short «v78»); Con (SOME (Short «[]»)) []]]];
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Long «lexerProg» (Short «Lpart»))) [];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «lexerProg» (Short «Rpart»))) [];
                                                             Con (SOME (Short «[]»)) []]]])
                                                   (Con (SOME (Short «Some»))
                                                      [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                         [Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []]])
                                                   (Con (SOME (Short «None»)) []));
                                                (Pcon (SOME (Short «::»)) [Pvar «v76»; Pvar «v75»],
                                                 Mat (Var (Short «v75»))
                                                   [(Pcon (SOME (Short «[]»)) [],
                                                     If
                                                       (App Opapp
                                                          [App Opapp
                                                             [Var (Short «tokcheckl»);
                                                              Con (SOME (Short «::»))
                                                                [Var (Short «v80»);
                                                                 Con (SOME (Short «::»))
                                                                   [Var (Short «v76»); Con (SOME (Short «[]»)) []]]];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «lexerProg» (Short «Lpart»))) [];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «lexerProg» (Short «Rpart»))) [];
                                                                 Con (SOME (Short «[]»)) []]]])
                                                       (Mat (App Opapp [Var (Short «ptree_plist»); Var (Short «v78»)])
                                                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                           (Pcon (SOME (Short «Some»)) [Pvar «v72»],
                                                            Mat (Var (Short «v72»))
                                                              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                                               (Pcon (SOME (Short «::»)) [Pvar «v71»; Pvar «v70»],
                                                                Mat (Var (Short «v70»))
                                                                  [(Pcon (SOME (Short «[]»)) [],
                                                                    Con (SOME (Short «Some»)) [Var (Short «v71»)]);
                                                                   (Pcon (SOME (Short «::»)) [Pvar «v69»; Pvar «v68»],
                                                                    Con (SOME (Short «Some»))
                                                                      [Con (SOME (Long «Ast» (Short «Pcon»)))
                                                                         [Con (SOME (Short «None»)) [];
                                                                          Var (Short «v72»)]])])])])
                                                       (Con (SOME (Short «None»)) []));
                                                    (Pcon (SOME (Short «::»)) [Pvar «v74»; Pvar «v73»],
                                                     Con (SOME (Short «None»)) [])])])])])
                                    (Con (SOME (Short «None»)) [])))))))))]));
     («ptree_plist»,«v15»,
      Mat (Var (Short «v15»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v14»; Pvar «v13»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v14»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Npatternlist»)) []]]]) (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v13»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «[]»)) [],
                     Mat
                       (App Opapp
                          [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npattern»)) []]; Var (Short «v12»)])
                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                         Con (SOME (Short «Some»))
                           [Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]])]);
                    (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                     Mat (Var (Short «v9»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                         Mat (Var (Short «v7»))
                           [(Pcon (SOME (Short «[]»)) [],
                             If
                               (App Opapp
                                  [App Opapp [Var (Short «tokcheck»); Var (Short «v10»)];
                                   Con (SOME (Long «lexerProg» (Short «Commat»))) []])
                               (Mat
                                  (App Opapp
                                     [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npattern»)) []];
                                      Var (Short «v12»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                    Mat (App Opapp [Var (Short «ptree_plist»); Var (Short «v8»)])
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                        Con (SOME (Short «Some»))
                                          [Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]])])])
                               (Con (SOME (Short «None»)) []));
                            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) [])])])])]))])]
    «ptree_plist» -/
def ptree_plist_v : v :=
  Recclosure (merge_env parserProg_env_51 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "ptree_pattern"), implode (lit "v83"),
        Fun (implode (lit "v84"))
          (Mat (Ident («namespace».Short (implode (lit "v84"))))
            [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Nd"))))
                  [Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                If
                  (App (Arith ast.Not BoolT)
                    [App Equality
                        [Con (some («namespace».Short (implode (lit "Inl"))))
                            [Ident («namespace».Short (implode (lit "v83")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "fst"))),
                              Ident («namespace».Short (implode (lit "v82")))]]])
                  (Con (some («namespace».Short (implode (lit "None")))) [])
                  (If
                    (App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v82")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Npbase")))) []]])
                    (Mat (Ident («namespace».Short (implode (lit "v81"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                          Mat (Ident («namespace».Short (implode (lit "v19"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "option_choice"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "option_choice"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "option_choice"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "option_choice"))),
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "ptree_pattern"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Nptuple"))))
                                                                          []],
                                                                    Ident («namespace».Short (implode (lit "v20")))]],
                                                            Mat
                                                              (App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "ptree_constructorname"))),
                                                                  Ident («namespace».Short (implode (lit "v20")))])
                                                              [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []),
                                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                    [Pvar (implode (lit "v2"))],
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short (implode (lit "Pcon")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]])]]],
                                                    Mat
                                                      (App Opapp
                                                        [Ident («namespace».Short (implode (lit "ptree_v"))),
                                                          Ident («namespace».Short (implode (lit "v20")))])
                                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                            [Pvar (implode (lit "v3"))],
                                                          Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Pvar")))))
                                                                [Ident («namespace».Short (implode (lit "v3")))]])]]],
                                            Mat
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "destlf"))),
                                                  Ident («namespace».Short (implode (lit "v20")))])
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v8"))],
                                                  Mat
                                                    (App Opapp
                                                      [Ident («namespace».Short (implode (lit "desttok"))),
                                                        Ident («namespace».Short (implode (lit "v8")))])
                                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                          [Pvar (implode (lit "v7"))],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "option_choice"))),
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "option_choice"))),
                                                                        Mat
                                                                          (App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "destintt"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v7")))])
                                                                          [(Pcon
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "None"))))
                                                                                [],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "None"))))
                                                                                []),
                                                                            (Pcon
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Some"))))
                                                                                [Pvar (implode (lit "v4"))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Some"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Plit")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Intlit")))))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "v4")))]]])]],
                                                                    Mat
                                                                      (App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "deststringt"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v7")))])
                                                                      [(Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "None"))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "None"))))
                                                                            []),
                                                                        (Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [Pvar (implode (lit "v5"))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Plit")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Strlit")))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5")))]]])]]],
                                                            Mat
                                                              (App Opapp
                                                                [Ident («namespace».Short (implode (lit "destchart"))),
                                                                  Ident («namespace».Short (implode (lit "v7")))])
                                                              [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []),
                                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                    [Pvar (implode (lit "v6"))],
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short (implode (lit "Plit")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Char")))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v6")))]]])]])])]]],
                                    If
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "tokcheck"))),
                                              Ident («namespace».Short (implode (lit "v20")))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "lexerProg"))
                                                («namespace».Short (implode (lit "Underbart")))))
                                            []])
                                      (Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Pany")))))
                                            []])
                                      (Con (some («namespace».Short (implode (lit "None")))) [])]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                Mat (Ident («namespace».Short (implode (lit "v17"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      If
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                                Ident («namespace».Short (implode (lit "v81")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "lexerProg"))
                                                      («namespace».Short (implode (lit "Lbrackt")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "lexerProg"))
                                                          («namespace».Short (implode (lit "Rbrackt")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                        (Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Pcon")))))
                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [Lit (StrLit (implode (lit "[]")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]])
                                        (If
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v20"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "lexerProg"))
                                                        («namespace».Short (implode (lit "Opt")))))
                                                    [],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]])
                                          (Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "ptree_opid"))),
                                                Ident («namespace».Short (implode (lit "v18")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v9"))],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "etopat"))),
                                                    Ident («namespace».Short (implode (lit "v9")))])])
                                          (Con (some («namespace».Short (implode (lit "None")))) []))),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                      Mat (Ident («namespace».Short (implode (lit "v15"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            If
                                              (App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v20"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v16"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "lexerProg"))
                                                            («namespace».Short (implode (lit "Lbrackt")))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "lexerProg"))
                                                                («namespace».Short (implode (lit "Rbrackt")))))
                                                            [],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                              (Mat
                                                (App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_plist"))),
                                                    Ident («namespace».Short (implode (lit "v18")))])
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v12"))],
                                                    Con (some («namespace».Short (implode (lit "Some"))))
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "foldr")))),
                                                                    Fun (implode (lit "v11"))
                                                                      (Fun (implode (lit "v10"))
                                                                        (Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Pcon")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Short")))))
                                                                                  [Lit (StrLit (implode (lit "::")))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v11"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v10"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]]))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Pcon")))))
                                                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [Lit (StrLit (implode (lit "[]")))]],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]],
                                                            Ident («namespace».Short (implode (lit "v12")))]])])
                                              (Con (some («namespace».Short (implode (lit "None")))) [])),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                            Con (some («namespace».Short (implode (lit "None")))) [])])])])])
                    (If
                      (App Equality
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "fst"))),
                              Ident («namespace».Short (implode (lit "v82")))],
                          Con (some («namespace».Short (implode (lit "Inl"))))
                            [Con (some («namespace».Short (implode (lit "Npconapp")))) []]])
                      (Mat (Ident («namespace».Short (implode (lit "v81"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                            Mat (Ident («namespace».Short (implode (lit "v28"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Mat
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "ptree_constructorname"))),
                                        Ident («namespace».Short (implode (lit "v29")))])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v21"))],
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Pcon")))))
                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident («namespace».Short (implode (lit "v21")))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]])]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                  Mat (Ident («namespace».Short (implode (lit "v26"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Mat
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                  Con (some («namespace».Short (implode (lit "Npconapp")))) []],
                                              Ident («namespace».Short (implode (lit "v29")))])
                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                [Pvar (implode (lit "v23"))],
                                              Mat
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                        Con (some («namespace».Short (implode (lit "Npbase")))) []],
                                                    Ident («namespace».Short (implode (lit "v27")))])
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v22"))],
                                                    Con (some («namespace».Short (implode (lit "Some"))))
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "papply"))),
                                                                Ident («namespace».Short (implode (lit "v23")))],
                                                            Ident («namespace».Short (implode (lit "v22")))]])])]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])
                      (If
                        (App Equality
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "fst"))),
                                Ident («namespace».Short (implode (lit "v82")))],
                            Con (some («namespace».Short (implode (lit "Inl"))))
                              [Con (some («namespace».Short (implode (lit "Npapp")))) []]])
                        (Mat (Ident («namespace».Short (implode (lit "v81"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                              Mat (Ident («namespace».Short (implode (lit "v36"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                            Con (some («namespace».Short (implode (lit "Npbase")))) []],
                                        Ident («namespace».Short (implode (lit "v37")))]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                    Mat (Ident («namespace».Short (implode (lit "v34"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Mat
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                    Con (some («namespace».Short (implode (lit "Npconapp")))) []],
                                                Ident («namespace».Short (implode (lit "v37")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v31"))],
                                                Mat
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                          Con (some («namespace».Short (implode (lit "Npbase")))) []],
                                                      Ident («namespace».Short (implode (lit "v35")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v30"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short (implode (lit "maybe_handleref"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident («namespace».Short (implode (lit "papply"))),
                                                                      Ident («namespace».Short (implode (lit "v31")))],
                                                                  Ident
                                                                    («namespace».Short (implode (lit "v30")))]]])])]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                                          Con (some («namespace».Short (implode (lit "None")))) [])])])])
                        (If
                          (App Equality
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "fst"))),
                                  Ident («namespace».Short (implode (lit "v82")))],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con (some («namespace».Short (implode (lit "Npcons")))) []]])
                          (Mat (Ident («namespace».Short (implode (lit "v81"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                Mat (Ident («namespace».Short (implode (lit "v46"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                              Con (some («namespace».Short (implode (lit "Npapp")))) []],
                                          Ident («namespace».Short (implode (lit "v47")))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                      Mat (Ident («namespace».Short (implode (lit "v44"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                                            Mat (Ident («namespace».Short (implode (lit "v42"))))
                                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                  If
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                            Ident («namespace».Short (implode (lit "v45")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "lexerProg"))
                                                              («namespace».Short (implode (lit "Symbolt")))))
                                                          [Lit (StrLit (implode (lit "::")))]])
                                                    (Mat
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                              Con (some («namespace».Short (implode (lit "Npapp"))))
                                                                []],
                                                          Ident («namespace».Short (implode (lit "v47")))])
                                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                            [Pvar (implode (lit "v39"))],
                                                          Mat
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "ptree_pattern"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Npcons"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v43")))])
                                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  []),
                                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                  [Pvar (implode (lit "v38"))],
                                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Pcon")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Some"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Short")))))
                                                                              [Lit (StrLit (implode (lit "::")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v39"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v38"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]]])])])
                                                    (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                                    [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                                                  Con (some («namespace».Short (implode (lit "None")))) [])])])])])
                          (If
                            (App Equality
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "fst"))),
                                    Ident («namespace».Short (implode (lit "v82")))],
                                Con (some («namespace».Short (implode (lit "Inl"))))
                                  [Con (some («namespace».Short (implode (lit "Npas")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v81"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                                  Mat (Ident («namespace».Short (implode (lit "v56"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                Con (some («namespace».Short (implode (lit "Npcons")))) []],
                                            Ident («namespace».Short (implode (lit "v57")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                                        Mat (Ident («namespace».Short (implode (lit "v54"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                                              Mat (Ident («namespace».Short (implode (lit "v52"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    If
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                              Ident («namespace».Short (implode (lit "v55")))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "lexerProg"))
                                                                («namespace».Short (implode (lit "Ast")))))
                                                            []])
                                                      (Mat
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "ptree_pattern"))),
                                                                Con (some («namespace».Short (implode (lit "Npcons"))))
                                                                  []],
                                                            Ident («namespace».Short (implode (lit "v53")))])
                                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                              [Pvar (implode (lit "v49"))],
                                                            Mat
                                                              (App Opapp
                                                                [Ident («namespace».Short (implode (lit "ptree_v"))),
                                                                  Ident («namespace».Short (implode (lit "v57")))])
                                                              [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []),
                                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                    [Pvar (implode (lit "v48"))],
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short (implode (lit "Pas")))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v49"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v48")))]])])])
                                                      (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                                                    Con (some («namespace».Short (implode (lit "None")))) [])])])])])
                            (If
                              (App Equality
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "fst"))),
                                      Ident («namespace».Short (implode (lit "v82")))],
                                  Con (some («namespace».Short (implode (lit "Inl"))))
                                    [Con (some («namespace».Short (implode (lit "Npattern")))) []]])
                              (Mat (Ident («namespace».Short (implode (lit "v81"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                                    Mat (Ident («namespace».Short (implode (lit "v66"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                  Con (some («namespace».Short (implode (lit "Npas")))) []],
                                              Ident («namespace».Short (implode (lit "v67")))]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                                          Mat (Ident («namespace».Short (implode (lit "v64"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                                                Mat (Ident («namespace».Short (implode (lit "v62"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                      If
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                                Ident («namespace».Short (implode (lit "v65")))],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "lexerProg"))
                                                                  («namespace».Short (implode (lit "Colont")))))
                                                              []])
                                                        (Mat
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "ptree_pattern"))),
                                                                  Con (some («namespace».Short (implode (lit "Npas"))))
                                                                    []],
                                                              Ident («namespace».Short (implode (lit "v67")))])
                                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                [Pvar (implode (lit "v59"))],
                                                              Mat
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "ptree_type"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Ntype"))))
                                                                          []],
                                                                    Ident («namespace».Short (implode (lit "v63")))])
                                                                [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                      [],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "None"))))
                                                                      []),
                                                                  (Pcon
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Pvar (implode (lit "v58"))],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Ptannot")))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v59"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v58")))]])])])
                                                        (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                                        [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                                                      Con (some («namespace».Short (implode (lit "None")))) [])])])])])
                              (If
                                (App Equality
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "fst"))),
                                        Ident («namespace».Short (implode (lit "v82")))],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "Nptuple")))) []]])
                                (Mat (Ident («namespace».Short (implode (lit "v81"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                                      Mat (Ident («namespace».Short (implode (lit "v79"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                                            Mat (Ident («namespace».Short (implode (lit "v77"))))
                                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                  If
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v80"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v78"))),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "lexerProg"))
                                                                  («namespace».Short (implode (lit "Lpart")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "lexerProg"))
                                                                      («namespace».Short (implode (lit "Rpart")))))
                                                                  [],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]])
                                                    (Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Pcon")))))
                                                          [Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                    (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                                    [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v75"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                        If
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Ident («namespace».Short (implode (lit "v80"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v76"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "lexerProg"))
                                                                        («namespace».Short (implode (lit "Lpart")))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "lexerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Rpart")))))
                                                                        [],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]])
                                                          (Mat
                                                            (App Opapp
                                                              [Ident («namespace».Short (implode (lit "ptree_plist"))),
                                                                Ident («namespace».Short (implode (lit "v78")))])
                                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  []),
                                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                  [Pvar (implode (lit "v72"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v72"))))
                                                                  [(Pcon (some («namespace».Short (implode (lit "[]"))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        []),
                                                                    (Pcon
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Pvar (implode (lit "v71")),
                                                                          Pvar (implode (lit "v70"))],
                                                                      Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v70"))))
                                                                        [(Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v71")))]),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Pvar (implode (lit "v69")),
                                                                                Pvar (implode (lit "v68"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Pcon")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "None"))))
                                                                                      [],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v72")))]])])])])
                                                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                                          [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                                        Con (some («namespace».Short (implode (lit "None"))))
                                                          [])])])])])
                                (Con (some («namespace».Short (implode (lit "None")))) [])))))))))])),
      (implode (lit "ptree_plist"), implode (lit "v15"),
        Mat (Ident («namespace».Short (implode (lit "v15"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              If
                (App (Arith ast.Not BoolT)
                  [App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v14")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Npatternlist")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Mat (Ident («namespace».Short (implode (lit "v13"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Mat (Ident («namespace».Short (implode (lit "v11"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Mat
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                      Con (some («namespace».Short (implode (lit "Npattern")))) []],
                                  Ident («namespace».Short (implode (lit "v12")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                            Mat (Ident («namespace».Short (implode (lit "v9"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        If
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "lexerProg"))
                                                    («namespace».Short (implode (lit "Commat")))))
                                                []])
                                          (Mat
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                    Con (some («namespace».Short (implode (lit "Npattern")))) []],
                                                Ident («namespace».Short (implode (lit "v12")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v4"))],
                                                Mat
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "ptree_plist"))),
                                                      Ident («namespace».Short (implode (lit "v8")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v3"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v4"))),
                                                              Ident («namespace».Short (implode (lit "v3")))]])])])
                                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])]))])]
    (implode (lit "ptree_plist"))

/- HOL4: parserProg_env_52 = write «ptree_pattern» ptree_pattern_v (write «ptree_plist» ptree_plist_v parserProg_env_51) -/
def parserProg_env_52 : sem_env v :=
  write (implode (lit "ptree_pattern")) ptree_pattern_v
    (write (implode (lit "ptree_plist")) ptree_plist_v parserProg_env_51)

end parserProg
