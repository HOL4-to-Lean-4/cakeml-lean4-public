import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg14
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

/- HOL4: parserProg_env_58 =
  write «ptree_expr» ptree_expr_v
    (write «ptree_exprlist» ptree_exprlist_v
       (write «ptree_andfdecls» ptree_andfdecls_v
          (write «ptree_fdecl» ptree_fdecl_v
             (write «ptree_letdecs» ptree_letdecs_v
                (write «ptree_letdec» ptree_letdec_v
                   (write «ptree_pes» ptree_pes_v
                      (write «ptree_pe» ptree_pe_v
                         (write «ptree_pesfx» ptree_pesfx_v (write «ptree_eseq» ptree_eseq_v parserProg_env_57))))))))) -/
def parserProg_env_58 : sem_env v :=
  write (implode (lit "ptree_expr")) ptree_expr_v
    (write (implode (lit "ptree_exprlist")) ptree_exprlist_v
      (write (implode (lit "ptree_andfdecls")) ptree_andfdecls_v
        (write (implode (lit "ptree_fdecl")) ptree_fdecl_v
          (write (implode (lit "ptree_letdecs")) ptree_letdecs_v
            (write (implode (lit "ptree_letdec")) ptree_letdec_v
              (write (implode (lit "ptree_pes")) ptree_pes_v
                (write (implode (lit "ptree_pe")) ptree_pe_v
                  (write (implode (lit "ptree_pesfx")) ptree_pesfx_v
                    (write (implode (lit "ptree_eseq")) ptree_eseq_v parserProg_env_57)))))))))

/- HOL4: ptree_linfix_v =
  Recclosure (merge_env parserProg_env_58 (merge_env lexerProg_env_24 init_env))
    [(«ptree_linfix»,«v18»,
      Fun «v16»
        (Fun «v15»
           (Fun «v17»
              (Mat (Var (Short «v17»))
                 [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Short «Nd»)) [Pvar «v14»; Pvar «v13»],
                   If
                     (App Equality
                        [App Opapp [Var (Short «fst»); Var (Short «v14»)]; Con (SOME (Short «Inl»)) [Var (Short «v18»)]])
                     (Mat (Var (Short «v13»))
                        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                         (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                          Mat (Var (Short «v11»))
                            [(Pcon (SOME (Short «[]»)) [],
                              Mat (App Opapp [Var (Short «v15»); Var (Short «v12»)])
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
                                           [App Opapp [Var (Short «tokcheck»); Var (Short «v10»)]; Var (Short «v16»)])
                                        (Mat
                                           (App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp [Var (Short «ptree_linfix»); Var (Short «v18»)];
                                                     Var (Short «v16»)]; Var (Short «v15»)]; Var (Short «v12»)])
                                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                            (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                             Mat (App Opapp [Var (Short «v15»); Var (Short «v8»)])
                                               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                                 Con (SOME (Short «Some»))
                                                   [App ListAppend
                                                      [Var (Short «v4»);
                                                       Con (SOME (Short «::»))
                                                         [Var (Short «v3»); Con (SOME (Short «[]»)) []]]])])])
                                        (Con (SOME (Short «None»)) []));
                                     (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) [])])])])])
                     (Con (SOME (Short «None»)) []))]))))] «ptree_linfix» -/
def ptree_linfix_v : v :=
  Recclosure (merge_env parserProg_env_58 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "ptree_linfix"), implode (lit "v18"),
        Fun (implode (lit "v16"))
          (Fun (implode (lit "v15"))
            (Fun (implode (lit "v17"))
              (Mat (Ident («namespace».Short (implode (lit "v17"))))
                [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Nd"))))
                      [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                    If
                      (App Equality
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "fst"))),
                              Ident («namespace».Short (implode (lit "v14")))],
                          Con (some («namespace».Short (implode (lit "Inl"))))
                            [Ident («namespace».Short (implode (lit "v18")))]])
                      (Mat (Ident («namespace».Short (implode (lit "v13"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                            Mat (Ident («namespace».Short (implode (lit "v11"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Mat
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "v15"))),
                                        Ident («namespace».Short (implode (lit "v12")))])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v2"))],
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
                                                    Ident («namespace».Short (implode (lit "v16")))])
                                                (Mat
                                                  (App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "ptree_linfix"))),
                                                                  Ident («namespace».Short (implode (lit "v18")))],
                                                              Ident («namespace».Short (implode (lit "v16")))],
                                                          Ident («namespace».Short (implode (lit "v15")))],
                                                      Ident («namespace».Short (implode (lit "v12")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v4"))],
                                                      Mat
                                                        (App Opapp
                                                          [Ident («namespace».Short (implode (lit "v15"))),
                                                            Ident («namespace».Short (implode (lit "v8")))])
                                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                              [Pvar (implode (lit "v3"))],
                                                            Con (some («namespace».Short (implode (lit "Some"))))
                                                              [App ListAppend
                                                                  [Ident («namespace».Short (implode (lit "v4"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v3"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]])])])
                                                (Con (some («namespace».Short (implode (lit "None")))) [])),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                              Con (some («namespace».Short (implode (lit "None")))) [])])])])])
                      (Con (some («namespace».Short (implode (lit "None")))) []))]))))]
    (implode (lit "ptree_linfix"))

/- HOL4: parserProg_env_59 = write «ptree_linfix» ptree_linfix_v parserProg_env_58 -/
def parserProg_env_59 : sem_env v := write (implode (lit "ptree_linfix")) ptree_linfix_v parserProg_env_58

/- HOL4: ptree_tyvarn_v =
  Closure (merge_env parserProg_env_59 (merge_env lexerProg_env_24 init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v7»; Pvar «v6»],
         If
           (App (Arith Not BoolT)
              [App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v7»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Ntyvarn»)) []]]]) (Con (SOME (Short «None»)) [])
           (Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                Mat (Var (Short «v4»))
                  [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «desttyvarpt»); Var (Short «v5»)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) [])])]))]) -/
def ptree_tyvarn_v : v :=
  Closure (merge_env parserProg_env_59 (merge_env lexerProg_env_24 init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
          If
            (App (Arith ast.Not BoolT)
              [App Equality
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v7")))],
                    Con (some («namespace».Short (implode (lit "Inl"))))
                      [Con (some («namespace».Short (implode (lit "Ntyvarn")))) []]]])
            (Con (some («namespace».Short (implode (lit "None")))) [])
            (Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "desttyvarpt"))),
                            Ident («namespace».Short (implode (lit "v5")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                        Con (some («namespace».Short (implode (lit "None")))) [])])]))])

/- HOL4: parserProg_env_60 = write «ptree_tyvarn» ptree_tyvarn_v parserProg_env_59 -/
def parserProg_env_60 : sem_env v := write (implode (lit "ptree_tyvarn")) ptree_tyvarn_v parserProg_env_59

/- HOL4: ptree_typename_v =
  Closure (merge_env parserProg_env_60 (merge_env lexerProg_env_24 init_env)) «v19»
    (Mat (Var (Short «v19»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v18»; Pvar «v17»],
         If
           (App Equality
              [App Opapp [Var (Short «fst»); Var (Short «v18»)];
               Con (SOME (Short «Inl»)) [Con (SOME (Short «Ntypename»)) []]])
           (Mat (Var (Short «v17»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»],
                Mat (Var (Short «v15»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (App Opapp [Var (Short «ptree_uqtyop»); Var (Short «v16»)])
                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                        Con (SOME (Short «Some»)) [Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v2»)]])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v14»; Pvar «v13»],
                    Mat (Var (Short «v13»))
                      [(Pcon (SOME (Short «[]»)) [],
                        Mat (App Opapp [Var (Short «desttyvarpt»); Var (Short «v16»)])
                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                            Mat (App Opapp [Var (Short «ptree_uqtyop»); Var (Short «v14»)])
                              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                               (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                Con (SOME (Short «Some»))
                                  [Con NONE
                                     [Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []];
                                      Var (Short «v3»)]])])]);
                       (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                        Mat (Var (Short «v11»))
                          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                            Mat (Var (Short «v9»))
                              [(Pcon (SOME (Short «[]»)) [],
                                If
                                  (Log Andalso
                                     (App Opapp
                                        [App Opapp [Var (Short «tokcheck»); Var (Short «v16»)];
                                         Con (SOME (Long «lexerProg» (Short «Lpart»))) []])
                                     (App Opapp
                                        [App Opapp [Var (Short «tokcheck»); Var (Short «v12»)];
                                         Con (SOME (Long «lexerProg» (Short «Rpart»))) []]))
                                  (Mat
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «ptree_linfix»); Con (SOME (Short «Ntyvarlist»)) []];
                                               Con (SOME (Long «lexerProg» (Short «Commat»))) []];
                                            Var (Short «ptree_tyvarn»)]; Var (Short «v14»)])
                                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                      (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                                       Mat (App Opapp [Var (Short «ptree_uqtyop»); Var (Short «v10»)])
                                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                          (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                                           Con (SOME (Short «Some»)) [Con NONE [Var (Short «v6»); Var (Short «v5»)]])])])
                                  (Con (SOME (Short «None»)) []));
                               (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],Con (SOME (Short «None»)) [])])])])])])
           (Con (SOME (Short «None»)) []))]) -/
def ptree_typename_v : v :=
  Closure (merge_env parserProg_env_60 (merge_env lexerProg_env_24 init_env)) (implode (lit "v19"))
    (Mat (Ident («namespace».Short (implode (lit "v19"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
          If
            (App Equality
              [App Opapp
                  [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v18")))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con (some («namespace».Short (implode (lit "Ntypename")))) []]])
            (Mat (Ident («namespace».Short (implode (lit "v17"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                  Mat (Ident («namespace».Short (implode (lit "v15"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "ptree_uqtyop"))),
                              Ident («namespace».Short (implode (lit "v16")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                              Con (some («namespace».Short (implode (lit "Some"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                      Ident («namespace».Short (implode (lit "v2")))]])]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                        Mat (Ident («namespace».Short (implode (lit "v13"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Mat
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "desttyvarpt"))),
                                    Ident («namespace».Short (implode (lit "v16")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
                                    Mat
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "ptree_uqtyop"))),
                                          Ident («namespace».Short (implode (lit "v14")))])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v3"))],
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v4"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Ident («namespace».Short (implode (lit "v3")))]])])]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                              Mat (Ident («namespace».Short (implode (lit "v11"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                    Mat (Ident («namespace».Short (implode (lit "v9"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          If
                                            (Log Andalso
                                              (App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                      Ident («namespace».Short (implode (lit "v16")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "lexerProg"))
                                                        («namespace».Short (implode (lit "Lpart")))))
                                                    []])
                                              (App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                      Ident («namespace».Short (implode (lit "v12")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "lexerProg"))
                                                        («namespace».Short (implode (lit "Rpart")))))
                                                    []]))
                                            (Mat
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "ptree_linfix"))),
                                                              Con
                                                                (some («namespace».Short (implode (lit "Ntyvarlist"))))
                                                                []],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "lexerProg"))
                                                                («namespace».Short (implode (lit "Commat")))))
                                                            []],
                                                      Ident («namespace».Short (implode (lit "ptree_tyvarn")))],
                                                  Ident («namespace».Short (implode (lit "v14")))])
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v6"))],
                                                  Mat
                                                    (App Opapp
                                                      [Ident («namespace».Short (implode (lit "ptree_uqtyop"))),
                                                        Ident («namespace».Short (implode (lit "v10")))])
                                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                          [Pvar (implode (lit "v5"))],
                                                        Con (some («namespace».Short (implode (lit "Some"))))
                                                          [Con none
                                                              [Ident («namespace».Short (implode (lit "v6"))),
                                                                Ident («namespace».Short (implode (lit "v5")))]])])])
                                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                          Con (some («namespace».Short (implode (lit "None")))) [])])])])])])
            (Con (some («namespace».Short (implode (lit "None")))) []))])

/- HOL4: parserProg_env_61 = write «ptree_typename» ptree_typename_v parserProg_env_60 -/
def parserProg_env_61 : sem_env v := write (implode (lit "ptree_typename")) ptree_typename_v parserProg_env_60

/- HOL4: ptree_ptbase_v =
  Closure (merge_env parserProg_env_61 (merge_env lexerProg_env_24 init_env)) «v14»
    (Mat (Var (Short «v14»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v13»; Pvar «v12»],
         If
           (App Equality
              [App Opapp [Var (Short «fst»); Var (Short «v13»)];
               Con (SOME (Short «Inl»)) [Con (SOME (Short «Nptbase»)) []]])
           (Mat (Var (Short «v12»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                Mat (Var (Short «v10»))
                  [(Pcon (SOME (Short «[]»)) [],
                    App Opapp
                      [App Opapp
                         [Var (Short «option_choice»);
                          App Opapp
                            [App Opapp
                               [Var (Long «Option» (Short «map»));
                                Fun «v2» (Con (SOME (Long «Ast» (Short «Atvar»))) [Var (Short «v2»)])];
                             App Opapp [Var (Short «desttyvarpt»); Var (Short «v11»)]]];
                       App Opapp
                         [App Opapp
                            [Var (Long «Option» (Short «map»));
                             Fun «v3»
                               (Con (SOME (Long «Ast» (Short «Atapp»))) [Con (SOME (Short «[]»)) []; Var (Short «v3»)])];
                          App Opapp [Var (Short «ptree_tyop»); Var (Short «v11»)]]]);
                   (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                    Mat (Var (Short «v8»))
                      [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                        Mat (Var (Short «v6»))
                          [(Pcon (SOME (Short «[]»)) [],
                            If
                              (Log Andalso
                                 (App Opapp
                                    [App Opapp [Var (Short «tokcheck»); Var (Short «v11»)];
                                     Con (SOME (Long «lexerProg» (Short «Lpart»))) []])
                                 (App Opapp
                                    [App Opapp [Var (Short «tokcheck»); Var (Short «v7»)];
                                     Con (SOME (Long «lexerProg» (Short «Rpart»))) []]))
                              (App Opapp
                                 [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []]; Var (Short «v9»)])
                              (Con (SOME (Short «None»)) []));
                           (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])])])])
           (Con (SOME (Short «None»)) []))]) -/
def ptree_ptbase_v : v :=
  Closure (merge_env parserProg_env_61 (merge_env lexerProg_env_24 init_env)) (implode (lit "v14"))
    (Mat (Ident («namespace».Short (implode (lit "v14"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          If
            (App Equality
              [App Opapp
                  [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v13")))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con (some («namespace».Short (implode (lit "Nptbase")))) []]])
            (Mat (Ident («namespace».Short (implode (lit "v12"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "option_choice"))),
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Option"))
                                            («namespace».Short (implode (lit "map")))),
                                        Fun (implode (lit "v2"))
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Atvar")))))
                                            [Ident («namespace».Short (implode (lit "v2")))])],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "desttyvarpt"))),
                                        Ident («namespace».Short (implode (lit "v11")))]]],
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "Option"))
                                        («namespace».Short (implode (lit "map")))),
                                    Fun (implode (lit "v3"))
                                      (Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Atapp")))))
                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                          Ident («namespace».Short (implode (lit "v3")))])],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "ptree_tyop"))),
                                    Ident («namespace».Short (implode (lit "v11")))]]]),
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
                                      (Log Andalso
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                Ident («namespace».Short (implode (lit "v11")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "lexerProg"))
                                                  («namespace».Short (implode (lit "Lpart")))))
                                              []])
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "lexerProg"))
                                                  («namespace».Short (implode (lit "Rpart")))))
                                              []]))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "ptree_type"))),
                                              Con (some («namespace».Short (implode (lit "Ntype")))) []],
                                          Ident («namespace».Short (implode (lit "v9")))])
                                      (Con (some («namespace».Short (implode (lit "None")))) [])),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                    Con (some («namespace».Short (implode (lit "None")))) [])])])])])
            (Con (some («namespace».Short (implode (lit "None")))) []))])

/- HOL4: parserProg_env_62 = write «ptree_ptbase» ptree_ptbase_v parserProg_env_61 -/
def parserProg_env_62 : sem_env v := write (implode (lit "ptree_ptbase")) ptree_ptbase_v parserProg_env_61

/- HOL4: ptree_tbaselist_v =
  Recclosure (merge_env parserProg_env_62 (merge_env lexerProg_env_24 init_env))
    [(«ptree_tbaselist»,«v12»,
      Mat (Var (Short «v12»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v11»; Pvar «v10»],
          If
            (App Equality
               [App Opapp [Var (Short «fst»); Var (Short «v11»)];
                Con (SOME (Short «Inl»)) [Con (SOME (Short «Ntbaselist»)) []]])
            (Mat (Var (Short «v10»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Con (SOME (Short «[]»)) []]);
                (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                 Mat (Var (Short «v8»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                     Mat (Var (Short «v6»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Mat (App Opapp [Var (Short «ptree_ptbase»); Var (Short «v9»)])
                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                             Mat (App Opapp [Var (Short «ptree_tbaselist»); Var (Short «v7»)])
                               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                 Con (SOME (Short «Some»))
                                   [Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]])])]);
                        (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])])])
            (Con (SOME (Short «None»)) []))])] «ptree_tbaselist» -/
def ptree_tbaselist_v : v :=
  Recclosure (merge_env parserProg_env_62 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "ptree_tbaselist"), implode (lit "v12"),
        Mat (Ident («namespace».Short (implode (lit "v12"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              If
                (App Equality
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "fst"))),
                        Ident («namespace».Short (implode (lit "v11")))],
                    Con (some («namespace».Short (implode (lit "Inl"))))
                      [Con (some («namespace».Short (implode (lit "Ntbaselist")))) []]])
                (Mat (Ident («namespace».Short (implode (lit "v10"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Con (some («namespace».Short (implode (lit "[]")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                      Mat (Ident («namespace».Short (implode (lit "v8"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                            Mat (Ident («namespace».Short (implode (lit "v6"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Mat
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "ptree_ptbase"))),
                                        Ident («namespace».Short (implode (lit "v9")))])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v3"))],
                                        Mat
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "ptree_tbaselist"))),
                                              Ident («namespace».Short (implode (lit "v7")))])
                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                [Pvar (implode (lit "v2"))],
                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v3"))),
                                                      Ident («namespace».Short (implode (lit "v2")))]])])]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                  Con (some («namespace».Short (implode (lit "None")))) [])])])])
                (Con (some («namespace».Short (implode (lit "None")))) []))])]
    (implode (lit "ptree_tbaselist"))

/- HOL4: parserProg_env_63 = write «ptree_tbaselist» ptree_tbaselist_v parserProg_env_62 -/
def parserProg_env_63 : sem_env v :=
  write (implode (lit "ptree_tbaselist")) ptree_tbaselist_v parserProg_env_62

/- HOL4: ptree_dconstructor_v =
  Closure (merge_env parserProg_env_63 (merge_env lexerProg_env_24 init_env)) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v12»; Pvar «v11»],
         If
           (App Equality
              [App Opapp [Var (Short «fst»); Var (Short «v12»)];
               Con (SOME (Short «Inl»)) [Con (SOME (Short «Ndconstructor»)) []]])
           (Mat (Var (Short «v11»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                Mat (App Opapp [Var (Short «ptree_uqconstructorname»); Var (Short «v10»)])
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v8»],
                    Mat
                      (Mat (Var (Short «v9»))
                         [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                           Mat (Var (Short «v5»))
                             [(Pcon (SOME (Short «[]»)) [],
                               Mat (App Opapp [Var (Short «ptree_tbaselist»); Var (Short «v6»)])
                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v2»],Con (SOME (Short «Some»)) [Var (Short «v2»)])]);
                              (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],Con (SOME (Short «None»)) [])])])
                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                        Con (SOME (Short «Some»)) [Con NONE [Var (Short «v8»); Var (Short «v7»)]])])])])
           (Con (SOME (Short «None»)) []))]) -/
def ptree_dconstructor_v : v :=
  Closure (merge_env parserProg_env_63 (merge_env lexerProg_env_24 init_env)) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          If
            (App Equality
              [App Opapp
                  [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v12")))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con (some («namespace».Short (implode (lit "Ndconstructor")))) []]])
            (Mat (Ident («namespace».Short (implode (lit "v11"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                  Mat
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "ptree_uqconstructorname"))),
                        Ident («namespace».Short (implode (lit "v10")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v8"))],
                        Mat
                          (Mat (Ident («namespace».Short (implode (lit "v9"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                Mat (Ident («namespace».Short (implode (lit "v5"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Mat
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "ptree_tbaselist"))),
                                            Ident («namespace».Short (implode (lit "v6")))])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v2"))],
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Ident («namespace».Short (implode (lit "v2")))])]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                      Con (some («namespace».Short (implode (lit "None")))) [])])])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                              Con (some («namespace».Short (implode (lit "Some"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v8"))),
                                      Ident («namespace».Short (implode (lit "v7")))]])])])])
            (Con (some («namespace».Short (implode (lit "None")))) []))])

/- HOL4: parserProg_env_64 = write «ptree_dconstructor» ptree_dconstructor_v parserProg_env_63 -/
def parserProg_env_64 : sem_env v :=
  write (implode (lit "ptree_dconstructor")) ptree_dconstructor_v parserProg_env_63

/- HOL4: ptree_dtypedecl_v =
  Closure (merge_env parserProg_env_64 (merge_env lexerProg_env_24 init_env)) «v14»
    (Mat (Var (Short «v14»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v13»; Pvar «v12»],
         If
           (App Equality
              [App Opapp [Var (Short «fst»); Var (Short «v13»)];
               Con (SOME (Short «Inl»)) [Con (SOME (Short «Ndtypedecl»)) []]])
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
                                  Con (SOME (Long «lexerProg» (Short «Equalst»))) []])
                              (Mat (App Opapp [Var (Short «ptree_typename»); Var (Short «v11»)])
                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                   Mat
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «ptree_linfix»); Con (SOME (Short «Ndtypecons»)) []];
                                               Con (SOME (Long «lexerProg» (Short «Bart»))) []];
                                            Var (Short «ptree_dconstructor»)]; Var (Short «v7»)])
                                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                      (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                       Con (SOME (Short «Some»))
                                         [Con NONE
                                            [App Opapp [Var (Short «fst»); Var (Short «v3»)];
                                             Con NONE
                                               [App Opapp [Var (Short «snd»); Var (Short «v3»)]; Var (Short «v2»)]]])])])
                              (Con (SOME (Short «None»)) []));
                           (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])])])])
           (Con (SOME (Short «None»)) []))]) -/
def ptree_dtypedecl_v : v :=
  Closure (merge_env parserProg_env_64 (merge_env lexerProg_env_24 init_env)) (implode (lit "v14"))
    (Mat (Ident («namespace».Short (implode (lit "v14"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          If
            (App Equality
              [App Opapp
                  [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v13")))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con (some («namespace».Short (implode (lit "Ndtypedecl")))) []]])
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
                                                («namespace».Short (implode (lit "Equalst")))))
                                            []])
                                      (Mat
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "ptree_typename"))),
                                            Ident («namespace».Short (implode (lit "v11")))])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v3"))],
                                            Mat
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "ptree_linfix"))),
                                                              Con
                                                                (some («namespace».Short (implode (lit "Ndtypecons"))))
                                                                []],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "lexerProg"))
                                                                («namespace».Short (implode (lit "Bart")))))
                                                            []],
                                                      Ident («namespace».Short (implode (lit "ptree_dconstructor")))],
                                                  Ident («namespace».Short (implode (lit "v7")))])
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v2"))],
                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Con none
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "fst"))),
                                                              Ident («namespace».Short (implode (lit "v3")))],
                                                          Con none
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "snd"))),
                                                                  Ident («namespace».Short (implode (lit "v3")))],
                                                              Ident («namespace».Short (implode (lit "v2")))]]])])])
                                      (Con (some («namespace».Short (implode (lit "None")))) [])),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                    Con (some («namespace».Short (implode (lit "None")))) [])])])])])
            (Con (some («namespace».Short (implode (lit "None")))) []))])

/- HOL4: parserProg_env_65 = write «ptree_dtypedecl» ptree_dtypedecl_v parserProg_env_64 -/
def parserProg_env_65 : sem_env v :=
  write (implode (lit "ptree_dtypedecl")) ptree_dtypedecl_v parserProg_env_64

/- HOL4: ptree_typedec_v =
  Closure (merge_env parserProg_env_65 (merge_env lexerProg_env_24 init_env)) «v10»
    (Mat (Var (Short «v10»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v9»; Pvar «v8»],
         If
           (App Equality
              [App Opapp [Var (Short «fst»); Var (Short «v9»)];
               Con (SOME (Short «Inl»)) [Con (SOME (Short «Ntypedec»)) []]])
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                Mat (Var (Short «v6»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                    Mat (Var (Short «v4»))
                      [(Pcon (SOME (Short «[]»)) [],
                        If
                          (App Opapp
                             [App Opapp [Var (Short «tokcheck»); Var (Short «v7»)];
                              Con (SOME (Long «lexerProg» (Short «Datatypet»))) []])
                          (App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «ptree_linfix»); Con (SOME (Short «Ndtypedecls»)) []];
                                    Con (SOME (Long «lexerProg» (Short «Andt»))) []]; Var (Short «ptree_dtypedecl»)];
                              Var (Short «v5»)]) (Con (SOME (Short «None»)) []));
                       (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) [])])])])
           (Con (SOME (Short «None»)) []))]) -/
def ptree_typedec_v : v :=
  Closure (merge_env parserProg_env_65 (merge_env lexerProg_env_24 init_env)) (implode (lit "v10"))
    (Mat (Ident («namespace».Short (implode (lit "v10"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          If
            (App Equality
              [App Opapp
                  [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v9")))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con (some («namespace».Short (implode (lit "Ntypedec")))) []]])
            (Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Mat (Ident («namespace».Short (implode (lit "v4"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              If
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "tokcheck"))),
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "lexerProg"))
                                          («namespace».Short (implode (lit "Datatypet")))))
                                      []])
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "ptree_linfix"))),
                                                Con (some («namespace».Short (implode (lit "Ndtypedecls")))) []],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "lexerProg"))
                                                  («namespace».Short (implode (lit "Andt")))))
                                              []],
                                        Ident («namespace».Short (implode (lit "ptree_dtypedecl")))],
                                    Ident («namespace».Short (implode (lit "v5")))])
                                (Con (some («namespace».Short (implode (lit "None")))) [])),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                              Con (some («namespace».Short (implode (lit "None")))) [])])])])
            (Con (some («namespace».Short (implode (lit "None")))) []))])

/- HOL4: parserProg_env_66 = write «ptree_typedec» ptree_typedec_v parserProg_env_65 -/
def parserProg_env_66 : sem_env v := write (implode (lit "ptree_typedec")) ptree_typedec_v parserProg_env_65

/- HOL4: ptree_dtypedecl_1_v =
  Closure (merge_env parserProg_env_66 (merge_env lexerProg_env_24 init_env)) «v14»
    (Mat (Var (Short «v14»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v13»; Pvar «v12»],
         If
           (App Equality
              [App Opapp [Var (Short «fst»); Var (Short «v13»)];
               Con (SOME (Short «Inl»)) [Con (SOME (Short «Ndtypedecl»)) []]])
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
                                  Con (SOME (Long «lexerProg» (Short «Equalst»))) []])
                              (Mat (App Opapp [Var (Short «ptree_typename»); Var (Short «v11»)])
                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                   Mat
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «ptree_linfix»); Con (SOME (Short «Ndtypecons»)) []];
                                               Con (SOME (Long «lexerProg» (Short «Bart»))) []];
                                            Var (Short «ptree_dconstructor»)]; Var (Short «v7»)])
                                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                      (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                       Con (SOME (Short «Some»))
                                         [Con NONE
                                            [App Opapp [Var (Short «fst»); Var (Short «v3»)];
                                             Con NONE
                                               [App Opapp [Var (Short «snd»); Var (Short «v3»)]; Var (Short «v2»)]]])])])
                              (Con (SOME (Short «None»)) []));
                           (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])])])])
           (Con (SOME (Short «None»)) []))]) -/
def ptree_dtypedecl_1_v : v :=
  Closure (merge_env parserProg_env_66 (merge_env lexerProg_env_24 init_env)) (implode (lit "v14"))
    (Mat (Ident («namespace».Short (implode (lit "v14"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          If
            (App Equality
              [App Opapp
                  [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v13")))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con (some («namespace».Short (implode (lit "Ndtypedecl")))) []]])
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
                                                («namespace».Short (implode (lit "Equalst")))))
                                            []])
                                      (Mat
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "ptree_typename"))),
                                            Ident («namespace».Short (implode (lit "v11")))])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v3"))],
                                            Mat
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "ptree_linfix"))),
                                                              Con
                                                                (some («namespace».Short (implode (lit "Ndtypecons"))))
                                                                []],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "lexerProg"))
                                                                («namespace».Short (implode (lit "Bart")))))
                                                            []],
                                                      Ident («namespace».Short (implode (lit "ptree_dconstructor")))],
                                                  Ident («namespace».Short (implode (lit "v7")))])
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v2"))],
                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Con none
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "fst"))),
                                                              Ident («namespace».Short (implode (lit "v3")))],
                                                          Con none
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "snd"))),
                                                                  Ident («namespace».Short (implode (lit "v3")))],
                                                              Ident («namespace».Short (implode (lit "v2")))]]])])])
                                      (Con (some («namespace».Short (implode (lit "None")))) [])),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                    Con (some («namespace».Short (implode (lit "None")))) [])])])])])
            (Con (some («namespace».Short (implode (lit "None")))) []))])

/- HOL4: parserProg_env_67 = write «ptree_dtypedecl_1» ptree_dtypedecl_1_v parserProg_env_66 -/
def parserProg_env_67 : sem_env v :=
  write (implode (lit "ptree_dtypedecl_1")) ptree_dtypedecl_1_v parserProg_env_66

/- HOL4: ptree_opttypeqn_v =
  Closure (merge_env parserProg_env_67 (merge_env lexerProg_env_24 init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v10»; Pvar «v9»],
         If
           (App (Arith Not BoolT)
              [App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v10»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Nopttypeqn»)) []]]]) (Con (SOME (Short «None»)) [])
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Con (SOME (Short «None»)) []]);
               (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                Mat (Var (Short «v7»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                    Mat (Var (Short «v5»))
                      [(Pcon (SOME (Short «[]»)) [],
                        If
                          (App Opapp
                             [App Opapp [Var (Short «tokcheck»); Var (Short «v8»)];
                              Con (SOME (Long «lexerProg» (Short «Equalst»))) []])
                          (Mat
                             (App Opapp
                                [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []]; Var (Short «v6»)])
                             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                              (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                               Con (SOME (Short «Some»)) [Con (SOME (Short «Some»)) [Var (Short «v2»)]])])
                          (Con (SOME (Short «None»)) []));
                       (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],Con (SOME (Short «None»)) [])])])]))]) -/
def ptree_opttypeqn_v : v :=
  Closure (merge_env parserProg_env_67 (merge_env lexerProg_env_24 init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
          If
            (App (Arith ast.Not BoolT)
              [App Equality
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "fst"))),
                        Ident («namespace».Short (implode (lit "v10")))],
                    Con (some («namespace».Short (implode (lit "Inl"))))
                      [Con (some («namespace».Short (implode (lit "Nopttypeqn")))) []]]])
            (Con (some («namespace».Short (implode (lit "None")))) [])
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con (some («namespace».Short (implode (lit "None")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              If
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "tokcheck"))),
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "lexerProg"))
                                          («namespace».Short (implode (lit "Equalst")))))
                                      []])
                                (Mat
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "ptree_type"))),
                                          Con (some («namespace».Short (implode (lit "Ntype")))) []],
                                      Ident («namespace».Short (implode (lit "v6")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                      Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v2")))]])])
                                (Con (some («namespace».Short (implode (lit "None")))) [])),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Con (some («namespace».Short (implode (lit "None")))) [])])])]))])

/- HOL4: parserProg_env_68 = write «ptree_opttypeqn» ptree_opttypeqn_v parserProg_env_67 -/
def parserProg_env_68 : sem_env v :=
  write (implode (lit "ptree_opttypeqn")) ptree_opttypeqn_v parserProg_env_67

/- HOL4: ptree_specline_v =
  Closure (merge_env parserProg_env_68 (merge_env lexerProg_env_24 init_env)) «v24»
    (Mat (Var (Short «v24»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v23»; Pvar «v22»],
         If
           (App (Arith Not BoolT)
              [App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v23»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Nspecline»)) []]]]) (Con (SOME (Short «None»)) [])
           (Mat (Var (Short «v22»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v21»; Pvar «v20»],
                Mat (Var (Short «v20»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (App Opapp [Var (Short «ptree_typedec»); Var (Short «v21»)])
                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «Some»)) [Pvar «v2»],Con (SOME (Short «Some»)) [Con NONE []])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v19»; Pvar «v18»],
                    Mat (Var (Short «v18»))
                      [(Pcon (SOME (Short «[]»)) [],
                        If
                          (App Opapp
                             [App Opapp [Var (Short «tokcheck»); Var (Short «v21»)];
                              Con (SOME (Long «lexerProg» (Short «Exceptiont»))) []])
                          (Mat (App Opapp [Var (Short «ptree_dconstructor»); Var (Short «v19»)])
                             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                              (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                               Mat (Var (Short «v5»))
                                 [(Pcon NONE [Pvar «v4»; Pvar «v3»],Con (SOME (Short «Some»)) [Con NONE []])])])
                          (Con (SOME (Short «None»)) []));
                       (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],
                        Mat (Var (Short «v16»))
                          [(Pcon (SOME (Short «[]»)) [],
                            If
                              (App Opapp
                                 [App Opapp [Var (Short «tokcheck»); Var (Short «v21»)];
                                  Con (SOME (Long «lexerProg» (Short «Typet»))) []])
                              (Mat (App Opapp [Var (Short «ptree_typename»); Var (Short «v19»)])
                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                                   Mat (Var (Short «v9»))
                                     [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                       Mat (App Opapp [Var (Short «ptree_opttypeqn»); Var (Short «v17»)])
                                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                          (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                                           Con (SOME (Short «Some»)) [Con NONE []])])])]) (Con (SOME (Short «None»)) []));
                           (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
                            Mat (Var (Short «v14»))
                              [(Pcon (SOME (Short «[]»)) [],
                                If
                                  (App Opapp
                                     [App Opapp
                                        [Var (Short «tokcheckl»);
                                         Con (SOME (Short «::»))
                                           [Var (Short «v21»);
                                            Con (SOME (Short «::»)) [Var (Short «v17»); Con (SOME (Short «[]»)) []]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «lexerProg» (Short «Valt»))) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «lexerProg» (Short «Colont»))) [];
                                            Con (SOME (Short «[]»)) []]]])
                                  (Mat (App Opapp [Var (Short «ptree_v»); Var (Short «v19»)])
                                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                      (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                                       Mat
                                         (App Opapp
                                            [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []];
                                             Var (Short «v15»)])
                                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                          (Pcon (SOME (Short «Some»)) [Pvar «v10»],
                                           Con (SOME (Short «Some»)) [Con NONE []])])]) (Con (SOME (Short «None»)) []));
                               (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],Con (SOME (Short «None»)) [])])])])])]))]) -/
def ptree_specline_v : v :=
  Closure (merge_env parserProg_env_68 (merge_env lexerProg_env_24 init_env)) (implode (lit "v24"))
    (Mat (Ident («namespace».Short (implode (lit "v24"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
          If
            (App (Arith ast.Not BoolT)
              [App Equality
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "fst"))),
                        Ident («namespace».Short (implode (lit "v23")))],
                    Con (some («namespace».Short (implode (lit "Inl"))))
                      [Con (some («namespace».Short (implode (lit "Nspecline")))) []]]])
            (Con (some («namespace».Short (implode (lit "None")))) [])
            (Mat (Ident («namespace».Short (implode (lit "v22"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                  Mat (Ident («namespace».Short (implode (lit "v20"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "ptree_typedec"))),
                              Ident («namespace».Short (implode (lit "v21")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                              Con (some («namespace».Short (implode (lit "Some")))) [Con none []])]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                        Mat (Ident («namespace».Short (implode (lit "v18"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              If
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "tokcheck"))),
                                        Ident («namespace».Short (implode (lit "v21")))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "lexerProg"))
                                          («namespace».Short (implode (lit "Exceptiont")))))
                                      []])
                                (Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "ptree_dconstructor"))),
                                      Ident («namespace».Short (implode (lit "v19")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                                      Mat (Ident («namespace».Short (implode (lit "v5"))))
                                        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                            Con (some («namespace».Short (implode (lit "Some")))) [Con none []])])])
                                (Con (some («namespace».Short (implode (lit "None")))) [])),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                              Mat (Ident («namespace».Short (implode (lit "v16"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    If
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "tokcheck"))),
                                              Ident («namespace».Short (implode (lit "v21")))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "lexerProg"))
                                                («namespace».Short (implode (lit "Typet")))))
                                            []])
                                      (Mat
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "ptree_typename"))),
                                            Ident («namespace».Short (implode (lit "v19")))])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v9"))],
                                            Mat (Ident («namespace».Short (implode (lit "v9"))))
                                              [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                                  Mat
                                                    (App Opapp
                                                      [Ident («namespace».Short (implode (lit "ptree_opttypeqn"))),
                                                        Ident («namespace».Short (implode (lit "v17")))])
                                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                          [Pvar (implode (lit "v6"))],
                                                        Con (some («namespace».Short (implode (lit "Some"))))
                                                          [Con none []])])])])
                                      (Con (some («namespace».Short (implode (lit "None")))) [])),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                                    Mat (Ident («namespace».Short (implode (lit "v14"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          If
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v21"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v17"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "lexerProg"))
                                                          («namespace».Short (implode (lit "Valt")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "lexerProg"))
                                                              («namespace».Short (implode (lit "Colont")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                            (Mat
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "ptree_v"))),
                                                  Ident («namespace».Short (implode (lit "v19")))])
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v11"))],
                                                  Mat
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "ptree_type"))),
                                                            Con (some («namespace».Short (implode (lit "Ntype")))) []],
                                                        Ident («namespace».Short (implode (lit "v15")))])
                                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                          [Pvar (implode (lit "v10"))],
                                                        Con (some («namespace».Short (implode (lit "Some"))))
                                                          [Con none []])])])
                                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                          Con (some («namespace».Short (implode (lit "None")))) [])])])])])]))])

/- HOL4: parserProg_env_69 = write «ptree_specline» ptree_specline_v parserProg_env_68 -/
def parserProg_env_69 : sem_env v := write (implode (lit "ptree_specline")) ptree_specline_v parserProg_env_68

/- HOL4: ptree_speclinelist_v =
  Recclosure (merge_env parserProg_env_69 (merge_env lexerProg_env_24 init_env))
    [(«ptree_speclinelist»,«v12»,
      Mat (Var (Short «v12»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v11»; Pvar «v10»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v11»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Nspeclinelist»)) []]]]) (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v10»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Con NONE []]);
                (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                 Mat (Var (Short «v8»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                     Mat (Var (Short «v6»))
                       [(Pcon (SOME (Short «[]»)) [],
                         If
                           (App Opapp
                              [App Opapp [Var (Short «tokcheck»); Var (Short «v9»)];
                               Con (SOME (Long «lexerProg» (Short «Semicolont»))) []])
                           (App Opapp [Var (Short «ptree_speclinelist»); Var (Short «v7»)])
                           (Mat (App Opapp [Var (Short «ptree_specline»); Var (Short «v9»)])
                              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                               (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                Mat (App Opapp [Var (Short «ptree_speclinelist»); Var (Short «v7»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v2»],Con (SOME (Short «Some»)) [Con NONE []])])]));
                        (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])])]))])]
    «ptree_speclinelist» -/
def ptree_speclinelist_v : v :=
  Recclosure (merge_env parserProg_env_69 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "ptree_speclinelist"), implode (lit "v12"),
        Mat (Ident («namespace».Short (implode (lit "v12"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              If
                (App (Arith ast.Not BoolT)
                  [App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v11")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Nspeclinelist")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Mat (Ident («namespace».Short (implode (lit "v10"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "Some")))) [Con none []]),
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
                                              («namespace».Short (implode (lit "Semicolont")))))
                                          []])
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "ptree_speclinelist"))),
                                        Ident («namespace».Short (implode (lit "v7")))])
                                    (Mat
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "ptree_specline"))),
                                          Ident («namespace».Short (implode (lit "v9")))])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v3"))],
                                          Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "ptree_speclinelist"))),
                                                Ident («namespace».Short (implode (lit "v7")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v2"))],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con none []])])])),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                  Con (some («namespace».Short (implode (lit "None")))) [])])])]))])]
    (implode (lit "ptree_speclinelist"))

/- HOL4: parserProg_env_70 = write «ptree_speclinelist» ptree_speclinelist_v parserProg_env_69 -/
def parserProg_env_70 : sem_env v :=
  write (implode (lit "ptree_speclinelist")) ptree_speclinelist_v parserProg_env_69

/- HOL4: ptree_signaturevalue_v =
  Closure (merge_env parserProg_env_70 (merge_env lexerProg_env_24 init_env)) «v12»
    (Mat (Var (Short «v12»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v11»; Pvar «v10»],
         If
           (App (Arith Not BoolT)
              [App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v11»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Nsignaturevalue»)) []]]]) (Con (SOME (Short «None»)) [])
           (Mat (Var (Short «v10»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                Mat (Var (Short «v8»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                    Mat (Var (Short «v6»))
                      [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                        Mat (Var (Short «v4»))
                          [(Pcon (SOME (Short «[]»)) [],
                            If
                              (App Opapp
                                 [App Opapp
                                    [Var (Short «tokcheckl»);
                                     Con (SOME (Short «::»))
                                       [Var (Short «v9»);
                                        Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «lexerProg» (Short «Sigt»))) [];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «lexerProg» (Short «Endt»))) []; Con (SOME (Short «[]»)) []]]])
                              (App Opapp [Var (Short «ptree_speclinelist»); Var (Short «v7»)])
                              (Con (SOME (Short «None»)) []));
                           (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) [])])])])]))]) -/
def ptree_signaturevalue_v : v :=
  Closure (merge_env parserProg_env_70 (merge_env lexerProg_env_24 init_env)) (implode (lit "v12"))
    (Mat (Ident («namespace».Short (implode (lit "v12"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
          If
            (App (Arith ast.Not BoolT)
              [App Equality
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "fst"))),
                        Ident («namespace».Short (implode (lit "v11")))],
                    Con (some («namespace».Short (implode (lit "Inl"))))
                      [Con (some («namespace».Short (implode (lit "Nsignaturevalue")))) []]]])
            (Con (some («namespace».Short (implode (lit "None")))) [])
            (Mat (Ident («namespace».Short (implode (lit "v10"))))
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
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Mat (Ident («namespace».Short (implode (lit "v4"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    If
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v9"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v5"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "lexerProg"))
                                                    («namespace».Short (implode (lit "Sigt")))))
                                                [],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "lexerProg"))
                                                        («namespace».Short (implode (lit "Endt")))))
                                                    [],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "ptree_speclinelist"))),
                                          Ident («namespace».Short (implode (lit "v7")))])
                                      (Con (some («namespace».Short (implode (lit "None")))) [])),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                    Con (some («namespace».Short (implode (lit "None")))) [])])])])]))])

/- HOL4: parserProg_env_71 = write «ptree_signaturevalue» ptree_signaturevalue_v parserProg_env_70 -/
def parserProg_env_71 : sem_env v :=
  write (implode (lit "ptree_signaturevalue")) ptree_signaturevalue_v parserProg_env_70

/- HOL4: ptree_typeabbrevdec_v =
  Closure (merge_env parserProg_env_71 (merge_env lexerProg_env_24 init_env)) «v18»
    (Mat (Var (Short «v18»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v17»; Pvar «v16»],
         If
           (App Equality
              [App Opapp [Var (Short «fst»); Var (Short «v17»)];
               Con (SOME (Short «Inl»)) [Con (SOME (Short «Ntypeabbrevdec»)) []]])
           (Mat (Var (Short «v16»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
                Mat (Var (Short «v14»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                    Mat (Var (Short «v12»))
                      [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                        Mat (Var (Short «v10»))
                          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                            Mat (Var (Short «v8»))
                              [(Pcon (SOME (Short «[]»)) [],
                                If
                                  (Log Andalso
                                     (App Opapp
                                        [App Opapp [Var (Short «tokcheck»); Var (Short «v15»)];
                                         Con (SOME (Long «lexerProg» (Short «Typet»))) []])
                                     (App Opapp
                                        [App Opapp [Var (Short «tokcheck»); Var (Short «v11»)];
                                         Con (SOME (Long «lexerProg» (Short «Equalst»))) []]))
                                  (Mat (App Opapp [Var (Short «ptree_typename»); Var (Short «v13»)])
                                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                      (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                                       Mat (Var (Short «v5»))
                                         [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                           Mat
                                             (App Opapp
                                                [App Opapp [Var (Short «ptree_type»); Con (SOME (Short «Ntype»)) []];
                                                 Var (Short «v9»)])
                                             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                              (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                               Con (SOME (Short «Some»))
                                                 [Con (SOME (Long «Ast» (Short «Dtabbrev»)))
                                                    [App Opapp
                                                       [Var (Short «to_locs_1»);
                                                        App Opapp [Var (Short «snd»); Var (Short «v17»)]];
                                                     Var (Short «v4»); Var (Short «v3»); Var (Short «v2»)]])])])])
                                  (Con (SOME (Short «None»)) []));
                               (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «None»)) [])])])])])])
           (Con (SOME (Short «None»)) []))]) -/
def ptree_typeabbrevdec_v : v :=
  Closure (merge_env parserProg_env_71 (merge_env lexerProg_env_24 init_env)) (implode (lit "v18"))
    (Mat (Ident («namespace».Short (implode (lit "v18"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          If
            (App Equality
              [App Opapp
                  [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v17")))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con (some («namespace».Short (implode (lit "Ntypeabbrevdec")))) []]])
            (Mat (Ident («namespace».Short (implode (lit "v16"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                  Mat (Ident («namespace».Short (implode (lit "v14"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                        Mat (Ident («namespace».Short (implode (lit "v12"))))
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
                                          If
                                            (Log Andalso
                                              (App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                      Ident («namespace».Short (implode (lit "v15")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "lexerProg"))
                                                        («namespace».Short (implode (lit "Typet")))))
                                                    []])
                                              (App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                      Ident («namespace».Short (implode (lit "v11")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "lexerProg"))
                                                        («namespace».Short (implode (lit "Equalst")))))
                                                    []]))
                                            (Mat
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "ptree_typename"))),
                                                  Ident («namespace».Short (implode (lit "v13")))])
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v5"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                        Mat
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "ptree_type"))),
                                                                  Con (some («namespace».Short (implode (lit "Ntype"))))
                                                                    []],
                                                              Ident («namespace».Short (implode (lit "v9")))])
                                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                [Pvar (implode (lit "v2"))],
                                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Dtabbrev")))))
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "to_locs_1"))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "snd"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v17")))]],
                                                                      Ident («namespace».Short (implode (lit "v4"))),
                                                                      Ident («namespace».Short (implode (lit "v3"))),
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v2")))]])])])])
                                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                          Con (some («namespace».Short (implode (lit "None")))) [])])])])])])
            (Con (some («namespace».Short (implode (lit "None")))) []))])

/- HOL4: parserProg_env_72 = write «ptree_typeabbrevdec» ptree_typeabbrevdec_v parserProg_env_71 -/
def parserProg_env_72 : sem_env v :=
  write (implode (lit "ptree_typeabbrevdec")) ptree_typeabbrevdec_v parserProg_env_71

/- HOL4: ptree_decl_v =
  Recclosure (merge_env parserProg_env_72 (merge_env lexerProg_env_24 init_env))
    [(«ptree_decl»,«v37»,
      Mat (Var (Short «v37»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v36»; Pvar «v35»],
          Mat (Var (Short «v36»))
            [(Pcon NONE [Pvar «v34»; Pvar «v33»],
              If
                (App (Arith Not BoolT)
                   [App Equality [Var (Short «v34»); Con (SOME (Short «Inl»)) [Con (SOME (Short «Ndecl»)) []]]])
                (Con (SOME (Short «None»)) [])
                (Mat (Var (Short «v35»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «::»)) [Pvar «v32»; Pvar «v31»],
                     Mat (Var (Short «v31»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Mat
                           (Mat
                              (Mat (App Opapp [Var (Short «ptree_typedec»); Var (Short «v32»)])
                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                   Con (SOME (Short «Some»))
                                     [Con (SOME (Long «Ast» (Short «Dtype»)))
                                        [App Opapp [Var (Short «to_locs_1»); Var (Short «v33»)]; Var (Short «v2»)]])])
                              [(Pcon (SOME (Short «None»)) [],
                                App Opapp [Var (Short «ptree_typeabbrevdec»); Var (Short «v32»)]);
                               (Pcon (SOME (Short «Some»)) [Pvar «v3»],Con (SOME (Short «Some»)) [Var (Short «v3»)])])
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «ptree_structure»); Var (Short «v32»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v4»],Con (SOME (Short «Some»)) [Var (Short «v4»)])]);
                        (Pcon (SOME (Short «::»)) [Pvar «v30»; Pvar «v29»],
                         Mat (Var (Short «v29»))
                           [(Pcon (SOME (Short «[]»)) [],
                             Mat
                               (Mat
                                  (Mat
                                     (If
                                        (App Opapp
                                           [App Opapp [Var (Short «tokcheck»); Var (Short «v32»)];
                                            Con (SOME (Long «lexerProg» (Short «Funt»))) []])
                                        (Con (SOME (Short «Some»)) [Con NONE []]) (Con (SOME (Short «None»)) []))
                                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                      (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                                       Mat (App Opapp [Var (Short «ptree_andfdecls»); Var (Short «v30»)])
                                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                          (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                                           Con (SOME (Short «Some»))
                                             [Con (SOME (Long «Ast» (Short «Dletrec»)))
                                                [App Opapp [Var (Short «to_locs_1»); Var (Short «v33»)];
                                                 Var (Short «v5»)]])])])
                                  [(Pcon (SOME (Short «None»)) [],
                                    Mat
                                      (If
                                         (App Opapp
                                            [App Opapp [Var (Short «tokcheck»); Var (Short «v32»)];
                                             Con (SOME (Long «lexerProg» (Short «Exceptiont»))) []])
                                         (Con (SOME (Short «Some»)) [Con NONE []]) (Con (SOME (Short «None»)) []))
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v10»],
                                        Mat (App Opapp [Var (Short «ptree_dconstructor»); Var (Short «v30»)])
                                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                           (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                                            Mat (Var (Short «v9»))
                                              [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                                Con (SOME (Short «Some»))
                                                  [Con (SOME (Long «Ast» (Short «Dexn»)))
                                                     [App Opapp [Var (Short «to_locs_1»); Var (Short «v33»)];
                                                      Var (Short «v8»); Var (Short «v7»)]])])])]);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                                    Con (SOME (Short «Some»)) [Var (Short «v11»)])])
                               [(Pcon (SOME (Short «None»)) [],
                                 Mat
                                   (If
                                      (App Opapp
                                         [App Opapp [Var (Short «tokcheck»); Var (Short «v32»)];
                                          Con (SOME (Long «lexerProg» (Short «Opent»))) []])
                                      (Con (SOME (Short «Some»)) [Con NONE []]) (Con (SOME (Short «None»)) []))
                                   [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                    (Pcon (SOME (Short «Some»)) [Pvar «v13»],
                                     Mat (App Opapp [Var (Short «ptree_modpath»); Var (Short «v30»)])
                                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                        (Pcon (SOME (Short «Some»)) [Pvar «v12»],
                                         Con (SOME (Short «Some»))
                                           [Con (SOME (Long «Ast» (Short «Dopen»)))
                                              [App Opapp [Var (Short «to_locs_1»); Var (Short «v33»)];
                                               Var (Short «v12»)]])])]);
                                (Pcon (SOME (Short «Some»)) [Pvar «v14»],Con (SOME (Short «Some»)) [Var (Short «v14»)])]);
                            (Pcon (SOME (Short «::»)) [Pvar «v28»; Pvar «v27»],
                             Mat (Var (Short «v27»))
                               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                (Pcon (SOME (Short «::»)) [Pvar «v26»; Pvar «v25»],
                                 Mat (Var (Short «v25»))
                                   [(Pcon (SOME (Short «[]»)) [],
                                     Mat
                                       (If
                                          (App Opapp
                                             [App Opapp
                                                [Var (Short «tokcheckl»);
                                                 Con (SOME (Short «::»))
                                                   [Var (Short «v32»);
                                                    Con (SOME (Short «::»))
                                                      [Var (Short «v28»); Con (SOME (Short «[]»)) []]]];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «lexerProg» (Short «Valt»))) [];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «lexerProg» (Short «Equalst»))) [];
                                                    Con (SOME (Short «[]»)) []]]])
                                          (Con (SOME (Short «Some»)) [Con NONE []]) (Con (SOME (Short «None»)) []))
                                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                        (Pcon (SOME (Short «Some»)) [Pvar «v17»],
                                         Mat
                                           (App Opapp
                                              [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npattern»)) []];
                                               Var (Short «v30»)])
                                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                            (Pcon (SOME (Short «Some»)) [Pvar «v16»],
                                             Mat
                                               (App Opapp
                                                  [App Opapp [Var (Short «ptree_expr»); Con (SOME (Short «Ne»)) []];
                                                   Var (Short «v26»)])
                                               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                                                 Con (SOME (Short «Some»))
                                                   [Con (SOME (Long «Ast» (Short «Dlet»)))
                                                      [App Opapp [Var (Short «to_locs_1»); Var (Short «v33»)];
                                                       Var (Short «v16»); Var (Short «v15»)]])])])]);
                                    (Pcon (SOME (Short «::»)) [Pvar «v24»; Pvar «v23»],
                                     Mat (Var (Short «v23»))
                                       [(Pcon (SOME (Short «[]»)) [],
                                         Mat
                                           (If
                                              (App Opapp
                                                 [App Opapp
                                                    [Var (Short «tokcheckl»);
                                                     Con (SOME (Short «::»))
                                                       [Var (Short «v32»);
                                                        Con (SOME (Short «::»))
                                                          [Var (Short «v28»);
                                                           Con (SOME (Short «::»))
                                                             [Var (Short «v24»); Con (SOME (Short «[]»)) []]]]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «lexerProg» (Short «Localt»))) [];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «lexerProg» (Short «Int»))) [];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «lexerProg» (Short «Endt»))) [];
                                                           Con (SOME (Short «[]»)) []]]]])
                                              (Con (SOME (Short «Some»)) [Con NONE []]) (Con (SOME (Short «None»)) []))
                                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                            (Pcon (SOME (Short «Some»)) [Pvar «v20»],
                                             Mat (App Opapp [Var (Short «ptree_decls»); Var (Short «v30»)])
                                               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                (Pcon (SOME (Short «Some»)) [Pvar «v19»],
                                                 Mat (App Opapp [Var (Short «ptree_decls»); Var (Short «v26»)])
                                                   [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                    (Pcon (SOME (Short «Some»)) [Pvar «v18»],
                                                     Con (SOME (Short «Some»))
                                                       [Con (SOME (Long «Ast» (Short «Dlocal»)))
                                                          [Var (Short «v19»); Var (Short «v18»)]])])])]);
                                        (Pcon (SOME (Short «::»)) [Pvar «v22»; Pvar «v21»],Con (SOME (Short «None»)) [])])])])])])]))])]);
     («ptree_decls»,«v14»,
      Mat (Var (Short «v14»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v13»; Pvar «v12»],
          Mat (Var (Short «v13»))
            [(Pcon NONE [Pvar «v11»; Pvar «v10»],
              If
                (App (Arith Not BoolT)
                   [App Equality [Var (Short «v11»); Con (SOME (Short «Inl»)) [Con (SOME (Short «Ndecls»)) []]]])
                (Con (SOME (Short «None»)) [])
                (Mat (Var (Short «v12»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                     Mat (Var (Short «v8»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                         Mat (Var (Short «v6»))
                           [(Pcon (SOME (Short «[]»)) [],
                             If
                               (App Opapp
                                  [App Opapp [Var (Short «tokcheck»); Var (Short «v9»)];
                                   Con (SOME (Long «lexerProg» (Short «Semicolont»))) []])
                               (App Opapp [Var (Short «ptree_decls»); Var (Short «v7»)])
                               (Mat (App Opapp [Var (Short «ptree_decl»); Var (Short «v9»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                    Mat (App Opapp [Var (Short «ptree_decls»); Var (Short «v7»)])
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                        Con (SOME (Short «Some»))
                                          [Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]])])]));
                            (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])])]))])]);
     («ptree_structure»,«v37»,
      Mat (Var (Short «v37»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v36»; Pvar «v35»],
          Mat (Var (Short «v36»))
            [(Pcon NONE [Pvar «v34»; Pvar «v33»],
              If
                (App (Arith Not BoolT)
                   [App Equality [Var (Short «v34»); Con (SOME (Short «Inl»)) [Con (SOME (Short «Nstructure»)) []]]])
                (Con (SOME (Short «None»)) [])
                (Mat (Var (Short «v35»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «::»)) [Pvar «v32»; Pvar «v31»],
                     Mat (Var (Short «v31»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «::»)) [Pvar «v30»; Pvar «v29»],
                         Mat (Var (Short «v29»))
                           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «::»)) [Pvar «v28»; Pvar «v27»],
                             Mat (Var (Short «v27»))
                               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                (Pcon (SOME (Short «::»)) [Pvar «v26»; Pvar «v25»],
                                 Mat (Var (Short «v25»))
                                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                    (Pcon (SOME (Short «::»)) [Pvar «v24»; Pvar «v23»],
                                     Mat (Var (Short «v23»))
                                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                        (Pcon (SOME (Short «::»)) [Pvar «v22»; Pvar «v21»],
                                         Mat (Var (Short «v21»))
                                           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                            (Pcon (SOME (Short «::»)) [Pvar «v20»; Pvar «v19»],
                                             Mat (Var (Short «v19»))
                                               [(Pcon (SOME (Short «[]»)) [],
                                                 Mat
                                                   (If
                                                      (App Opapp
                                                         [App Opapp
                                                            [Var (Short «tokcheckl»);
                                                             Con (SOME (Short «::»))
                                                               [Var (Short «v24»);
                                                                Con (SOME (Short «::»))
                                                                  [Var (Short «v32»);
                                                                   Con (SOME (Short «::»))
                                                                     [Var (Short «v26»);
                                                                      Con (SOME (Short «::»))
                                                                        [Var (Short «v20»); Con (SOME (Short «[]»)) []]]]]];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «lexerProg» (Short «Structt»))) [];
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Long «lexerProg» (Short «Structuret»))) [];
                                                                Con (SOME (Short «::»))
                                                                  [Con (SOME (Long «lexerProg» (Short «Equalst»))) [];
                                                                   Con (SOME (Short «::»))
                                                                     [Con (SOME (Long «lexerProg» (Short «Endt»))) [];
                                                                      Con (SOME (Short «[]»)) []]]]]])
                                                      (Con (SOME (Short «Some»)) [Con NONE []])
                                                      (Con (SOME (Short «None»)) []))
                                                   [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                    (Pcon (SOME (Short «Some»)) [Pvar «v16»],
                                                     Mat (App Opapp [Var (Short «ptree_structname»); Var (Short «v30»)])
                                                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                        (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                                                         Mat
                                                           (Mat (Var (Short «v28»))
                                                              [(Pcon (SOME (Short «Lf»)) [Pvar «v2»],
                                                                Con (SOME (Short «None»)) []);
                                                               (Pcon (SOME (Short «Nd»)) [Pvar «v12»; Pvar «v11»],
                                                                If
                                                                  (App (Arith Not BoolT)
                                                                     [App Equality
                                                                        [App Opapp
                                                                           [Var (Short «fst»); Var (Short «v12»)];
                                                                         Con (SOME (Short «Inl»))
                                                                           [Con
                                                                              (SOME
                                                                                 (Short «Noptionalsignatureascription»))
                                                                              []]]]) (Con (SOME (Short «None»)) [])
                                                                  (Mat (Var (Short «v11»))
                                                                     [(Pcon (SOME (Short «[]»)) [],
                                                                       Con (SOME (Short «Some»))
                                                                         [Con (SOME (Short «None»)) []]);
                                                                      (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                                                                       Mat (Var (Short «v9»))
                                                                         [(Pcon (SOME (Short «[]»)) [],
                                                                           Con (SOME (Short «None»)) []);
                                                                          (Pcon (SOME (Short «::»))
                                                                             [Pvar «v8»; Pvar «v7»],
                                                                           Mat (Var (Short «v7»))
                                                                             [(Pcon (SOME (Short «[]»)) [],
                                                                               Mat
                                                                                 (If
                                                                                    (App Opapp
                                                                                       [App Opapp
                                                                                          [Var (Short «tokcheck»);
                                                                                           Var (Short «v10»)];
                                                                                        Con
                                                                                          (SOME
                                                                                             (Long «lexerProg»
                                                                                                (Short «Sealt»))) []])
                                                                                    (Con (SOME (Short «Some»))
                                                                                       [Con NONE []])
                                                                                    (Con (SOME (Short «None»)) []))
                                                                                 [(Pcon (SOME (Short «None»)) [],
                                                                                   Con (SOME (Short «None»)) []);
                                                                                  (Pcon (SOME (Short «Some»))
                                                                                     [Pvar «v4»],
                                                                                   Mat
                                                                                     (App Opapp
                                                                                        [Var
                                                                                           (Short «ptree_signaturevalue»);
                                                                                         Var (Short «v8»)])
                                                                                     [(Pcon (SOME (Short «None»)) [],
                                                                                       Con (SOME (Short «None»)) []);
                                                                                      (Pcon (SOME (Short «Some»))
                                                                                         [Pvar «v3»],
                                                                                       Con (SOME (Short «Some»))
                                                                                         [Con (SOME (Short «Some»))
                                                                                            [Con NONE []]])])]);
                                                                              (Pcon (SOME (Short «::»))
                                                                                 [Pvar «v6»; Pvar «v5»],
                                                                               Con (SOME (Short «None»)) [])])])]))])
                                                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                            (Pcon (SOME (Short «Some»)) [Pvar «v14»],
                                                             Mat
                                                               (App Opapp [Var (Short «ptree_decls»); Var (Short «v22»)])
                                                               [(Pcon (SOME (Short «None»)) [],
                                                                 Con (SOME (Short «None»)) []);
                                                                (Pcon (SOME (Short «Some»)) [Pvar «v13»],
                                                                 Con (SOME (Short «Some»))
                                                                   [Con (SOME (Long «Ast» (Short «Dmod»)))
                                                                      [Var (Short «v15»); Var (Short «v13»)]])])])])]);
                                                (Pcon (SOME (Short «::»)) [Pvar «v18»; Pvar «v17»],
                                                 Con (SOME (Short «None»)) [])])])])])])])])]))])])] «ptree_decl» -/
def ptree_decl_v : v :=
  Recclosure (merge_env parserProg_env_72 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "ptree_decl"), implode (lit "v37"),
        Mat (Ident («namespace».Short (implode (lit "v37"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
              Mat (Ident («namespace».Short (implode (lit "v36"))))
                [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                    If
                      (App (Arith ast.Not BoolT)
                        [App Equality
                            [Ident («namespace».Short (implode (lit "v34"))),
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con (some («namespace».Short (implode (lit "Ndecl")))) []]]])
                      (Con (some («namespace».Short (implode (lit "None")))) [])
                      (Mat (Ident («namespace».Short (implode (lit "v35"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                            Mat (Ident («namespace».Short (implode (lit "v31"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Mat
                                    (Mat
                                      (Mat
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "ptree_typedec"))),
                                            Ident («namespace».Short (implode (lit "v32")))])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v2"))],
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Dtype")))))
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "to_locs_1"))),
                                                        Ident («namespace».Short (implode (lit "v33")))],
                                                    Ident («namespace».Short (implode (lit "v2")))]])])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "ptree_typeabbrevdec"))),
                                              Ident («namespace».Short (implode (lit "v32")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v3"))],
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v3")))])])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "ptree_structure"))),
                                            Ident («namespace».Short (implode (lit "v32")))]),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v4"))],
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident («namespace».Short (implode (lit "v4")))])]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                                  Mat (Ident («namespace».Short (implode (lit "v29"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Mat
                                          (Mat
                                            (Mat
                                              (If
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                        Ident («namespace».Short (implode (lit "v32")))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "lexerProg"))
                                                          («namespace».Short (implode (lit "Funt")))))
                                                      []])
                                                (Con (some («namespace».Short (implode (lit "Some")))) [Con none []])
                                                (Con (some («namespace».Short (implode (lit "None")))) []))
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v6"))],
                                                  Mat
                                                    (App Opapp
                                                      [Ident («namespace».Short (implode (lit "ptree_andfdecls"))),
                                                        Ident («namespace».Short (implode (lit "v30")))])
                                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                          [Pvar (implode (lit "v5"))],
                                                        Con (some («namespace».Short (implode (lit "Some"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Dletrec")))))
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short (implode (lit "to_locs_1"))),
                                                                    Ident («namespace».Short (implode (lit "v33")))],
                                                                Ident («namespace».Short (implode (lit "v5")))]])])])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Mat
                                                  (If
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                            Ident («namespace».Short (implode (lit "v32")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "lexerProg"))
                                                              («namespace».Short (implode (lit "Exceptiont")))))
                                                          []])
                                                    (Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con none []])
                                                    (Con (some («namespace».Short (implode (lit "None")))) []))
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v10"))],
                                                      Mat
                                                        (App Opapp
                                                          [Ident
                                                              («namespace».Short (implode (lit "ptree_dconstructor"))),
                                                            Ident («namespace».Short (implode (lit "v30")))])
                                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                              [Pvar (implode (lit "v9"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v9"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v8")),
                                                                      Pvar (implode (lit "v7"))],
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short (implode (lit "Dexn")))))
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "to_locs_1"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v33")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v8"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v7")))]])])])]),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v11"))],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident («namespace».Short (implode (lit "v11")))])])
                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                              Mat
                                                (If
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "tokcheck"))),
                                                          Ident («namespace».Short (implode (lit "v32")))],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "lexerProg"))
                                                            («namespace».Short (implode (lit "Opent")))))
                                                        []])
                                                  (Con (some («namespace».Short (implode (lit "Some")))) [Con none []])
                                                  (Con (some («namespace».Short (implode (lit "None")))) []))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v13"))],
                                                    Mat
                                                      (App Opapp
                                                        [Ident («namespace».Short (implode (lit "ptree_modpath"))),
                                                          Ident («namespace».Short (implode (lit "v30")))])
                                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                            [Pvar (implode (lit "v12"))],
                                                          Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Dopen")))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "to_locs_1"))),
                                                                      Ident («namespace».Short (implode (lit "v33")))],
                                                                  Ident
                                                                    («namespace».Short (implode (lit "v12")))]])])]),
                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                [Pvar (implode (lit "v14"))],
                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                [Ident («namespace».Short (implode (lit "v14")))])]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                                        Mat (Ident («namespace».Short (implode (lit "v27"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                              Mat (Ident («namespace».Short (implode (lit "v25"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    Mat
                                                      (If
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v32"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v28"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "lexerProg"))
                                                                      («namespace».Short (implode (lit "Valt")))))
                                                                  [],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "lexerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Equalst")))))
                                                                      [],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]])
                                                        (Con (some («namespace».Short (implode (lit "Some"))))
                                                          [Con none []])
                                                        (Con (some («namespace».Short (implode (lit "None")))) []))
                                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                            [Pvar (implode (lit "v17"))],
                                                          Mat
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "ptree_pattern"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Npattern"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v30")))])
                                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  []),
                                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                  [Pvar (implode (lit "v16"))],
                                                                Mat
                                                                  (App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "ptree_expr"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "Ne"))))
                                                                            []],
                                                                      Ident («namespace».Short (implode (lit "v26")))])
                                                                  [(Pcon
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        []),
                                                                    (Pcon
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Pvar (implode (lit "v15"))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Dlet")))))
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "to_locs_1"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v33")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v16"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v15")))]])])])]),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v23"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                          Mat
                                                            (If
                                                              (App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "tokcheckl"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v32"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v28"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v24"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "lexerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Localt")))))
                                                                        [],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "lexerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Int")))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "lexerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Endt")))))
                                                                                [],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]])
                                                              (Con (some («namespace».Short (implode (lit "Some"))))
                                                                [Con none []])
                                                              (Con (some («namespace».Short (implode (lit "None"))))
                                                                []))
                                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  []),
                                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                  [Pvar (implode (lit "v20"))],
                                                                Mat
                                                                  (App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "ptree_decls"))),
                                                                      Ident («namespace».Short (implode (lit "v30")))])
                                                                  [(Pcon
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        []),
                                                                    (Pcon
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Pvar (implode (lit "v19"))],
                                                                      Mat
                                                                        (App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "ptree_decls"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v26")))])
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
                                                                              [Pvar (implode (lit "v18"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Dlocal")))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v19"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v18")))]])])])]),
                                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                                            [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                                          Con (some («namespace».Short (implode (lit "None"))))
                                                            [])])])])])])]))])]),
      (implode (lit "ptree_decls"), implode (lit "v14"),
        Mat (Ident («namespace».Short (implode (lit "v14"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Mat (Ident («namespace».Short (implode (lit "v13"))))
                [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                    If
                      (App (Arith ast.Not BoolT)
                        [App Equality
                            [Ident («namespace».Short (implode (lit "v11"))),
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con (some («namespace».Short (implode (lit "Ndecls")))) []]]])
                      (Con (some («namespace».Short (implode (lit "None")))) [])
                      (Mat (Ident («namespace».Short (implode (lit "v12"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []]),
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
                                                    («namespace».Short (implode (lit "Semicolont")))))
                                                []])
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "ptree_decls"))),
                                              Ident («namespace».Short (implode (lit "v7")))])
                                          (Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "ptree_decl"))),
                                                Ident («namespace».Short (implode (lit "v9")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v3"))],
                                                Mat
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "ptree_decls"))),
                                                      Ident («namespace».Short (implode (lit "v7")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v2"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v3"))),
                                                              Ident («namespace».Short (implode (lit "v2")))]])])])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])]))])]),
      (implode (lit "ptree_structure"), implode (lit "v37"),
        Mat (Ident («namespace».Short (implode (lit "v37"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
              Mat (Ident («namespace».Short (implode (lit "v36"))))
                [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                    If
                      (App (Arith ast.Not BoolT)
                        [App Equality
                            [Ident («namespace».Short (implode (lit "v34"))),
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con (some («namespace».Short (implode (lit "Nstructure")))) []]]])
                      (Con (some («namespace».Short (implode (lit "None")))) [])
                      (Mat (Ident («namespace».Short (implode (lit "v35"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                            Mat (Ident («namespace».Short (implode (lit "v31"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                                  Mat (Ident («namespace».Short (implode (lit "v29"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                                        Mat (Ident («namespace».Short (implode (lit "v27"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                              Mat (Ident («namespace».Short (implode (lit "v25"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v23"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                                            [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v21"))))
                                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  []),
                                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                                  [Pvar (implode (lit "v20")),
                                                                    Pvar (implode (lit "v19"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v19"))))
                                                                  [(Pcon (some («namespace».Short (implode (lit "[]"))))
                                                                        [],
                                                                      Mat
                                                                        (If
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "tokcheckl"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v24"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v32"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v26"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v20"))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []]]]]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "lexerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Structt")))))
                                                                                    [],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "lexerProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Structuret")))))
                                                                                        [],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "lexerProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Equalst")))))
                                                                                            [],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "lexerProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Endt")))))
                                                                                                [],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []]]]]])
                                                                          (Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [Con none []])
                                                                          (Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "None"))))
                                                                            []))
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
                                                                              [Pvar (implode (lit "v16"))],
                                                                            Mat
                                                                              (App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "ptree_structname"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v30")))])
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
                                                                                    [Pvar (implode (lit "v15"))],
                                                                                  Mat
                                                                                    (Mat
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v28"))))
                                                                                      [(Pcon
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "Lf"))))
                                                                                            [Pvar (implode (lit "v2"))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "None"))))
                                                                                            []),
                                                                                        (Pcon
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "Nd"))))
                                                                                            [Pvar (implode (lit "v12")),
                                                                                              Pvar
                                                                                                (implode (lit "v11"))],
                                                                                          If
                                                                                            (App (Arith ast.Not BoolT)
                                                                                              [App Equality
                                                                                                  [App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "fst"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v12")))],
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Inl"))))
                                                                                                      [Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Noptionalsignatureascription"))))
                                                                                                          []]]])
                                                                                            (Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "None"))))
                                                                                              [])
                                                                                            (Mat
                                                                                              (Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v11"))))
                                                                                              [(Pcon
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    [],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Some"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "None"))))
                                                                                                        []]),
                                                                                                (Pcon
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Pvar
                                                                                                        (implode
                                                                                                          (lit "v10")),
                                                                                                      Pvar
                                                                                                        (implode
                                                                                                          (lit "v9"))],
                                                                                                  Mat
                                                                                                    (Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v9"))))
                                                                                                    [(Pcon
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "[]"))))
                                                                                                          [],
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "None"))))
                                                                                                          []),
                                                                                                      (Pcon
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Pvar
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v8")),
                                                                                                            Pvar
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v7"))],
                                                                                                        Mat
                                                                                                          (Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v7"))))
                                                                                                          [(Pcon
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "[]"))))
                                                                                                                [],
                                                                                                              Mat
                                                                                                                (If
                                                                                                                  (App
                                                                                                                    Opapp
                                                                                                                    [App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "tokcheck"))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v10")))],
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Long
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "lexerProg"))
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Sealt")))))
                                                                                                                        []])
                                                                                                                  (Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Some"))))
                                                                                                                    [Con
                                                                                                                        none
                                                                                                                        []])
                                                                                                                  (Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "None"))))
                                                                                                                    []))
                                                                                                                [(Pcon
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "None"))))
                                                                                                                      [],
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "None"))))
                                                                                                                      []),
                                                                                                                  (Pcon
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Some"))))
                                                                                                                      [Pvar
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v4"))],
                                                                                                                    Mat
                                                                                                                      (App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "ptree_signaturevalue"))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v8")))])
                                                                                                                      [(Pcon
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "None"))))
                                                                                                                            [],
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "None"))))
                                                                                                                            []),
                                                                                                                        (Pcon
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Some"))))
                                                                                                                            [Pvar
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v3"))],
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Some"))))
                                                                                                                            [Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Some"))))
                                                                                                                                [Con
                                                                                                                                    none
                                                                                                                                    []]])])]),
                                                                                                            (Pcon
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Pvar
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v6")),
                                                                                                                  Pvar
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v5"))],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "None"))))
                                                                                                                [])])])]))])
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
                                                                                          [Pvar (implode (lit "v14"))],
                                                                                        Mat
                                                                                          (App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "ptree_decls"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v22")))])
                                                                                          [(Pcon
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "None"))))
                                                                                                [],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "None"))))
                                                                                                []),
                                                                                            (Pcon
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Some"))))
                                                                                                [Pvar
                                                                                                    (implode
                                                                                                      (lit "v13"))],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Some"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "Ast"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Dmod")))))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v15"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v13")))]])])])])]),
                                                                    (Pcon
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Pvar (implode (lit "v18")),
                                                                          Pvar (implode (lit "v17"))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        [])])])])])])])])]))])])]
    (implode (lit "ptree_decl"))

end parserProg
