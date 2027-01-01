import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg15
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

/- HOL4: ptree_decls_v =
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
                                                 Con (SOME (Short «None»)) [])])])])])])])])]))])])] «ptree_decls» -/
def ptree_decls_v : v :=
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
    (implode (lit "ptree_decls"))

/- HOL4: ptree_structure_v =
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
                                                 Con (SOME (Short «None»)) [])])])])])])])])]))])])] «ptree_structure» -/
def ptree_structure_v : v :=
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
    (implode (lit "ptree_structure"))

/- HOL4: parserProg_env_73 =
  write «ptree_decl» ptree_decl_v
    (write «ptree_decls» ptree_decls_v (write «ptree_structure» ptree_structure_v parserProg_env_72)) -/
def parserProg_env_73 : sem_env v :=
  write (implode (lit "ptree_decl")) ptree_decl_v
    (write (implode (lit "ptree_decls")) ptree_decls_v
      (write (implode (lit "ptree_structure")) ptree_structure_v parserProg_env_72))

/- HOL4: ptree_nonetopleveldecs_v =
  Recclosure (merge_env parserProg_env_73 (merge_env lexerProg_env_24 init_env))
    [(«ptree_topleveldecs»,«v16»,
      Mat (Var (Short «v16»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v15»; Pvar «v14»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v15»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Ntopleveldecs»)) []]]]) (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v14»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Con (SOME (Short «[]»)) []]);
                (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                 Mat (Var (Short «v12»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                     Mat (Var (Short «v10»))
                       [(Pcon (SOME (Short «[]»)) [],
                         If
                           (App Opapp
                              [App Opapp [Var (Short «tokcheck»); Var (Short «v13»)];
                               Con (SOME (Long «lexerProg» (Short «Semicolont»))) []])
                           (App Opapp [Var (Short «ptree_topleveldecs»); Var (Short «v11»)])
                           (Mat (App Opapp [Var (Short «ptree_decl»); Var (Short «v13»)])
                              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                               (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                Mat (App Opapp [Var (Short «ptree_nonetopleveldecs»); Var (Short «v11»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                    Con (SOME (Short «Some»))
                                      [Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]])])]));
                        (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                         Mat (Var (Short «v8»))
                           [(Pcon (SOME (Short «[]»)) [],
                             If
                               (App Opapp
                                  [App Opapp [Var (Short «tokcheck»); Var (Short «v11»)];
                                   Con (SOME (Long «lexerProg» (Short «Semicolont»))) []])
                               (Mat
                                  (App Opapp
                                     [App Opapp [Var (Short «ptree_expr»); Con (SOME (Short «Ne»)) []];
                                      Var (Short «v13»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                                    Mat (App Opapp [Var (Short «ptree_topleveldecs»); Var (Short «v9»)])
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                        Con (SOME (Short «Some»))
                                          [Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «Dlet»)))
                                                [App Opapp
                                                   [Var (Short «to_locs_1»);
                                                    App Opapp [Var (Short «snd»); Var (Short «v15»)]];
                                                 Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «it»)];
                                                 Var (Short «v5»)]; Var (Short «v4»)]])])])
                               (Con (SOME (Short «None»)) []));
                            (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «None»)) [])])])])]))]);
     («ptree_nonetopleveldecs»,«v12»,
      Mat (Var (Short «v12»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v11»; Pvar «v10»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v11»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Nnonetopleveldecs»)) []]]])
            (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v10»))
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
                           (App Opapp [Var (Short «ptree_topleveldecs»); Var (Short «v7»)])
                           (Mat (App Opapp [Var (Short «ptree_decl»); Var (Short «v9»)])
                              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                               (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                Mat (App Opapp [Var (Short «ptree_nonetopleveldecs»); Var (Short «v7»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                    Con (SOME (Short «Some»))
                                      [Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]])])]));
                        (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])])]))])]
    «ptree_nonetopleveldecs» -/
def ptree_nonetopleveldecs_v : v :=
  Recclosure (merge_env parserProg_env_73 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "ptree_topleveldecs"), implode (lit "v16"),
        Mat (Ident («namespace».Short (implode (lit "v16"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              If
                (App (Arith ast.Not BoolT)
                  [App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v15")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Ntopleveldecs")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Mat (Ident («namespace».Short (implode (lit "v14"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Con (some («namespace».Short (implode (lit "[]")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Mat (Ident («namespace».Short (implode (lit "v12"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                            Mat (Ident («namespace».Short (implode (lit "v10"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  If
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "tokcheck"))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "lexerProg"))
                                              («namespace».Short (implode (lit "Semicolont")))))
                                          []])
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "ptree_topleveldecs"))),
                                        Ident («namespace».Short (implode (lit "v11")))])
                                    (Mat
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "ptree_decl"))),
                                          Ident («namespace».Short (implode (lit "v13")))])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v3"))],
                                          Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "ptree_nonetopleveldecs"))),
                                                Ident («namespace».Short (implode (lit "v11")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v2"))],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v3"))),
                                                        Ident («namespace».Short (implode (lit "v2")))]])])])),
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
                                                    («namespace».Short (implode (lit "Semicolont")))))
                                                []])
                                          (Mat
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_expr"))),
                                                    Con (some («namespace».Short (implode (lit "Ne")))) []],
                                                Ident («namespace».Short (implode (lit "v13")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v5"))],
                                                Mat
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "ptree_topleveldecs"))),
                                                      Ident («namespace».Short (implode (lit "v9")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v4"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Dlet")))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "to_locs_1"))),
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "snd"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v15")))]],
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Pvar")))))
                                                                    [Lit (StrLit (implode (lit "it")))],
                                                                  Ident («namespace».Short (implode (lit "v5")))],
                                                              Ident («namespace».Short (implode (lit "v4")))]])])])
                                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])]))]),
      (implode (lit "ptree_nonetopleveldecs"), implode (lit "v12"),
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
                          [Con (some («namespace».Short (implode (lit "Nnonetopleveldecs")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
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
                                      [Ident («namespace».Short (implode (lit "ptree_topleveldecs"))),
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
                                              [Ident («namespace».Short (implode (lit "ptree_nonetopleveldecs"))),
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
                                  Con (some («namespace».Short (implode (lit "None")))) [])])])]))])]
    (implode (lit "ptree_nonetopleveldecs"))

/- HOL4: ptree_topleveldecs_v =
  Recclosure (merge_env parserProg_env_73 (merge_env lexerProg_env_24 init_env))
    [(«ptree_topleveldecs»,«v16»,
      Mat (Var (Short «v16»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v15»; Pvar «v14»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v15»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Ntopleveldecs»)) []]]]) (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v14»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Con (SOME (Short «[]»)) []]);
                (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                 Mat (Var (Short «v12»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                     Mat (Var (Short «v10»))
                       [(Pcon (SOME (Short «[]»)) [],
                         If
                           (App Opapp
                              [App Opapp [Var (Short «tokcheck»); Var (Short «v13»)];
                               Con (SOME (Long «lexerProg» (Short «Semicolont»))) []])
                           (App Opapp [Var (Short «ptree_topleveldecs»); Var (Short «v11»)])
                           (Mat (App Opapp [Var (Short «ptree_decl»); Var (Short «v13»)])
                              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                               (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                Mat (App Opapp [Var (Short «ptree_nonetopleveldecs»); Var (Short «v11»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                    Con (SOME (Short «Some»))
                                      [Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]])])]));
                        (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                         Mat (Var (Short «v8»))
                           [(Pcon (SOME (Short «[]»)) [],
                             If
                               (App Opapp
                                  [App Opapp [Var (Short «tokcheck»); Var (Short «v11»)];
                                   Con (SOME (Long «lexerProg» (Short «Semicolont»))) []])
                               (Mat
                                  (App Opapp
                                     [App Opapp [Var (Short «ptree_expr»); Con (SOME (Short «Ne»)) []];
                                      Var (Short «v13»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                                    Mat (App Opapp [Var (Short «ptree_topleveldecs»); Var (Short «v9»)])
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                        Con (SOME (Short «Some»))
                                          [Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «Dlet»)))
                                                [App Opapp
                                                   [Var (Short «to_locs_1»);
                                                    App Opapp [Var (Short «snd»); Var (Short «v15»)]];
                                                 Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «it»)];
                                                 Var (Short «v5»)]; Var (Short «v4»)]])])])
                               (Con (SOME (Short «None»)) []));
                            (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «None»)) [])])])])]))]);
     («ptree_nonetopleveldecs»,«v12»,
      Mat (Var (Short «v12»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v11»; Pvar «v10»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v11»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Nnonetopleveldecs»)) []]]])
            (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v10»))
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
                           (App Opapp [Var (Short «ptree_topleveldecs»); Var (Short «v7»)])
                           (Mat (App Opapp [Var (Short «ptree_decl»); Var (Short «v9»)])
                              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                               (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                Mat (App Opapp [Var (Short «ptree_nonetopleveldecs»); Var (Short «v7»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                    Con (SOME (Short «Some»))
                                      [Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]])])]));
                        (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])])]))])]
    «ptree_topleveldecs» -/
def ptree_topleveldecs_v : v :=
  Recclosure (merge_env parserProg_env_73 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "ptree_topleveldecs"), implode (lit "v16"),
        Mat (Ident («namespace».Short (implode (lit "v16"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              If
                (App (Arith ast.Not BoolT)
                  [App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v15")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Ntopleveldecs")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Mat (Ident («namespace».Short (implode (lit "v14"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Con (some («namespace».Short (implode (lit "[]")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Mat (Ident («namespace».Short (implode (lit "v12"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                            Mat (Ident («namespace».Short (implode (lit "v10"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  If
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "tokcheck"))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "lexerProg"))
                                              («namespace».Short (implode (lit "Semicolont")))))
                                          []])
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "ptree_topleveldecs"))),
                                        Ident («namespace».Short (implode (lit "v11")))])
                                    (Mat
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "ptree_decl"))),
                                          Ident («namespace».Short (implode (lit "v13")))])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v3"))],
                                          Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "ptree_nonetopleveldecs"))),
                                                Ident («namespace».Short (implode (lit "v11")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v2"))],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v3"))),
                                                        Ident («namespace».Short (implode (lit "v2")))]])])])),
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
                                                    («namespace».Short (implode (lit "Semicolont")))))
                                                []])
                                          (Mat
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ptree_expr"))),
                                                    Con (some («namespace».Short (implode (lit "Ne")))) []],
                                                Ident («namespace».Short (implode (lit "v13")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v5"))],
                                                Mat
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "ptree_topleveldecs"))),
                                                      Ident («namespace».Short (implode (lit "v9")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v4"))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Dlet")))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "to_locs_1"))),
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "snd"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v15")))]],
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Pvar")))))
                                                                    [Lit (StrLit (implode (lit "it")))],
                                                                  Ident («namespace».Short (implode (lit "v5")))],
                                                              Ident («namespace».Short (implode (lit "v4")))]])])])
                                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])]))]),
      (implode (lit "ptree_nonetopleveldecs"), implode (lit "v12"),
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
                          [Con (some («namespace».Short (implode (lit "Nnonetopleveldecs")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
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
                                      [Ident («namespace».Short (implode (lit "ptree_topleveldecs"))),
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
                                              [Ident («namespace».Short (implode (lit "ptree_nonetopleveldecs"))),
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
                                  Con (some («namespace».Short (implode (lit "None")))) [])])])]))])]
    (implode (lit "ptree_topleveldecs"))

/- HOL4: parserProg_env_74 =
  write «ptree_topleveldecs» ptree_topleveldecs_v
    (write «ptree_nonetopleveldecs» ptree_nonetopleveldecs_v parserProg_env_73) -/
def parserProg_env_74 : sem_env v :=
  write (implode (lit "ptree_topleveldecs")) ptree_topleveldecs_v
    (write (implode (lit "ptree_nonetopleveldecs")) ptree_nonetopleveldecs_v parserProg_env_73)

/- HOL4: parserProg_env_75 =
  write_cons «Error_1» (1,TypeStamp «Error_1» 173 8)
    (write_cons «Not» (2,TypeStamp «Not» 173 7)
       (write_cons «Rpt» (2,TypeStamp «Rpt» 173 6)
          (write_cons «Choice» (3,TypeStamp «Choice» 173 5)
             (write_cons «Seq_2» (3,TypeStamp «Seq_2» 173 4)
                (write_cons «Nt_1» (2,TypeStamp «Nt_1» 173 3)
                   (write_cons «Tok_1» (2,TypeStamp «Tok_1» 173 2)
                      (write_cons «Any» (1,TypeStamp «Any» 173 1)
                         (write_cons «Empty» (1,TypeStamp «Empty» 173 0) parserProg_env_74)))))))) -/
def parserProg_env_75 : sem_env v :=
  write_cons (implode (lit "Error_1")) (1, TypeStamp (implode (lit "Error_1")) 173 8)
    (write_cons (implode (lit "Not")) (2, TypeStamp (implode (lit "Not")) 173 7)
      (write_cons (implode (lit "Rpt")) (2, TypeStamp (implode (lit "Rpt")) 173 6)
        (write_cons (implode (lit "Choice")) (3, TypeStamp (implode (lit "Choice")) 173 5)
          (write_cons (implode (lit "Seq_2")) (3, TypeStamp (implode (lit "Seq_2")) 173 4)
            (write_cons (implode (lit "Nt_1")) (2, TypeStamp (implode (lit "Nt_1")) 173 3)
              (write_cons (implode (lit "Tok_1")) (2, TypeStamp (implode (lit "Tok_1")) 173 2)
                (write_cons (implode (lit "Any")) (1, TypeStamp (implode (lit "Any")) 173 1)
                  (write_cons (implode (lit "Empty")) (1, TypeStamp (implode (lit "Empty")) 173 0)
                    parserProg_env_74))))))))

/- HOL4: option_guard_v =
  Closure (merge_env parserProg_env_75 (merge_env lexerProg_env_24 init_env)) «v1»
    (If (Var (Short «v1»)) (Con (SOME (Short «Some»)) [Con NONE []]) (Con (SOME (Short «None»)) [])) -/
def option_guard_v : v :=
  Closure (merge_env parserProg_env_75 (merge_env lexerProg_env_24 init_env)) (implode (lit "v1"))
    (If (Ident («namespace».Short (implode (lit "v1"))))
      (Con (some («namespace».Short (implode (lit "Some")))) [Con none []])
      (Con (some («namespace».Short (implode (lit "None")))) []))

/- HOL4: parserProg_env_76 = write «option_guard» option_guard_v parserProg_env_75 -/
def parserProg_env_76 : sem_env v := write (implode (lit "option_guard")) option_guard_v parserProg_env_75

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def unknown_loc_v : v := (HOL.Aux.specPick fun x => LOCATION_LOCS_TYPE unknown_loc x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env parserProg_env_76 (merge_env lexerProg_env_24 init_env))
          (Con (some («namespace».Short (implode (lit "Locs"))))
            [Con (some («namespace».Short (implode (lit "Unknownpt")))) [],
              Con (some («namespace».Short (implode (lit "Unknownpt")))) []])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "Locs"))))
              [Con (some («namespace».Short (implode (lit "Unknownpt")))) [],
                Con (some («namespace».Short (implode (lit "Unknownpt")))) []]) →
          refs' = [])).val

/- HOL4: parserProg_env_77 = write «unknown_loc» unknown_loc_v parserProg_env_76 -/
def parserProg_env_77 : sem_env v := write (implode (lit "unknown_loc")) unknown_loc_v parserProg_env_76

/- HOL4: merge_locs_v =
  Closure (merge_env parserProg_env_77 (merge_env lexerProg_env_24 init_env)) «v6»
    (Fun «v5»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Locs»)) [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «Locs»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «Locs»)) [Var (Short «v4»); Var (Short «v1»)])])])) -/
def merge_locs_v : v :=
  Closure (merge_env parserProg_env_77 (merge_env lexerProg_env_24 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Locs")))) [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "Locs"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Locs"))))
                    [Ident («namespace».Short (implode (lit "v4"))),
                      Ident («namespace».Short (implode (lit "v1")))])])]))

/- HOL4: parserProg_env_78 = write «merge_locs» merge_locs_v parserProg_env_77 -/
def parserProg_env_78 : sem_env v := write (implode (lit "merge_locs")) merge_locs_v parserProg_env_77

/- HOL4: merge_list_locs_v =
  Recclosure (merge_env parserProg_env_78 (merge_env lexerProg_env_24 init_env))
    [(«merge_list_locs»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Var (Short «unknown_loc»));
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v5»))
            [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
             (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v3»))
                [(Pcon (SOME (Short «[]»)) [],
                  App Opapp [App Opapp [Var (Short «merge_locs»); Var (Short «v6»)]; Var (Short «v4»)]);
                 (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                  App Opapp
                    [Var (Short «merge_list_locs»);
                     Con (SOME (Short «::»))
                       [Var (Short «v6»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])])])]
    «merge_list_locs» -/
def merge_list_locs_v : v :=
  Recclosure (merge_env parserProg_env_78 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "merge_list_locs"), implode (lit "v7"),
        Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Ident («namespace».Short (implode (lit "unknown_loc")))),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Ident («namespace».Short (implode (lit "v6")))),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "merge_locs"))),
                                  Ident («namespace».Short (implode (lit "v6")))],
                              Ident («namespace».Short (implode (lit "v4")))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "merge_list_locs"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v6"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]]])])])])]
    (implode (lit "merge_list_locs"))

/- HOL4: parserProg_env_79 = write «merge_list_locs» merge_list_locs_v parserProg_env_78 -/
def parserProg_env_79 : sem_env v :=
  write (implode (lit "merge_list_locs")) merge_list_locs_v parserProg_env_78

/- HOL4: ptree_loc_v =
  Closure (merge_env parserProg_env_79 (merge_env lexerProg_env_24 init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v3»],
         Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]);
        (Pcon (SOME (Short «Nd»)) [Pvar «v7»; Pvar «v6»],
         Mat (Var (Short «v7»)) [(Pcon NONE [Pvar «v5»; Pvar «v4»],Var (Short «v4»))])]) -/
def ptree_loc_v : v :=
  Closure (merge_env parserProg_env_79 (merge_env lexerProg_env_24 init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Ident («namespace».Short (implode (lit "v1"))))]),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
          Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Ident («namespace».Short (implode (lit "v4"))))])])

/- HOL4: parserProg_env_80 = write «ptree_loc» ptree_loc_v parserProg_env_79 -/
def parserProg_env_80 : sem_env v := write (implode (lit "ptree_loc")) ptree_loc_v parserProg_env_79

/- HOL4: ptree_list_loc_v =
  Closure (merge_env parserProg_env_80 (merge_env lexerProg_env_24 init_env)) «v1»
    (App Opapp
       [Var (Short «merge_list_locs»);
        App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «ptree_loc»)]; Var (Short «v1»)]]) -/
def ptree_list_loc_v : v :=
  Closure (merge_env parserProg_env_80 (merge_env lexerProg_env_24 init_env)) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "merge_list_locs"))),
        App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                Ident («namespace».Short (implode (lit "ptree_loc")))],
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: parserProg_env_81 = write «ptree_list_loc» ptree_list_loc_v parserProg_env_80 -/
def parserProg_env_81 : sem_env v := write (implode (lit "ptree_list_loc")) ptree_list_loc_v parserProg_env_80

/- HOL4: bindnt0_v =
  Closure (merge_env parserProg_env_81 (merge_env lexerProg_env_24 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Short «Nd»))
          [Con NONE
             [Con (SOME (Short «Inl»)) [Var (Short «v2»)]; App Opapp [Var (Short «ptree_list_loc»); Var (Short «v1»)]];
           Var (Short «v1»)])) -/
def bindnt0_v : v :=
  Closure (merge_env parserProg_env_81 (merge_env lexerProg_env_24 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Short (implode (lit "Nd"))))
        [Con none
            [Con (some («namespace».Short (implode (lit "Inl")))) [Ident («namespace».Short (implode (lit "v2")))],
              App Opapp
                [Ident («namespace».Short (implode (lit "ptree_list_loc"))),
                  Ident («namespace».Short (implode (lit "v1")))]],
          Ident («namespace».Short (implode (lit "v1")))]))

/- HOL4: parserProg_env_82 = write «bindnt0» bindnt0_v parserProg_env_81 -/
def parserProg_env_82 : sem_env v := write (implode (lit "bindnt0")) bindnt0_v parserProg_env_81

/- HOL4: bindnt_v =
  Closure (merge_env parserProg_env_82 (merge_env lexerProg_env_24 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Short «::»))
          [App Opapp [App Opapp [Var (Short «bindnt0»); Var (Short «v2»)]; Var (Short «v1»)];
           Con (SOME (Short «[]»)) []])) -/
def bindnt_v : v :=
  Closure (merge_env parserProg_env_82 (merge_env lexerProg_env_24 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "bindnt0"))), Ident («namespace».Short (implode (lit "v2")))],
              Ident («namespace».Short (implode (lit "v1")))],
          Con (some («namespace».Short (implode (lit "[]")))) []]))

/- HOL4: parserProg_env_83 = write «bindnt» bindnt_v parserProg_env_82 -/
def parserProg_env_83 : sem_env v := write (implode (lit "bindnt")) bindnt_v parserProg_env_82

/- HOL4: mktoklf_v =
  Closure (merge_env parserProg_env_83 (merge_env lexerProg_env_24 init_env)) «v1»
    (Con (SOME (Short «::»))
       [Con (SOME (Short «Lf»))
          [Con NONE
             [Con (SOME (Short «Tok»)) [App Opapp [Var (Short «fst»); Var (Short «v1»)]];
              App Opapp [Var (Short «snd»); Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]) -/
def mktoklf_v : v :=
  Closure (merge_env parserProg_env_83 (merge_env lexerProg_env_24 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [Con (some («namespace».Short (implode (lit "Lf"))))
          [Con none
              [Con (some («namespace».Short (implode (lit "Tok"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "fst"))),
                        Ident («namespace».Short (implode (lit "v1")))]],
                App Opapp
                  [Ident («namespace».Short (implode (lit "snd"))), Ident («namespace».Short (implode (lit "v1")))]]],
        Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: parserProg_env_84 = write «mktoklf» mktoklf_v parserProg_env_83 -/
def parserProg_env_84 : sem_env v := write (implode (lit "mktoklf")) mktoklf_v parserProg_env_83

/- HOL4: (∀v. GRAM_MMLNONT_TYPE nV v ⇔ v = Conv (SOME (TypeStamp «Nv» 171 0)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nUQTyOp v ⇔ v = Conv (SOME (TypeStamp «Nuqtyop» 171 1)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nUQConstructorName v ⇔ v = Conv (SOME (TypeStamp «Nuqconstructorname» 171 2)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nTyvarN v ⇔ v = Conv (SOME (TypeStamp «Ntyvarn» 171 3)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nTypeName v ⇔ v = Conv (SOME (TypeStamp «Ntypename» 171 4)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nTypeList2 v ⇔ v = Conv (SOME (TypeStamp «Ntypelist2» 171 5)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nTypeList1 v ⇔ v = Conv (SOME (TypeStamp «Ntypelist1» 171 6)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nTypeDec v ⇔ v = Conv (SOME (TypeStamp «Ntypedec» 171 7)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nTypeAbbrevDec v ⇔ v = Conv (SOME (TypeStamp «Ntypeabbrevdec» 171 8)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nType v ⇔ v = Conv (SOME (TypeStamp «Ntype» 171 9)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nTyVarList v ⇔ v = Conv (SOME (TypeStamp «Ntyvarlist» 171 10)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nTyOp v ⇔ v = Conv (SOME (TypeStamp «Ntyop» 171 11)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nTopLevelDecs v ⇔ v = Conv (SOME (TypeStamp «Ntopleveldecs» 171 12)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nTbaseList v ⇔ v = Conv (SOME (TypeStamp «Ntbaselist» 171 13)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nTbase v ⇔ v = Conv (SOME (TypeStamp «Ntbase» 171 14)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nStructure v ⇔ v = Conv (SOME (TypeStamp «Nstructure» 171 15)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nStructName v ⇔ v = Conv (SOME (TypeStamp «Nstructname» 171 16)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nSpecLineList v ⇔ v = Conv (SOME (TypeStamp «Nspeclinelist» 171 17)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nSpecLine v ⇔ v = Conv (SOME (TypeStamp «Nspecline» 171 18)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nSignatureValue v ⇔ v = Conv (SOME (TypeStamp «Nsignaturevalue» 171 19)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nRelOps v ⇔ v = Conv (SOME (TypeStamp «Nrelops» 171 20)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPtuple v ⇔ v = Conv (SOME (TypeStamp «Nptuple» 171 21)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPcons v ⇔ v = Conv (SOME (TypeStamp «Npcons» 171 22)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPbaseList1 v ⇔ v = Conv (SOME (TypeStamp «Npbaselist1» 171 23)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPbase v ⇔ v = Conv (SOME (TypeStamp «Npbase» 171 24)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPatternList v ⇔ v = Conv (SOME (TypeStamp «Npatternlist» 171 25)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPattern v ⇔ v = Conv (SOME (TypeStamp «Npattern» 171 26)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPas v ⇔ v = Conv (SOME (TypeStamp «Npas» 171 27)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPapp v ⇔ v = Conv (SOME (TypeStamp «Npapp» 171 28)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPType v ⇔ v = Conv (SOME (TypeStamp «Nptype» 171 29)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPTbase v ⇔ v = Conv (SOME (TypeStamp «Nptbase» 171 30)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPEsfx v ⇔ v = Conv (SOME (TypeStamp «Npesfx» 171 31)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPEs v ⇔ v = Conv (SOME (TypeStamp «Npes» 171 32)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPE v ⇔ v = Conv (SOME (TypeStamp «Npe» 171 33)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nPConApp v ⇔ v = Conv (SOME (TypeStamp «Npconapp» 171 34)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nOptionalSignatureAscription v ⇔
       v = Conv (SOME (TypeStamp «Noptionalsignatureascription» 171 35)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nOptTypEqn v ⇔ v = Conv (SOME (TypeStamp «Nopttypeqn» 171 36)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nOpID v ⇔ v = Conv (SOME (TypeStamp «Nopid» 171 37)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nNonETopLevelDecs v ⇔ v = Conv (SOME (TypeStamp «Nnonetopleveldecs» 171 38)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nMultOps v ⇔ v = Conv (SOME (TypeStamp «Nmultops» 171 39)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nModPath v ⇔ v = Conv (SOME (TypeStamp «Nmodpath» 171 40)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nListOps v ⇔ v = Conv (SOME (TypeStamp «Nlistops» 171 41)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nLetDecs v ⇔ v = Conv (SOME (TypeStamp «Nletdecs» 171 42)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nLetDec v ⇔ v = Conv (SOME (TypeStamp «Nletdec» 171 43)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nFQV v ⇔ v = Conv (SOME (TypeStamp «Nfqv» 171 44)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nFDecl v ⇔ v = Conv (SOME (TypeStamp «Nfdecl» 171 45)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nEtyped v ⇔ v = Conv (SOME (TypeStamp «Netyped» 171 46)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nEtuple v ⇔ v = Conv (SOME (TypeStamp «Netuple» 171 47)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nEseq v ⇔ v = Conv (SOME (TypeStamp «Neseq» 171 48)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nErel v ⇔ v = Conv (SOME (TypeStamp «Nerel» 171 49)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nEmult v ⇔ v = Conv (SOME (TypeStamp «Nemult» 171 50)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nElogicOR v ⇔ v = Conv (SOME (TypeStamp «Nelogicor» 171 51)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nElogicAND v ⇔ v = Conv (SOME (TypeStamp «Nelogicand» 171 52)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nEliteral v ⇔ v = Conv (SOME (TypeStamp «Neliteral» 171 53)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nElistop v ⇔ v = Conv (SOME (TypeStamp «Nelistop» 171 54)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nElist2 v ⇔ v = Conv (SOME (TypeStamp «Nelist2» 171 55)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nElist1 v ⇔ v = Conv (SOME (TypeStamp «Nelist1» 171 56)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nEhandle v ⇔ v = Conv (SOME (TypeStamp «Nehandle» 171 57)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nEcomp v ⇔ v = Conv (SOME (TypeStamp «Necomp» 171 58)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nEbefore v ⇔ v = Conv (SOME (TypeStamp «Nebefore» 171 59)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nEbase v ⇔ v = Conv (SOME (TypeStamp «Nebase» 171 60)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nEapp v ⇔ v = Conv (SOME (TypeStamp «Neapp» 171 61)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nEadd v ⇔ v = Conv (SOME (TypeStamp «Neadd» 171 62)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nE v ⇔ v = Conv (SOME (TypeStamp «Ne» 171 63)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nDtypeDecls v ⇔ v = Conv (SOME (TypeStamp «Ndtypedecls» 171 64)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nDtypeDecl v ⇔ v = Conv (SOME (TypeStamp «Ndtypedecl» 171 65)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nDtypeCons v ⇔ v = Conv (SOME (TypeStamp «Ndtypecons» 171 66)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nDecls v ⇔ v = Conv (SOME (TypeStamp «Ndecls» 171 67)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nDecl v ⇔ v = Conv (SOME (TypeStamp «Ndecl» 171 68)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nDconstructor v ⇔ v = Conv (SOME (TypeStamp «Ndconstructor» 171 69)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nDType v ⇔ v = Conv (SOME (TypeStamp «Ndtype» 171 70)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nConstructorName v ⇔ v = Conv (SOME (TypeStamp «Nconstructorname» 171 71)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nCompOps v ⇔ v = Conv (SOME (TypeStamp «Ncompops» 171 72)) []) ∧
  (∀v. GRAM_MMLNONT_TYPE nAndFDecls v ⇔ v = Conv (SOME (TypeStamp «Nandfdecls» 171 73)) []) ∧
  ∀v. GRAM_MMLNONT_TYPE nAddOps v ⇔ v = Conv (SOME (TypeStamp «Naddops» 171 74)) [] -/
def GRAM_MMLNONT_TYPE : MMLnonT → semanticPrimitives.v → Prop
  | nV, v => v = Conv (some (TypeStamp (implode (lit "Nv")) 171 0)) []
  | nUQTyOp, v => v = Conv (some (TypeStamp (implode (lit "Nuqtyop")) 171 1)) []
  | nUQConstructorName, v => v = Conv (some (TypeStamp (implode (lit "Nuqconstructorname")) 171 2)) []
  | nTyvarN, v => v = Conv (some (TypeStamp (implode (lit "Ntyvarn")) 171 3)) []
  | nTypeName, v => v = Conv (some (TypeStamp (implode (lit "Ntypename")) 171 4)) []
  | nTypeList2, v => v = Conv (some (TypeStamp (implode (lit "Ntypelist2")) 171 5)) []
  | nTypeList1, v => v = Conv (some (TypeStamp (implode (lit "Ntypelist1")) 171 6)) []
  | nTypeDec, v => v = Conv (some (TypeStamp (implode (lit "Ntypedec")) 171 7)) []
  | nTypeAbbrevDec, v => v = Conv (some (TypeStamp (implode (lit "Ntypeabbrevdec")) 171 8)) []
  | nType, v => v = Conv (some (TypeStamp (implode (lit "Ntype")) 171 9)) []
  | nTyVarList, v => v = Conv (some (TypeStamp (implode (lit "Ntyvarlist")) 171 10)) []
  | nTyOp, v => v = Conv (some (TypeStamp (implode (lit "Ntyop")) 171 11)) []
  | nTopLevelDecs, v => v = Conv (some (TypeStamp (implode (lit "Ntopleveldecs")) 171 12)) []
  | nTbaseList, v => v = Conv (some (TypeStamp (implode (lit "Ntbaselist")) 171 13)) []
  | nTbase, v => v = Conv (some (TypeStamp (implode (lit "Ntbase")) 171 14)) []
  | nStructure, v => v = Conv (some (TypeStamp (implode (lit "Nstructure")) 171 15)) []
  | nStructName, v => v = Conv (some (TypeStamp (implode (lit "Nstructname")) 171 16)) []
  | nSpecLineList, v => v = Conv (some (TypeStamp (implode (lit "Nspeclinelist")) 171 17)) []
  | nSpecLine, v => v = Conv (some (TypeStamp (implode (lit "Nspecline")) 171 18)) []
  | nSignatureValue, v => v = Conv (some (TypeStamp (implode (lit "Nsignaturevalue")) 171 19)) []
  | nRelOps, v => v = Conv (some (TypeStamp (implode (lit "Nrelops")) 171 20)) []
  | nPtuple, v => v = Conv (some (TypeStamp (implode (lit "Nptuple")) 171 21)) []
  | nPcons, v => v = Conv (some (TypeStamp (implode (lit "Npcons")) 171 22)) []
  | nPbaseList1, v => v = Conv (some (TypeStamp (implode (lit "Npbaselist1")) 171 23)) []
  | nPbase, v => v = Conv (some (TypeStamp (implode (lit "Npbase")) 171 24)) []
  | nPatternList, v => v = Conv (some (TypeStamp (implode (lit "Npatternlist")) 171 25)) []
  | nPattern, v => v = Conv (some (TypeStamp (implode (lit "Npattern")) 171 26)) []
  | nPas, v => v = Conv (some (TypeStamp (implode (lit "Npas")) 171 27)) []
  | nPapp, v => v = Conv (some (TypeStamp (implode (lit "Npapp")) 171 28)) []
  | nPType, v => v = Conv (some (TypeStamp (implode (lit "Nptype")) 171 29)) []
  | nPTbase, v => v = Conv (some (TypeStamp (implode (lit "Nptbase")) 171 30)) []
  | nPEsfx, v => v = Conv (some (TypeStamp (implode (lit "Npesfx")) 171 31)) []
  | nPEs, v => v = Conv (some (TypeStamp (implode (lit "Npes")) 171 32)) []
  | nPE, v => v = Conv (some (TypeStamp (implode (lit "Npe")) 171 33)) []
  | nPConApp, v => v = Conv (some (TypeStamp (implode (lit "Npconapp")) 171 34)) []
  | nOptionalSignatureAscription, v =>
    v = Conv (some (TypeStamp (implode (lit "Noptionalsignatureascription")) 171 35)) []
  | nOptTypEqn, v => v = Conv (some (TypeStamp (implode (lit "Nopttypeqn")) 171 36)) []
  | nOpID, v => v = Conv (some (TypeStamp (implode (lit "Nopid")) 171 37)) []
  | nNonETopLevelDecs, v => v = Conv (some (TypeStamp (implode (lit "Nnonetopleveldecs")) 171 38)) []
  | nMultOps, v => v = Conv (some (TypeStamp (implode (lit "Nmultops")) 171 39)) []
  | nModPath, v => v = Conv (some (TypeStamp (implode (lit "Nmodpath")) 171 40)) []
  | nListOps, v => v = Conv (some (TypeStamp (implode (lit "Nlistops")) 171 41)) []
  | nLetDecs, v => v = Conv (some (TypeStamp (implode (lit "Nletdecs")) 171 42)) []
  | nLetDec, v => v = Conv (some (TypeStamp (implode (lit "Nletdec")) 171 43)) []
  | nFQV, v => v = Conv (some (TypeStamp (implode (lit "Nfqv")) 171 44)) []
  | nFDecl, v => v = Conv (some (TypeStamp (implode (lit "Nfdecl")) 171 45)) []
  | nEtyped, v => v = Conv (some (TypeStamp (implode (lit "Netyped")) 171 46)) []
  | nEtuple, v => v = Conv (some (TypeStamp (implode (lit "Netuple")) 171 47)) []
  | nEseq, v => v = Conv (some (TypeStamp (implode (lit "Neseq")) 171 48)) []
  | nErel, v => v = Conv (some (TypeStamp (implode (lit "Nerel")) 171 49)) []
  | nEmult, v => v = Conv (some (TypeStamp (implode (lit "Nemult")) 171 50)) []
  | nElogicOR, v => v = Conv (some (TypeStamp (implode (lit "Nelogicor")) 171 51)) []
  | nElogicAND, v => v = Conv (some (TypeStamp (implode (lit "Nelogicand")) 171 52)) []
  | nEliteral, v => v = Conv (some (TypeStamp (implode (lit "Neliteral")) 171 53)) []
  | nElistop, v => v = Conv (some (TypeStamp (implode (lit "Nelistop")) 171 54)) []
  | nElist2, v => v = Conv (some (TypeStamp (implode (lit "Nelist2")) 171 55)) []
  | nElist1, v => v = Conv (some (TypeStamp (implode (lit "Nelist1")) 171 56)) []
  | nEhandle, v => v = Conv (some (TypeStamp (implode (lit "Nehandle")) 171 57)) []
  | nEcomp, v => v = Conv (some (TypeStamp (implode (lit "Necomp")) 171 58)) []
  | nEbefore, v => v = Conv (some (TypeStamp (implode (lit "Nebefore")) 171 59)) []
  | nEbase, v => v = Conv (some (TypeStamp (implode (lit "Nebase")) 171 60)) []
  | nEapp, v => v = Conv (some (TypeStamp (implode (lit "Neapp")) 171 61)) []
  | nEadd, v => v = Conv (some (TypeStamp (implode (lit "Neadd")) 171 62)) []
  | nE, v => v = Conv (some (TypeStamp (implode (lit "Ne")) 171 63)) []
  | nDtypeDecls, v => v = Conv (some (TypeStamp (implode (lit "Ndtypedecls")) 171 64)) []
  | nDtypeDecl, v => v = Conv (some (TypeStamp (implode (lit "Ndtypedecl")) 171 65)) []
  | nDtypeCons, v => v = Conv (some (TypeStamp (implode (lit "Ndtypecons")) 171 66)) []
  | nDecls, v => v = Conv (some (TypeStamp (implode (lit "Ndecls")) 171 67)) []
  | nDecl, v => v = Conv (some (TypeStamp (implode (lit "Ndecl")) 171 68)) []
  | nDconstructor, v => v = Conv (some (TypeStamp (implode (lit "Ndconstructor")) 171 69)) []
  | nDType, v => v = Conv (some (TypeStamp (implode (lit "Ndtype")) 171 70)) []
  | nConstructorName, v => v = Conv (some (TypeStamp (implode (lit "Nconstructorname")) 171 71)) []
  | nCompOps, v => v = Conv (some (TypeStamp (implode (lit "Ncompops")) 171 72)) []
  | nAndFDecls, v => v = Conv (some (TypeStamp (implode (lit "Nandfdecls")) 171 73)) []
  | nAddOps, v => v = Conv (some (TypeStamp (implode (lit "Naddops")) 171 74)) []

/- HOL4: (∀a b c e x_1_x1_1_ v.
     PEG_PEGSYM_TYPE a b c e (empty x_1_x1_1_) v ⇔
     ∃v9_1. v = Conv (SOME (TypeStamp «Empty» 173 0)) [v9_1] ∧ c x_1_x1_1_ v9_1) ∧
  (∀a b c e x_2_x2_1_ v.
     PEG_PEGSYM_TYPE a b c e (any x_2_x2_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Any» 173 1)) [v8_1] ∧ (PAIR_TYPE a LOCATION_LOCS_TYPE --> c) x_2_x2_1_ v8_1) ∧
  (∀a b c e x_4_x3_1_ x_3_x3_2_ v.
     PEG_PEGSYM_TYPE a b c e (tok x_4_x3_1_ x_3_x3_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Tok_1» 173 2)) [v7_1; v7_2] ∧ (a --> BOOL) x_4_x3_1_ v7_1 ∧
       (PAIR_TYPE a LOCATION_LOCS_TYPE --> c) x_3_x3_2_ v7_2) ∧
  (∀a b c e x_6_x4_1_ x_5_x4_2_ v.
     PEG_PEGSYM_TYPE a b c e (nt x_6_x4_1_ x_5_x4_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Nt_1» 173 3)) [v6_1; v6_2] ∧ SUM_TYPE b NUM x_6_x4_1_ v6_1 ∧ (c --> c) x_5_x4_2_ v6_2) ∧
  (∀a b c e x_9_x5_1_ x_8_x5_2_ x_7_x5_3_ v.
     PEG_PEGSYM_TYPE a b c e (seq x_9_x5_1_ x_8_x5_2_ x_7_x5_3_) v ⇔
     ∃v5_1 v5_2 v5_3.
       v = Conv (SOME (TypeStamp «Seq_2» 173 4)) [v5_1; v5_2; v5_3] ∧ PEG_PEGSYM_TYPE a b c e x_9_x5_1_ v5_1 ∧
       PEG_PEGSYM_TYPE a b c e x_8_x5_2_ v5_2 ∧ (c --> c --> c) x_7_x5_3_ v5_3) ∧
  (∀a b c e x_12_x6_1_ x_11_x6_2_ x_10_x6_3_ v.
     PEG_PEGSYM_TYPE a b c e (choice x_12_x6_1_ x_11_x6_2_ x_10_x6_3_) v ⇔
     ∃v4_1 v4_2 v4_3.
       v = Conv (SOME (TypeStamp «Choice» 173 5)) [v4_1; v4_2; v4_3] ∧ PEG_PEGSYM_TYPE a b c e x_12_x6_1_ v4_1 ∧
       PEG_PEGSYM_TYPE a b c e x_11_x6_2_ v4_2 ∧ (SUM_TYPE c c --> c) x_10_x6_3_ v4_3) ∧
  (∀a b c e x_14_x7_1_ x_13_x7_2_ v.
     PEG_PEGSYM_TYPE a b c e (rpt x_14_x7_1_ x_13_x7_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Rpt» 173 6)) [v3_1; v3_2] ∧ PEG_PEGSYM_TYPE a b c e x_14_x7_1_ v3_1 ∧
       (LIST_TYPE c --> c) x_13_x7_2_ v3_2) ∧
  (∀a b c e x_16_x8_1_ x_15_x8_2_ v.
     PEG_PEGSYM_TYPE a b c e (not x_16_x8_1_ x_15_x8_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Not» 173 7)) [v2_1; v2_2] ∧ PEG_PEGSYM_TYPE a b c e x_16_x8_1_ v2_1 ∧
       c x_15_x8_2_ v2_2) ∧
  ∀a b c e x_17_x9_1_ v.
    PEG_PEGSYM_TYPE a b c e (error x_17_x9_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Error_1» 173 8)) [v1_1] ∧ e x_17_x9_1_ v1_1 -/
def PEG_PEGSYM_TYPE {α β γ ε : Type} : (α → semanticPrimitives.v → Prop) → (β → semanticPrimitives.v → Prop) → (γ → semanticPrimitives.v → Prop) → (ε → semanticPrimitives.v → Prop) → pegsym α β γ ε → semanticPrimitives.v → Prop
  | a, b, c, e, empty x_1_x1_1_, v =>
    ∃ v9_1, v = Conv (some (TypeStamp (implode (lit "Empty")) 173 0)) [v9_1] ∧ c x_1_x1_1_ v9_1
  | a, b, c, e, any x_2_x2_1_, v =>
    ∃ v8_1,
      v = Conv (some (TypeStamp (implode (lit "Any")) 173 1)) [v8_1] ∧
        Arrow (PAIR_TYPE a LOCATION_LOCS_TYPE) c x_2_x2_1_ v8_1
  | a, b, c, e, tok x_4_x3_1_ x_3_x3_2_, v =>
    ∃ v7_1 v7_2,
      v = Conv (some (TypeStamp (implode (lit "Tok_1")) 173 2)) [v7_1, v7_2] ∧
        Arrow a BOOL x_4_x3_1_ v7_1 ∧ Arrow (PAIR_TYPE a LOCATION_LOCS_TYPE) c x_3_x3_2_ v7_2
  | a, b, c, e, nt x_6_x4_1_ x_5_x4_2_, v =>
    ∃ v6_1 v6_2,
      v = Conv (some (TypeStamp (implode (lit "Nt_1")) 173 3)) [v6_1, v6_2] ∧
        SUM_TYPE b NUM x_6_x4_1_ v6_1 ∧ Arrow c c x_5_x4_2_ v6_2
  | a, b, c, e, seq x_9_x5_1_ x_8_x5_2_ x_7_x5_3_, v =>
    ∃ v5_1 v5_2 v5_3,
      v = Conv (some (TypeStamp (implode (lit "Seq_2")) 173 4)) [v5_1, v5_2, v5_3] ∧
        PEG_PEGSYM_TYPE a b c e x_9_x5_1_ v5_1 ∧
          PEG_PEGSYM_TYPE a b c e x_8_x5_2_ v5_2 ∧ Arrow c (Arrow c c) x_7_x5_3_ v5_3
  | a, b, c, e, peg.choice x_12_x6_1_ x_11_x6_2_ x_10_x6_3_, v =>
    ∃ v4_1 v4_2 v4_3,
      v = Conv (some (TypeStamp (implode (lit "Choice")) 173 5)) [v4_1, v4_2, v4_3] ∧
        PEG_PEGSYM_TYPE a b c e x_12_x6_1_ v4_1 ∧
          PEG_PEGSYM_TYPE a b c e x_11_x6_2_ v4_2 ∧ Arrow (SUM_TYPE c c) c x_10_x6_3_ v4_3
  | a, b, c, e, rpt x_14_x7_1_ x_13_x7_2_, v =>
    ∃ v3_1 v3_2,
      v = Conv (some (TypeStamp (implode (lit "Rpt")) 173 6)) [v3_1, v3_2] ∧
        PEG_PEGSYM_TYPE a b c e x_14_x7_1_ v3_1 ∧ Arrow (LIST_TYPE c) c x_13_x7_2_ v3_2
  | a, b, c, e, peg.not x_16_x8_1_ x_15_x8_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Not")) 173 7)) [v2_1, v2_2] ∧
        PEG_PEGSYM_TYPE a b c e x_16_x8_1_ v2_1 ∧ c x_15_x8_2_ v2_2
  | a, b, c, e, error x_17_x9_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Error_1")) 173 8)) [v1_1] ∧ e x_17_x9_1_ v1_1

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def peg_uqconstructorname_v : v := (HOL.Aux.specPick fun x => PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE UNIT_TYPE
    (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) UNIT_TYPE
    peg_UQConstructorName x ∧
  ∀ (po' : Nat → Nat → Prop),
    ∃ refs' po'',
      eval_rel
          (build_state
            [W8array
                [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0],
              W8array
                [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0],
              Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v, Refv init_context_v,
              W8array [n2w 0], Refv count_init_val, Refv freq_init_val, Refv (Conv (some (ExnStamp 0)) []),
              Refv isEOF_init_val,
              Refv (Conv (some (TypeStamp (implode (lit "Inl")) 4 0)) [Litv (StrLit (implode []))]),
              Refv errorMessage_init_val, Refv Repl_init_readNextString_v]
            po')
          (merge_env parserProg_env_84 (merge_env lexerProg_env_24 init_env))
          (Con (some («namespace».Short (implode (lit "Tok_1"))))
            [Fun (implode (lit "v2"))
                (App Equality
                  [Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "destalphat"))),
                          Ident («namespace».Short (implode (lit "v2")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "option_guard"))),
                              Log Andalso
                                (App (Arith ast.Not BoolT)
                                  [App (Test ast.Equal StrT)
                                      [Ident («namespace».Short (implode (lit "v1"))), Lit (StrLit (implode []))]])
                                (App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "Char"))
                                        («namespace».Short (implode (lit "isUpper")))),
                                    App Strsub
                                      [Ident («namespace».Short (implode (lit "v1"))),
                                        Lit (IntLit (int_of_num 0))]])])],
                    Con (some («namespace».Short (implode (lit "Some")))) [Con none []]]),
              Fun (implode (lit "v3"))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bindnt"))),
                        Con (some («namespace».Short (implode (lit "Nuqconstructorname")))) []],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "mktoklf"))),
                        Ident («namespace».Short (implode (lit "v3")))]])])
          (build_state
            (APPEND
              [W8array
                  [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0],
                W8array
                  [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0],
                Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v, Refv init_context_v,
                W8array [n2w 0], Refv count_init_val, Refv freq_init_val, Refv (Conv (some (ExnStamp 0)) []),
                Refv isEOF_init_val,
                Refv (Conv (some (TypeStamp (implode (lit "Inl")) 4 0)) [Litv (StrLit (implode []))]),
                Refv errorMessage_init_val, Refv Repl_init_readNextString_v]
              refs')
            po'')
          x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "Tok_1"))))
              [Fun (implode (lit "v2"))
                  (App Equality
                    [Mat
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "destalphat"))),
                            Ident («namespace».Short (implode (lit "v2")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "option_guard"))),
                                Log Andalso
                                  (App (Arith ast.Not BoolT)
                                    [App (Test ast.Equal StrT)
                                        [Ident («namespace».Short (implode (lit "v1"))), Lit (StrLit (implode []))]])
                                  (App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "Char"))
                                          («namespace».Short (implode (lit "isUpper")))),
                                      App Strsub
                                        [Ident («namespace».Short (implode (lit "v1"))),
                                          Lit (IntLit (int_of_num 0))]])])],
                      Con (some («namespace».Short (implode (lit "Some")))) [Con none []]]),
                Fun (implode (lit "v3"))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bindnt"))),
                          Con (some («namespace».Short (implode (lit "Nuqconstructorname")))) []],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "mktoklf"))),
                          Ident («namespace».Short (implode (lit "v3")))]])]) →
          refs' = [])).val

/- HOL4: parserProg_env_85 = write «peg_uqconstructorname» peg_uqconstructorname_v parserProg_env_84 -/
def parserProg_env_85 : sem_env v :=
  write (implode (lit "peg_uqconstructorname")) peg_uqconstructorname_v parserProg_env_84

/- HOL4: mknd_v =
  Closure (merge_env parserProg_env_85 (merge_env lexerProg_env_24 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Short «Nd»))
          [Con NONE [Var (Short «v2»); App Opapp [Var (Short «ptree_list_loc»); Var (Short «v1»)]]; Var (Short «v1»)])) -/
def mknd_v : v :=
  Closure (merge_env parserProg_env_85 (merge_env lexerProg_env_24 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Short (implode (lit "Nd"))))
        [Con none
            [Ident («namespace».Short (implode (lit "v2"))),
              App Opapp
                [Ident («namespace».Short (implode (lit "ptree_list_loc"))),
                  Ident («namespace».Short (implode (lit "v1")))]],
          Ident («namespace».Short (implode (lit "v1")))]))

/- HOL4: parserProg_env_86 = write «mknd» mknd_v parserProg_env_85 -/
def parserProg_env_86 : sem_env v := write (implode (lit "mknd")) mknd_v parserProg_env_85

/- HOL4: mk_linfix_v =
  Recclosure (merge_env parserProg_env_86 (merge_env lexerProg_env_24 init_env))
    [(«mk_linfix»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «mk_linfix»); Var (Short «v5»)];
                          App Opapp
                            [App Opapp [Var (Short «mknd»); Var (Short «v5»)];
                             Con (SOME (Short «::»))
                               [Var (Short «v6»);
                                Con (SOME (Short «::»))
                                  [Var (Short «v4»);
                                   Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]]];
                       Var (Short «v1»)])])])))] «mk_linfix» -/
def mk_linfix_v : v :=
  Recclosure (merge_env parserProg_env_86 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "mk_linfix"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v6")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Ident («namespace».Short (implode (lit "v6")))),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "mk_linfix"))),
                                    Ident («namespace».Short (implode (lit "v5")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "mknd"))),
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v6"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v4"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                            Ident («namespace».Short (implode (lit "v1")))])])])))]
    (implode (lit "mk_linfix"))

end parserProg
